module

public import P10.ZeroHard
public import RPC.AdaptiveController

@[expose] public section

/-! Reference plans for arbitrary adaptive column and scalar queries.
The scalar coordinates are ordered, while the mask is unordered.
Repeated calls count toward the budget but can be deduplicated for
avoidance. All the results here apply before random tapes are weighted. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge UpperUnreadMatrix
open AdaptiveTranscript AdaptiveCapture AdaptiveBudget AdaptiveController
open P10.Zero
open scoped ComplexOrder Classical
namespace P10.Global

abbrev Plan (I : Type) (k e : ℕ) :=
  {q : Finset I × Finset (I × I) // q.1.card ≤ k ∧ q.2.card ≤ e}

variable {I Ω : Type} [Fintype I] [DecidableEq I] {k e : ℕ}

def emptyPlan (I : Type) (k e : ℕ) : Plan I k e :=
  ⟨(∅,∅),by simp⟩

def Miss (p : Plan I k e) (H : Mask I) : Prop :=
  ∀ i j, i ≠ j → ({i,j} : Finset I) ∈ H → j ∉ p.val.1 ∧ (i,j) ∉ p.val.2

def schedule (p : Plan I k e) : List (Query I) :=
  p.val.1.toList.map Query.column ++ p.val.2.toList.map (fun z => Query.entry z.1 z.2)

def ofTrace (ts : Trace I) (k e : ℕ) : Plan I k e :=
  if hb : columnCalls ts ≤ k ∧ entryCalls ts ≤ e then
    ⟨(columnSet ts,(scalarEdges ts).toFinset),(columnSet_card_le_calls ts).trans hb.1,
      ((setCard_le_length _).trans (scalarEdges_length_le_calls ts)).trans hb.2⟩
  else emptyPlan I k e

variable {d : I → ℝ} {T : Finset I} {c : ℝ} {A : Matrix I I ℂ} {H : Mask I}

omit [Fintype I] in
theorem agree_queries (hA : Input d A) (hs : Within A H)
    (ts : Trace I) (hb : columnCalls ts ≤ k ∧ entryCalls ts ≤ e)
    (hm : Miss (ofTrace ts k e) H) :
    ∀ z ∈ ts, oracle A z.1 = oracle (AdaptiveCapture.diag d) z.1 := by
  rw [ofTrace,dite_eq_left hb] at hm
  intro z hz
  apply (oracle_eq_iff _ _ _).mpr
  intro i j hread
  by_cases hij : i=j
  · subst j
    simp [hA.diag,AdaptiveCapture.diag]
  rw [AdaptiveCapture.diag,ite_eq_right hij]
  by_contra hne
  obtain ⟨hc,he⟩ := hm i j hij (hs i j hij hne)
  obtain ⟨q,p⟩ := z
  cases q with
  | column b =>
    change j = b at hread
    subst b
    exact hc (List.mem_toFinset.mpr (columns_cover ts _ hz j rfl))
  | entry a b =>
    change i = a ∧ j = b at hread
    obtain ⟨rfl,rfl⟩ := hread
    exact he (List.mem_toFinset.mpr (edges_cover ts _ hz i j rfl hij))

omit [Fintype I] in
theorem identical_replay (hA : Input d A) (hs : Within A H)
    (step : Controller Ω I) (ω : Ω) (hi : referenceIssue d step ω)
    (hb : columnCalls (referenceTrace d step ω) ≤ k ∧ entryCalls (referenceTrace d step ω) ≤ e)
    (hm : Miss (ofTrace (referenceTrace d step ω) k e) H) :
    Valid (step ω) (oracle A) (referenceTrace d step ω) [] (some (referenceOutput d step ω)) :=
  replay_issues _ _ _ (reference_valid d step ω hi) (agree_queries hA hs _ hb hm)

theorem miss_of_agree (hA : Input d A) (p : Plan I k e)
    (ha : ∀ q ∈ schedule p, oracle A q = oracle (AdaptiveCapture.diag d) q) :
    Miss p (unorderedHits A) := by
  intro i j hij hhit
  have hne : A i j ≠ 0 := fun h₀ =>
    ((pair_not_hit_iff_zero A hA.psd.isHermitian (i,j) hij).mpr h₀) hhit
  have hq (q : Query I) (hq : q ∈ schedule p) (hr : Reads q i j) : False := by
    have h := (oracle_eq_iff _ _ _).mp (ha q hq) i j hr
    exact hne (by simpa [AdaptiveCapture.diag,hij] using h)
  constructor
  · intro hj
    exact hq (.column j) (List.mem_append_left _
      (List.mem_map.mpr ⟨j,mem_toList.mpr hj,rfl⟩)) rfl
  · intro hp
    exact hq (.entry i j) (List.mem_append_right _
      (List.mem_map.mpr ⟨(i,j),mem_toList.mpr hp,rfl⟩)) ⟨rfl,rfl⟩

/-- More strongly than an average over N alternatives, one fixed
adversarial matrix avoids *every* member of a given finite output list.
It is chosen before any tape is sampled. -/
theorem finite_hard [Fintype Ω] (h : Top d T c) (hd : Dangerous d T c H)
    (B : Ω → Matrix I I ℂ) :
    ∃ A : Matrix I I ℂ, Input d A ∧ IsReal A ∧ Within A H ∧
      ∀ ω, (B ω).rank ≤ T.card → ¬ Success T.card A (B ω) := by
  obtain ⟨F,hF,hs⟩ := (hard_iff h).mpr hd
  let exception := fun ω => if hx : ∃ m, Success T.card (F m) (B ω) then Nat.find hx else 0
  let m := univ.sup exception + 1
  refine ⟨F m,(hF m).1,(hF m).2.1,(hF m).2.2,?_⟩
  intro ω hr hgood
  have hex : ∃ j, Success T.card (F j) (B ω) := ⟨m,hgood⟩
  have he : exception ω = m := by
    rw [show exception ω = Nat.find hex from dite_eq_left hex]
    exact hs _ hr _ _ (Nat.find_spec hex) hgood
  have hm := le_sup (f := exception) (mem_univ ω)
  rw [he] at hm
  exact (Nat.not_succ_le_self _) hm

end P10.Global
#print axioms P10.Global.identical_replay
#print axioms P10.Global.miss_of_agree
#print axioms P10.Global.finite_hard
