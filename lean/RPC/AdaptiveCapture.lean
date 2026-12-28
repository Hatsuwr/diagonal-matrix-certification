module

public import RPC.AdaptiveTranscript
public import RPC.SignedCapture
public import RPC.Avoidance

@[expose] public section

noncomputable section
namespace AdaptiveCapture

open AdaptiveTranscript
universe u v w

inductive Query (I : Type u) where
  | column : I → Query I
  | entry : I → I → Query I

inductive Payload (I : Type u) (K : Type v) where
  | column : (I → K) → Payload I K
  | scalar : K → Payload I K

def oracle {I : Type u} {K : Type v} (A : I → I → K) :
    Query I → Payload I K
  | .column j => .column (fun i => A i j)
  | .entry i j => .scalar (A i j)

def Reads {I : Type u} : Query I → I → I → Prop
  | .column j, _, b => b = j
  | .entry a b, i, j => i = a ∧ j = b

theorem oracle_eq_iff {I : Type u} {K : Type v}
    (A D : I → I → K) (q : Query I) :
    oracle A q = oracle D q ↔ ∀ i j, Reads q i j → A i j = D i j := by
  cases q with
  | column k =>
    constructor
    · intro h i j hj
      change j = k at hj
      subst j
      change Payload.column (fun i => A i k) =
        Payload.column (fun i => D i k) at h
      exact congrFun (Payload.column.inj h) i
    · intro h
      change Payload.column (fun i => A i k) =
        Payload.column (fun i => D i k)
      exact congrArg Payload.column (funext fun i => h i k rfl)
  | entry a b =>
    constructor
    · intro h i j hij
      change i = a ∧ j = b at hij
      rcases hij with ⟨hi,hj⟩
      subst i
      subst j
      change Payload.scalar (I := I) (A a b) =
        Payload.scalar (I := I) (D a b) at h
      exact Payload.scalar.inj h
    · intro h
      change Payload.scalar (I := I) (A a b) =
        Payload.scalar (I := I) (D a b)
      exact congrArg (Payload.scalar (I := I)) (h a b ⟨rfl,rfl⟩)

variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}

def labelMap (x : I → Avoidance.Label r) (i : I) : Sum (Fin r) I :=
  match x i with
  | some a => .inl a
  | none => .inr i

/- Off-diagonal label collision exactly matches Avoidance.bad.
Private labels are injective in the index, not a single shared none. -/
omit [Fintype I] [DecidableEq I] in
theorem label_eq_iff (x : I → Avoidance.Label r) (i j : I) (hij : i ≠ j) :
    labelMap x i = labelMap x j ↔ Avoidance.bad (x i) (x j) := by
  cases hi : x i <;> cases hj : x j <;>
    simp [labelMap,hi,hj,Avoidance.bad,hij]

def diag (d : I → ℝ) (i j : I) : ℂ :=
  if i = j then (d i : ℂ) else 0

omit [Fintype I] [DecidableEq I] in
theorem amp_ne_zero (d : I → ℝ) (s : I → Bool) (i : I)
    (hi : 0 < d i) : Capture.amp d s i ≠ 0 := by
  unfold Capture.amp
  apply mul_ne_zero (ne_of_gt (Real.sqrt_pos.2 hi))
  unfold Capture.sgn
  split <;> norm_num

/- Exact scalar match, treating diagonals and zero-mass endpoints correctly. -/
omit [Fintype I] in
theorem entry_agree_iff (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (x : I → Avoidance.Label r) (s : I → Bool) (i j : I) :
    Capture.gram d (labelMap x) s i j = diag d i j ↔
      (i ≠ j → 0 < d i → 0 < d j → ¬Avoidance.bad (x i) (x j)) := by
  by_cases hij : i = j
  · subst j
    constructor
    · intro _ hn
      exact False.elim (hn rfl)
    · intro _
      simpa [diag] using Capture.fixed_diag d hd (labelMap x) s i
  · have hlab := label_eq_iff x i j hij
    by_cases hi : 0 < d i
    · by_cases hj : 0 < d j
      · have hn := mul_ne_zero (amp_ne_zero d s i hi) (amp_ne_zero d s j hj)
        by_cases hl : labelMap x i = labelMap x j
        · have hb := hlab.mp hl
          have hcast : ((Capture.amp d s i * Capture.amp d s j : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast hn
          constructor
          · intro h
            simp only [Capture.gram,Matrix.of_apply,hl,ite_true,diag,hij,ite_false] at h
            exact False.elim (hcast h)
          · intro h
            exact False.elim ((h hij hi hj) hb)
        · have hb : ¬Avoidance.bad (x i) (x j) := fun h => hl (hlab.mpr h)
          simp [Capture.gram,Matrix.of_apply,diag,hij,hl,hi,hj,hb]
      · have h0 : d j = 0 := le_antisymm (le_of_not_gt hj) (hd j)
        simp [Capture.gram,Matrix.of_apply,diag,hij,Capture.amp,h0]
    · have h0 : d i = 0 := le_antisymm (le_of_not_gt hi) (hd i)
      simp [Capture.gram,Matrix.of_apply,diag,hij,Capture.amp,h0]

abbrev Trace (I : Type) := History (Query I) (Payload I ℂ)

/-- THE exact event. No requirement that any queried column be unmarked;
only positive off-diagonal revealed entries are constrained. -/
def ExactMatch (d : I → ℝ) (x : I → Avoidance.Label r) (ts : Trace I) : Prop :=
  ∀ z ∈ ts, ∀ i j, Reads z.1 i j → i ≠ j → 0 < d i → 0 < d j →
    ¬Avoidance.bad (x i) (x j)

/- Concrete Gram replay, iff, including stop and full payloads. -/
omit [Fintype I] in
theorem valid_gram_iff {O : Type w}
    (step : Trace I → Action (Query I) O)
    (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (x : I → Avoidance.Label r) (s : I → Bool)
    {ts h : Trace I} {out : O}
    (hr : Valid step (oracle (diag d)) ts h out) :
    Valid step (oracle (Capture.gram d (labelMap x) s)) ts h out ↔
      ExactMatch d x ts := by
  rw [replay_iff step (oracle (diag d)) (oracle (Capture.gram d (labelMap x) s)) hr]
  constructor
  · intro hm z hz i j hread hij hi hj
    have he := (oracle_eq_iff (Capture.gram d (labelMap x) s) (diag d) z.1).mp
      (hm z hz)
    exact (entry_agree_iff d hd x s i j).mp (he i j hread) hij hi hj
  · intro hm z hz
    apply (oracle_eq_iff (Capture.gram d (labelMap x) s) (diag d) z.1).mpr
    intro i j hread
    exact (entry_agree_iff d hd x s i j).mpr (hm z hz i j hread)

/-- Coverage interface: S contains every queried column; G contains every
off-diagonal scalar query whose endpoints are outside S (either orientation).
S and G are computed from the fixed reference trace, independently of x,s.
Avoidance.graph does not require unique edges. Deduplicating is optional;
caller may also discard diagonal queries and their incident-to-S edges. -/
def Covers (ts : Trace I) (S : Finset I) (G : List (I × I)) : Prop :=
  (∀ z ∈ ts, ∀ j, z.1 = .column j → j ∈ S) ∧
  (∀ z ∈ ts, ∀ i j, z.1 = .entry i j → i ≠ j → i ∉ S → j ∉ S →
    (i,j) ∈ G ∨ (j,i) ∈ G)

theorem bad_swap {a b : Avoidance.Label r} (h : Avoidance.bad a b) :
    Avoidance.bad b a :=
  ⟨fun hb => h.1 (h.2.trans hb), h.2.symm⟩

/- THE smaller forced-column event from the checked avoidance API implies
ExactMatch, even at zero-mass vertices. The reverse is not claimed. -/
omit [Fintype I] in
theorem clear_implies_exact (d : I → ℝ) (x : I → Avoidance.Label r)
    (ts : Trace I) (S : Finset I) (G : List (I × I))
    (hc : Covers ts S G) (hf : Avoidance.clear S G x) : ExactMatch d x ts := by
  intro z hz i j hread hij _ _
  rcases z with ⟨q,p⟩
  cases q with
  | column k =>
    change j = k at hread
    subst j
    have hn := hf.1 k (hc.1 (Query.column k,p) hz k rfl)
    exact fun hb => hb.1 (hb.2.trans hn)
  | entry a b =>
    change i = a ∧ j = b at hread
    rcases hread with ⟨hi,hj⟩
    subst i
    subst j
    by_cases ha : a ∈ S
    · exact fun hb => hb.1 (hf.1 a ha)
    · by_cases hb : b ∈ S
      · exact fun hbad => hbad.1 (hbad.2.trans (hf.1 b hb))
      · rcases hc.2 (Query.entry a b,p) hz a b rfl hij ha hb with hg | hg
        · exact hf.2 a b hg
        · exact fun hbad => hf.2 b a hg (bad_swap hbad)

omit [Fintype I] in
theorem clear_replays {O : Type w}
    (step : Trace I → Action (Query I) O)
    (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (x : I → Avoidance.Label r) (s : I → Bool)
    {ts h : Trace I} {out : O} {S : Finset I} {G : List (I × I)}
    (hr : Valid step (oracle (diag d)) ts h out)
    (hc : Covers ts S G) (hf : Avoidance.clear S G x) :
    Valid step (oracle (Capture.gram d (labelMap x) s)) ts h out :=
  (valid_gram_iff step d hd x s hr).mpr (clear_implies_exact d x ts S G hc hf)

/-- Concrete tape-extracted lists. Scalar edges keep duplicates and even
edges incident to a queried column; these are harmless. Only diagonal
scalar pairs are omitted so Avoidance.graph has its no-loop hypothesis.
The list lengths are bounded by the corresponding number of query actions. -/
def queriedColumns : Trace I → List I
  | [] => []
  | (.column j, _) :: ts => j :: queriedColumns ts
  | (.entry _ _, _) :: ts => queriedColumns ts

def scalarEdges : Trace I → List (I × I)
  | [] => []
  | (.column _, _) :: ts => scalarEdges ts
  | (.entry i j, _) :: ts =>
    if i = j then scalarEdges ts else (i,j) :: scalarEdges ts

omit [Fintype I] [DecidableEq I] in
theorem columns_cover (ts : Trace I) :
    ∀ z ∈ ts, ∀ j, z.1 = .column j → j ∈ queriedColumns ts := by
  induction ts with
  | nil =>
    intro z hz
    simp at hz
  | cons z ts ih =>
    intro y hy j hj
    simp only [List.mem_cons] at hy
    rcases hy with heq | hy
    · subst y
      rcases z with ⟨q,p⟩
      cases q with
      | column k =>
        change Query.column k = Query.column j at hj
        have hk := Query.column.inj hj
        subst j
        simp [queriedColumns]
      | entry a b =>
        change Query.entry a b = Query.column j at hj
        cases hj
    · rcases z with ⟨q,p⟩
      cases q <;> simp [queriedColumns, ih y hy j hj]

omit [Fintype I] in
theorem edges_cover (ts : Trace I) :
    ∀ z ∈ ts, ∀ i j, z.1 = .entry i j → i ≠ j → (i,j) ∈ scalarEdges ts := by
  induction ts with
  | nil =>
    intro z hz
    simp at hz
  | cons z ts ih =>
    intro y hy i j hj hij
    simp only [List.mem_cons] at hy
    rcases hy with heq | hy
    · subst y
      rcases z with ⟨q,p⟩
      cases q with
      | column k =>
        change Query.column k = Query.entry i j at hj
        cases hj
      | entry a b =>
        change Query.entry a b = Query.entry i j at hj
        injection hj with hi hj'
        subst i
        subst j
        simp [scalarEdges,hij]
    · rcases z with ⟨q,p⟩
      cases q with
      | column k =>
        simpa [scalarEdges] using ih y hy i j hj hij
      | entry a b =>
        by_cases hab : a = b <;> simp [scalarEdges,hab,ih y hy i j hj hij]

omit [Fintype I] in
theorem edges_noloop (ts : Trace I) :
    ∀ e ∈ scalarEdges ts, e.1 ≠ e.2 := by
  induction ts with
  | nil =>
    intro e he
    simp [scalarEdges] at he
  | cons z ts ih =>
    rcases z with ⟨q,p⟩
    cases q with
    | column k =>
      simpa [scalarEdges] using ih
    | entry a b =>
      by_cases hab : a = b
      · simpa [scalarEdges,hab] using ih
      · intro e he
        simp only [scalarEdges,hab,ite_false,List.mem_cons] at he
        rcases he with rfl | he
        · exact hab
        · exact ih e he

def columnSet (ts : Trace I) : Finset I := (queriedColumns ts).toFinset

omit [Fintype I] in
theorem canonical_covers (ts : Trace I) :
    Covers ts (columnSet ts) (scalarEdges ts) := by
  constructor
  · intro z hz j hj
    simpa [columnSet] using columns_cover ts z hz j hj
  · intro z hz i j hj hij _ _
    exact Or.inl (edges_cover ts z hz i j hj hij)

omit [Fintype I] in
theorem canonical_clear_replays {O : Type w}
    (step : Trace I → Action (Query I) O)
    (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (x : I → Avoidance.Label r) (s : I → Bool)
    {ts h : Trace I} {out : O}
    (hr : Valid step (oracle (diag d)) ts h out)
    (hf : Avoidance.clear (columnSet ts) (scalarEdges ts) x) :
    Valid step (oracle (Capture.gram d (labelMap x) s)) ts h out :=
  clear_replays step d hd x s hr (canonical_covers ts) hf

/-- Direct checked-API probability antecedent for a fixed tape. -/
theorem canonical_graph {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (ts : Trace I) :
    (1-p)^(columnSet ts).card *
      (max 0 (1-Avoidance.rate p r))^(scalarEdges ts).length ≤
      Avoidance.prob p (columnSet ts) (scalarEdges ts) r :=
  Avoidance.graph hp hp' hr (columnSet ts) (scalarEdges ts) (edges_noloop ts)

end AdaptiveCapture
