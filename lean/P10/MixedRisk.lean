module

public import P10.TwoExact

@[expose] public section

/-! Mixed column and entry budgets. A plan specifies oriented scalar reads,
while the adversarial alternatives are indexed by unordered pairs. Counting
the unread pairs is done before averaging, so no symmetry of a lower-bound
policy is assumed. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Mixed
open MeasureTheory UpperUnreadMatrix P10.Global P10.Two
open scoped ENNReal
set_option maxHeartbeats 850000

abbrev Plays (I : Type) [Fintype I] [DecidableEq I] (k e r : ℕ) (ε : ℝ) (correct : Prop) :=
  Game.Play (uniform I) k e r r ε correct

abbrev game (I : Type) [Fintype I] [DecidableEq I] (k e r : ℕ) (ε : ℝ)
    (correct realOnly : Prop) :=
  Game.scenarios (uniform I) k e r r ε correct (inputs I realOnly)

abbrev bounds (I : Type) [Fintype I] [DecidableEq I] (k e r : ℕ) (ε : ℝ)
    (correct realOnly total : Prop) (ρ : ℝ≥0∞) :=
  Game.bounds (uniform I) k e r r ε correct total (inputs I realOnly) ρ

def missCount (I : Type) [Fintype I] (k e : ℕ) :=
  (Fintype.card I - min k (Fintype.card I)).choose 2 - e

variable {I : Type} [Fintype I] [DecidableEq I] {k e r q : ℕ} {ε : ℝ}
    {correct realOnly : Prop} {p b ρ : ℝ≥0∞}

def unread (u : Plan I k e) : Finset (Finset I) :=
  u.val.1ᶜ.powersetCard 2 \ u.val.2.image (fun a => ({a.1,a.2} : Finset I))

def omitted (u : Plan I k e) (E : Edge I) : Prop := E.val ∈ unread u

theorem miss_hidden {p : Plan I k e} {E : Edge I}
    (hm : omitted p E) (z : ℂ) :
    Miss p (unorderedHits (pair (left E) (right E) z)) := by
  obtain ⟨hcol,hentry⟩ := mem_sdiff.mp hm
  intro a b _ hhit
  obtain ⟨⟨x,y⟩,hxy,hE⟩ := mem_image.mp hhit
  have he := (hit_mem_iff _ _).mp hxy
  have he' := mem_singleton.mp (pair_within E z x y he.1 he.2)
  change ({x,y} : Finset I) = {a,b} at hE
  rw [hE] at he'
  refine ⟨mem_compl.mp ((mem_powersetCard.mp hcol).1 (by rw [←he']; simp)),?_⟩
  exact fun hab => hentry (mem_image.mpr ⟨(a,b),hab,he'⟩)

theorem count_unread (u : Plan I k e) : missCount I k e ≤ (unread u).card := by
  have hc : u.val.1.card ≤ min k (Fintype.card I) := le_min u.property.1 (card_le_univ _)
  have ha := Nat.choose_le_choose 2 (Nat.sub_le_sub_left hc (Fintype.card I))
  have hb : (u.val.2.image (fun a => ({a.1,a.2} : Finset I))).card ≤ e :=
    card_image_le.trans u.property.2
  unfold unread missCount
  refine le_trans ?_ (le_card_sdiff _ _)
  rw [card_powersetCard,card_compl]
  omega

theorem count_omitted (u : Plan I k e) :
    missCount I k e ≤ (univ.filter (fun E : Edge I => omitted u E)).card := by
  have hj : unread u ⊆ (univ.filter (fun E : Edge I => omitted u E)).image Subtype.val := by
    intro a ha
    have he : a ∈ (univ : Finset I).powersetCard 2 :=
      mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp (mem_sdiff.mp ha).1).2⟩
    exact mem_image.mpr ⟨⟨a,he⟩,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  exact (count_unread u).trans ((card_le_card hj).trans card_image_le)

def missed (E : Edge I) : Set (Plays I k e r ε correct) :=
  {x | omitted x.1.plan E}

theorem missed_open (E : Edge I) : IsOpen (missed E : Set (Plays I k e r ε correct)) := by
  have h : IsOpen {t : Game.Pattern I k e | omitted t.plan E} := isOpen_discrete _
  exact h.preimage continuous_fst

theorem pair_cost_le (μ : ProbabilityMeasure (Plays I k e r ε correct))
    (E : Edge I) {z : ℂ} (hz : ‖z‖≤1) (hreal : realOnly → z.im = 0) :
    (μ : Measure (Plays I k e r ε correct)) (Game.bad (pair (left E) (right E) z)) ≤
      ⨆ a, Game.cost (game I k e r ε correct realOnly) μ a :=
  le_iSup (Game.cost (game I k e r ε correct realOnly) μ)
    ⟨_,pair_input (edge_ne E) hz,fun h => pair_real (edge_ne E) (hreal h)⟩

def angular (E : Edge I) : Set (Plays I k e r ε correct × Arc.Θ) :=
  {x | x.1 ∈ missed E ∧ x.1.2.val ∉ Game.win
    (pair (left E) (right E) (Arc.phase x.2)) r ε}

theorem angular_open (E : Edge I) :
    IsOpen (angular E : Set (Plays I k e r ε correct × Arc.Θ)) := by
  let A := fun x : Plays I k e r ε correct × Arc.Θ => pair (left E) (right E) (Arc.phase x.2)
  let B := fun x : Plays I k e r ε correct × Arc.Θ => x.1.2.val
  have hA : Continuous A := (pair_cont (edge_ne E)).comp (Arc.phase_cont.comp continuous_snd)
  have hB : Continuous B := continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
  have hF := isOpen_lt ((continuous_const (y := (1+ε))).mul ((Game.tail_cont r).comp hA))
    (Game.trace_cont.comp (hA.sub hB))
  have hm : IsOpen (missed E : Set (Plays I k e r ε correct)) := missed_open E
  simpa [angular,Game.win,A,B,Set.inter_def] using (hm.preimage continuous_fst).inter hF

theorem least (k e : ℕ) (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε) (hρ : ρ ≤ 1)
    (correct realOnly total : Prop) :
    IsLeast (bounds I k e r ε correct realOnly total ρ)
      (ρ * Game.value (game I k e r ε correct realOnly)) := by
  obtain ⟨x⟩ := play_exists hr hn hε correct
  have : Nonempty (Plays I k e r ε correct) := ⟨⟨⟨emptyPlan I k e⟩,x.2⟩⟩
  exact Game.minimax (uniform_simplex (by omega)) hε hρ (fun _ ha => ha.1)

theorem expected_misses (μ : Measure (Plays I k e r ε correct)) [IsProbabilityMeasure μ] :
    (missCount I k e : ℝ≥0∞) ≤ ∑ E : Edge I, μ (missed E) := by
  let f (E : Edge I) : Plays I k e r ε correct → ℝ≥0∞ := (missed E).indicator 1
  have hf (E : Edge I) : Measurable (f E) :=
    measurable_const.indicator (missed_open E).measurableSet
  calc
    _ = ∫⁻ _x, (missCount I k e : ℝ≥0∞) ∂μ := by
      rw [lintegral_const,measure_univ,mul_one]
    _ ≤ ∫⁻ x, ∑ E : Edge I, f E x ∂μ := by
      apply lintegral_mono
      intro x
      have ht : (∑ E : Edge I, f E x) =
          ∑ E : Edge I with omitted x.1.plan E, (1 : ℝ≥0∞) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro E _
        by_cases h : omitted x.1.plan E <;> simp [f,missed,h]
      change (missCount I k e : ℝ≥0∞) ≤ ∑ E : Edge I, f E x
      rw [ht,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast count_omitted x.1.plan
    _ = _ := by
      rw [lintegral_finsetSum _ (fun E _ => hf E)]
      exact sum_congr rfl fun E _ => lintegral_indicator_one (missed_open E).measurableSet

theorem spread (hn : 2 ≤ Fintype.card I) (μ : Measure (Plays I k e r ε correct))
    [IsProbabilityMeasure μ] (h : ∀ E : Edge I, μ (missed E) * p ≤ b) :
    pairRate I * ((missCount I k e : ℝ≥0∞) * p) ≤ b := by
  calc
    _ ≤ pairRate I * ((∑ E : Edge I, μ (missed E))*p) :=
      mul_le_mul' le_rfl (mul_le_mul' (expected_misses μ) le_rfl)
    _ ≤ pairRate I * ∑ _ : Edge I, b := by
      rw [sum_mul]
      exact mul_le_mul' le_rfl (sum_le_sum fun E _ => h E)
    _ = b := by rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,pairRate_cancel hn,one_mul]

end P10.Mixed
