module

public import P10X.Grid
public import P10.TwoCoverage

@[expose] public section

/-!
Irrational phase criterion for the compact game of two unread columns.
The angular coverage hypothesis comes from the optimal-risk inequality
for the actual matrix game. Atomlessness is stated in terms of splitting
every positive measurable set, including sets with infinitely many points.
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal

namespace P10.Two
set_option maxHeartbeats 650000

/-- Both the pointwise and the measurable-set conclusions are explicit. -/
def Diffuse {X : Type} [MeasurableSpace X] (μ : Measure X) : Prop :=
  (∀ x : X, μ {x} = 0) ∧
  ∀ s : Set X, MeasurableSet s → 0 < μ s →
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s

/-- On a compact space, use outer regularity to give each point an open
neighborhood of smaller measure than s. Intersect the finite subcover with s. -/
theorem diffuse_of_null {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [μ.OuterRegular]
    (h : ∀ x : X, μ {x} = 0) : Diffuse μ := by
  refine ⟨h,?_⟩
  intro s hs hp
  have hU (x : X) : ∃ U : Set X, {x} ⊆ U ∧ IsOpen U ∧ μ U < μ s :=
    Set.exists_isOpen_lt_of_lt {x} _ (by rw [h]; exact hp)
  choose U hmem hopen hsm using hU
  have hcover : Set.univ ⊆ ⋃ x, U x :=
    fun x _ => Set.mem_iUnion.mpr ⟨x,hmem x (Set.mem_singleton x)⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  have hsub : s ⊆ ⋃ x ∈ F, s ∩ U x := by
    intro z hz
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hF (Set.mem_univ z))
    obtain ⟨hx',hxu⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx',hz,hxu⟩⟩
  have hsum := hp.trans_le ((measure_mono hsub).trans
    (measure_biUnion_finset_le F (fun x => s ∩ U x)))
  have hex : ∃ x ∈ F, 0 < μ (s ∩ U x) := by
    by_contra! hno
    exact hsum.not_ge (sum_nonpos hno)
  obtain ⟨x,_,hpos⟩ := hex
  exact ⟨s ∩ U x,Set.inter_subset_left,hs.inter (hopen x).measurableSet,hpos,
    (measure_mono Set.inter_subset_right).trans_lt (hsm x)⟩

variable {I : Type} [Fintype I] [DecidableEq I] {r q : ℕ} {ε a : ℝ}
    {correct : Prop}

/-- Every play misses some pair. Use the coverage constraints on that pair. -/
theorem diffuse_of_coverage (hn : 2 ≤ Fintype.card I)
    {μ : Measure (Plays I r ε correct)} [IsProbabilityMeasure μ]
    (ha : 0 ≤ a) (hi : Irrational (a/π))
    (hc : ∀ E : Edge I, Coverage μ E a) : Diffuse μ := by
  apply diffuse_of_null
  intro x
  have hx : x ∈ ⋃ E : Edge I, missed E := by rw [covering hn]; exact Set.mem_univ _
  obtain ⟨E,hx⟩ := Set.mem_iUnion.mp hx
  exact Arc.null_of_irrational_cover ha hi (missed_open E).measurableSet
    (fun u => {y | (y,u) ∈ covered E})
    (fun _ => (hc E).measurable.preimage measurable_prodMk_right)
    (fun u y h => (hc E).subset y u h) (hc E).cap (hc E).lower hx

/-- If the unconstrained radius is available, either contract gives the same
conclusion, including at the tie. The assertion only uses the risk bound. -/
theorem unrestricted_diffuse (hr : 1 ≤ r) (hn : Fintype.card I = r+q+1)
    (hε : 0 ≤ ε) (hE : ε*q < 1)
    {μ : Measure (Plays I r ε correct)} [IsProbabilityMeasure μ]
    (hμ : OptimalLaw μ (Arc.portion (ε*q)))
    (hi : Irrational (Arc.width (ε*q) / π)) : Diffuse μ :=
  diffuse_of_coverage (by omega) (Arc.width_nonneg (by positivity)) hi
    (unrestricted_coverage hr hn hε hE hμ)

/-- Paper 10, irrational direction. Contract C has correct = True and needs
no further radius restriction. Under I, the unconstrained radius must fit. -/
theorem irrational_phase (hr : 1 ≤ r) (hn : Fintype.card I = r+q+1)
    (hε : 0 ≤ ε) (hE : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hcontract : correct ∨ Real.sqrt (4-(ε*q)^2) ≤ limit (ε*q) ε)
    {μ : Measure (Plays I r ε correct)} [IsProbabilityMeasure μ]
    (hμ : OptimalLaw μ (arcFraction (ε*q) (bestWeight (ε*q) ε)))
    (hi : Irrational (arccos (cutoff (ε*q) (bestWeight (ε*q) ε)) / π)) :
    Diffuse μ := by
  have h₀ : 0 ≤ ε*q := by positivity
  unfold bestWeight at hi hμ
  rcases le_or_gt (Real.sqrt (4-(ε*q)^2)) (limit (ε*q) ε) with h|h
  · rw [min_eq_right h,unconstrained_fraction h₀ hE] at hμ
    rw [min_eq_right h] at hi
    have he := (ENNReal.ofReal_eq_ofReal_iff
      (div_nonneg (arccos_nonneg (cutoff (ε*q) (Real.sqrt (4-(ε*q)^2)))) pi_pos.le)
      (div_nonneg (Arc.width_nonneg h₀) pi_pos.le)).mp (unconstrained_fraction h₀ hE)
    rw [he] at hi
    exact unrestricted_diffuse hr hn hε hE hμ hi
  · rw [min_eq_left h.le] at hμ hi
    have he : correct = True := eq_true (hcontract.resolve_right h.not_ge)
    subst correct
    exact diffuse_of_coverage (by omega) (arccos_nonneg _) hi
      (clipped_coverage hr hn hε hE hmin h.le hμ)

/-- The complex example of order three and rank one, under both contracts. -/
theorem three_diffuse (hn : Fintype.card I = 3)
    {μ : Measure (Plays I 1 (1/2) correct)} [IsProbabilityMeasure μ]
    (hμ : OptimalLaw μ (Arc.portion (1/2))) : Diffuse μ := by
  apply unrestricted_diffuse (q := 1) le_rfl hn (by norm_num) (by norm_num)
  · simpa using hμ
  · simpa using Arc.quarter_irrational

end P10.Two

#print axioms P10.Two.diffuse_of_null
#print axioms P10.Two.diffuse_of_coverage
#print axioms P10.Two.unrestricted_diffuse
#print axioms P10.Two.irrational_phase
#print axioms P10.Two.three_diffuse
