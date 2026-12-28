module

public import P10.GameExhaustion

@[expose] public section

/-! Add an always-abstaining tape at the desired probability. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace P10.Game
variable {X : Type} [MeasurableSpace X]

def thinLaw (μ : ProbabilityMeasure X) (ρ : ℝ≥0∞) : Measure (X ⊕ Unit) :=
  ρ • (μ : Measure X).map Sum.inl + (1-ρ) • Measure.dirac (.inr ())

theorem thin_prob (μ : ProbabilityMeasure X) {ρ : ℝ≥0∞} (hρ : ρ ≤ 1) :
    IsProbabilityMeasure (thinLaw μ ρ) := by
  constructor
  rw [thinLaw,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.map_apply measurable_inl MeasurableSet.univ,preimage_univ,
    measure_univ,measure_univ,mul_one,mul_one,add_tsub_cancel_of_le hρ]

theorem inl_measurable {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet ((Sum.inl '' S) : Set (X ⊕ Unit)) := by
  apply measurableSet_sum_iff.mpr
  constructor
  · rwa [Set.preimage_image_eq _ Sum.inl_injective]
  · have he : Sum.inr ⁻¹' ((Sum.inl '' S) : Set (X ⊕ Unit)) = ∅ := by
      ext u
      simp
    rw [he]
    exact MeasurableSet.empty

theorem thin_apply (μ : ProbabilityMeasure X) (ρ : ℝ≥0∞) {S : Set X} (hS : MeasurableSet S) :
    thinLaw μ ρ (Sum.inl '' S) = ρ * (μ : Measure X) S := by
  rw [thinLaw,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.map_apply measurable_inl (inl_measurable hS),
    Set.preimage_image_eq _ Sum.inl_injective,Measure.dirac_apply' _ (inl_measurable hS),
    indicator_of_notMem (by simp : Sum.inr () ∉ (Sum.inl '' S : Set (X ⊕ Unit))),
    mul_zero,add_zero]

#print axioms thin_prob
#print axioms thin_apply
end P10.Game
