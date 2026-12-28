module

public import P10.ArcCos

@[expose] public section

/-! The cap bound uses a different center on each section. No measurable
selection of those centers is assumed. -/
noncomputable section
open MeasureTheory Set Real Metric
open scoped ENNReal
namespace P10.Arc
variable {X : Type} [MeasurableSpace X]

theorem average_bound (ν : Measure X) [SFinite ν] (M : Set X) (hM : MeasurableSet M)
    (F : Set (X × Θ)) (hF : MeasurableSet F) {q : ℝ≥0∞}
    (h : ∀ x ∈ M, law {u | (x,u) ∉ F} ≤ q) :
    ν M * (1 - q) ≤ ⨆ u, ν {x | (x,u) ∈ F} := by
  apply le_trans (b := (ν.prod law) F)
  · rw [Measure.prod_apply hF,mul_comm,← lintegral_indicator_const hM]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ M
    · rw [indicator_of_mem hx]
      apply tsub_le_iff_right.mpr
      calc
        1 = law Set.univ := measure_univ.symm
        _ = law (Prod.mk x ⁻¹' F ∪ (Prod.mk x ⁻¹' F)ᶜ) := by rw [union_compl_self]
        _ ≤ law (Prod.mk x ⁻¹' F) + law (Prod.mk x ⁻¹' F)ᶜ := measure_union_le _ _
        _ ≤ _ := add_le_add_right (h x hx) _
    · rw [indicator_of_notMem hx]
      exact bot_le
  · rw [Measure.prod_apply_symm hF]
    exact (lintegral_mono (μ:=law) (fun u => le_iSup (fun v => ν {x | (x,v) ∈ F}) u)).trans_eq
      (by rw [lintegral_const,measure_univ,mul_one])

theorem dot_swap (z w : ℂ) : (z * star w).re = (w * star z).re := by
  simp [Complex.mul_re]
  ring

theorem average_cap (ν : Measure X) [SFinite ν] (M : Set X) (hM : MeasurableSet M)
    (F : Set (X × Θ)) (hF : MeasurableSet F) {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1)
    (hd : ∀ x ∈ M, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ u, (x,u) ∉ F → c ≤ (phase u * star z).re) :
    ν M * (1 - ENNReal.ofReal (arccos c / π)) ≤ ⨆ u, ν {x | (x,u) ∈ F} := by
  apply average_bound ν M hM F hF
  intro x hx
  obtain ⟨z,hz,h⟩ := hd x hx
  rw [← dot_arccos hc hu hz]
  apply measure_mono
  intro u hu'
  exact (h u hu').trans_eq (dot_swap _ _)

#print axioms average_cap
end P10.Arc
