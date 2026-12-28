module

public import P10.ArcDiameter
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-! Average failure via the phase law. Joint measurability is only needed
for the compact actions, after the arbitrary-tape reduction. -/
noncomputable section
open MeasureTheory Set Real Metric
open scoped ENNReal
namespace P10.Arc

theorem section_bound {E : ℝ} (he : 0 ≤ E) (ht : E < 1) (F : Set Θ)
    (hd : ∀ u ∉ F, ∀ v ∉ F, ‖phase u - phase v‖ ≤ E) :
    1 - portion E ≤ law F := by
  have h := diameter_le he ht Fᶜ hd
  apply tsub_le_iff_right.mpr
  calc
    1 = law Set.univ := measure_univ.symm
    _ = law (F ∪ Fᶜ) := by rw [union_compl_self]
    _ ≤ law F + law Fᶜ := measure_union_le _ _
    _ ≤ law F + portion E := add_le_add_right h _

variable {X : Type} [MeasurableSpace X]

theorem average_product (ν : Measure X) (M : Set X) (hM : MeasurableSet M)
    (F : Set (X × Θ)) (hF : MeasurableSet F)
    {E : ℝ} (he : 0 ≤ E) (ht : E < 1)
    (hd : ∀ x ∈ M, ∀ u, (x,u) ∉ F → ∀ v, (x,v) ∉ F → ‖phase u - phase v‖ ≤ E) :
    ν M * (1 - portion E) ≤ (ν.prod law) F := by
  rw [Measure.prod_apply hF,mul_comm,← lintegral_indicator_const hM]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ M
  · rw [indicator_of_mem hx]
    exact section_bound he ht _ (hd x hx)
  · rw [indicator_of_notMem hx]
    exact bot_le

theorem average (ν : Measure X) [SFinite ν] (M : Set X) (hM : MeasurableSet M)
    (F : Set (X × Θ)) (hF : MeasurableSet F)
    {E : ℝ} (he : 0 ≤ E) (ht : E < 1)
    (hd : ∀ x ∈ M, ∀ u, (x,u) ∉ F → ∀ v, (x,v) ∉ F → ‖phase u - phase v‖ ≤ E) :
    ν M * (1 - portion E) ≤ ⨆ u, ν {x | (x,u) ∈ F} := by
  refine (average_product ν M hM F hF he ht hd).trans ?_
  rw [Measure.prod_apply_symm hF]
  calc
    _ ≤ ∫⁻ _ : Θ, (⨆ u, ν {x | (x,u) ∈ F}) ∂law :=
      lintegral_mono (fun u => le_iSup (fun v => ν {x | (x,v) ∈ F}) u)
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

#print axioms average
end P10.Arc
