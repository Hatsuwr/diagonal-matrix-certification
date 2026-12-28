module

public import P10.ArcBase

@[expose] public section

/-! Equivalence of dot-product caps and closed balls in the phase metric. -/
noncomputable section
open MeasureTheory Set Real Metric
open scoped ENNReal
namespace P10.Arc

theorem width_nonneg {E : ℝ} (he : 0 ≤ E) : 0 ≤ width E :=
  Real.arcsin_nonneg.mpr (div_nonneg he zero_le_two)

theorem twice_width_cos {E : ℝ} (he : 0 ≤ E) (ht : E < 1) :
    cos (2 * width E) = 1 - E^2/2 := by
  rw [width,cos_two_mul,cos_arcsin,Real.sq_sqrt (by nlinarith)]
  ring

theorem small {E : ℝ} (he : 0 ≤ E) (ht : E < 1) :
    2 * width E < π / 2 := by
  by_contra! h
  have h₁ : 2 * width E ≤ π := by
    unfold width
    linarith [arcsin_le_pi_div_two (E/2)]
  have h₂ := cos_le_cos_of_nonneg_of_le_pi (half_pos pi_pos).le h₁ h
  rw [cos_pi_div_two,twice_width_cos he ht] at h₂
  nlinarith

theorem chord_sq (x y : Θ) :
    ‖phase x - phase y‖ ^ 2 = 2 - 2 * cos (dist x y) := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_phase,norm_phase,← dot]
  change 1 ^ 2 + 1 ^ 2 - 2 * (phase x * star (phase y)).re = _
  ring

theorem chord_iff {E : ℝ} (he : 0 ≤ E) (ht : E < 1) (x y : Θ) :
    ‖phase x - phase y‖ ≤ E ↔ dist x y ≤ 2 * width E := by
  have h₀ := chord_sq x y
  have h₁ := twice_width_cos he ht
  have h₂ := width_nonneg he
  constructor
  · intro h
    by_contra! hd
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith) (dist_pi x y) hd
    nlinarith [norm_nonneg (phase x - phase y)]
  · intro h
    have h₃ : 2 * width E ≤ π := by linarith [small he ht,pi_pos]
    have := cos_le_cos_of_nonneg_of_le_pi dist_nonneg h₃ h
    nlinarith

theorem width_cos (E : ℝ) : cos (width E) = Real.sqrt (4 - E^2) / 2 := by
  rw [width,cos_arcsin,show 1 - (E/2)^2 = (4 - E^2) / 4 by ring,
    Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
  rw [show Real.sqrt 4 = 2 by exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]

theorem dot_iff {E : ℝ} (he : 0 ≤ E) (x y : Θ) :
    Real.sqrt (4-E^2)/2 ≤ (phase x * star (phase y)).re ↔ dist x y ≤ width E := by
  rw [dot,← width_cos]
  have hs : width E ≤ π := (arcsin_le_pi_div_two _).trans (half_le_self pi_pos.le)
  constructor
  · intro h
    by_contra! hd
    exact (cos_lt_cos_of_nonneg_of_le_pi (width_nonneg he) (dist_pi x y) hd).not_ge h
  · exact cos_le_cos_of_nonneg_of_le_pi dist_nonneg hs

theorem dot_mass {E : ℝ} (he : 0 ≤ E) {z : ℂ} (hn : ‖z‖ = 1) :
    law {u | Real.sqrt (4-E^2)/2 ≤ (z * star (phase u)).re} = portion E := by
  obtain ⟨x,rfl⟩ := phase_onto z hn
  have heq : {u | Real.sqrt (4-E^2)/2 ≤ (phase x * star (phase u)).re} =
      closedBall x (width E) := by
    ext y
    rw [mem_closedBall,dist_comm]
    exact dot_iff he x y
  rw [heq]
  exact ball_mass x ((arcsin_le_pi_div_two _).trans (half_le_self pi_pos.le))

#print axioms chord_iff
#print axioms dot_mass
end P10.Arc
