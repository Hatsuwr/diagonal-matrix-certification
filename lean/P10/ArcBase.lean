module

public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-! Normalized angular measure and the chordal diameter test. -/
noncomputable section
open MeasureTheory Set Real Metric
open scoped ENNReal
namespace P10.Arc

abbrev Θ := AddCircle (2 * π)

local instance : Fact (0 < 2*π) := ⟨two_pi_pos⟩

def phase (x : Θ) : ℂ := (Angle.toCircle x : ℂ)
def width (E : ℝ) := arcsin (E/2)
def portion (E : ℝ) : ℝ≥0∞ := ENNReal.ofReal (width E / π)

def law : Measure Θ := (ENNReal.ofReal (2*π))⁻¹ • volume

instance lawProb : IsProbabilityMeasure law := by
  constructor
  unfold law
  rw [smul_apply,smul_eq_mul,AddCircle.measure_univ]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr two_pi_pos).ne' ENNReal.ofReal_ne_top

@[simp] theorem norm_phase (x : Θ) : ‖phase x‖ = 1 :=
  Circle.norm_coe _

theorem phase_cont : Continuous phase := by
  unfold phase
  change Continuous (fun x : Real.Angle => (x.toCircle : ℂ))
  simp_rw [Angle.coe_toCircle]
  exact (Complex.continuous_ofReal.comp Angle.continuous_cos).add
    ((Complex.continuous_ofReal.comp Angle.continuous_sin).mul continuous_const)

theorem phase_onto (z : ℂ) (hn : ‖z‖ = 1) : ∃ x : Θ, phase x = z := by
  refine ⟨(z.arg : Real.Angle),?_⟩
  have h := Complex.norm_mul_cos_add_sin_mul_I z
  rw [hn,Complex.ofReal_one,one_mul] at h
  change ((z.arg : Angle).toCircle : ℂ) = z
  rwa [Angle.coe_toCircle,Angle.cos_coe,Angle.sin_coe,Complex.ofReal_cos,Complex.ofReal_sin]

def lift (x : Θ) : ℝ := Angle.toReal x

@[simp] theorem lift_coe (x : Θ) : (lift x : Θ) = x := Angle.coe_toReal x

theorem norm_coe {t : ℝ} (ht : |t| ≤ π) : ‖(t : Θ)‖ = |t| := by
  apply (AddCircle.norm_coe_eq_abs_iff _ two_pi_pos.ne').mpr
  rw [abs_of_pos two_pi_pos]
  linarith

theorem lift_abs (x : Θ) : |lift x| = ‖x‖ := by
  have h := norm_coe (show |lift x| ≤ π from Angle.abs_toReal_le_pi x)
  rwa [lift_coe,eq_comm] at h

theorem dist_pi (x y : Θ) : dist x y ≤ π := by
  rw [dist_eq_norm,← lift_abs]
  exact Angle.abs_toReal_le_pi (x-y)

private theorem dotAngle (a b : Angle) :
    ((a.toCircle : ℂ) * star (b.toCircle : ℂ)).re = cos (a-b).toReal := by
  rw [Angle.cos_toReal]
  induction a using Angle.induction_on with
  | h a =>
    induction b using Angle.induction_on with
    | h b =>
      rw [← Angle.coe_sub,Angle.cos_coe,Real.cos_sub,Angle.coe_toCircle,Angle.coe_toCircle]
      simp [Complex.mul_re,-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem dot (x y : Θ) :
    (phase x * star (phase y)).re = cos (dist x y) := by
  rw [dist_eq_norm,← lift_abs,Real.cos_abs]
  exact dotAngle x y

theorem ball_mass (x : Θ) {s : ℝ} (hs : s ≤ π) :
    law (closedBall x s) = ENNReal.ofReal (s / π) := by
  rw [law,smul_apply,smul_eq_mul,AddCircle.volume_closedBall,
    min_eq_right (by linarith : 2*s ≤ 2*π),← ENNReal.div_eq_inv_mul,
    ← ENNReal.ofReal_div_of_pos two_pi_pos]
  congr 1
  field_simp

#print axioms dot
#print axioms ball_mass
end P10.Arc
