module
public import RPC.Integrated
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section
/-! Exact arithmetic for the first stage and logarithms of the 2114-pivot example. -/
namespace RPC.FiniteRun
open Real
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

lemma start :
    ((100:ℕ).factorial:ℝ)*(((100+246:ℕ).choose 100):ℝ) ≤
      (1+(2387:ℝ)/250)^246*(1/50000) := by
  rw [← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose]
  norm_num [Nat.descFactorial]

lemma rate : (0.03874:ℝ) ≤ -log (1-19/500) := by
  have h := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 19/981)
    (by norm_num) 2
  rw [show (1+(19:ℝ)/981)/(1-19/981)=(1-19/500)⁻¹ by norm_num,log_inv] at h
  norm_num [Finset.sum_range_succ] at h
  norm_num
  linarith

lemma finish : -log ((1:ℝ)/1000-1/50000) ≤ 6.93 := by
  rw [← log_inv,log_le_iff_le_exp (by norm_num),
    show (6.93:ℝ)=(7:ℕ)*1+(-0.035 + -0.035) by norm_num,exp_add,exp_add,exp_natCast_mul]
  have he : (2.71828:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hl := add_one_le_exp (-0.035)
  exact le_trans (by norm_num : ((1:ℝ)/1000-1/50000)⁻¹ ≤ 2.71828^7*((-0.035+1)*(-0.035+1)))
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) he 7)
      (mul_self_le_mul_self (by norm_num) hl) (by norm_num) (by positivity))

lemma span : log (((2387:ℝ)/250)/(1/10)) ≤ 4.56 := by
  have h := Real.sum_range_sub_log_div_le (by norm_num : |(787:ℝ)/3987| < 1) 3
  have h' := (abs_le.mp h).2
  rw [show ((2387:ℝ)/250)/(1/10)=2^6*((1+787/3987)/(1-787/3987)) by norm_num,
    log_mul (by norm_num) (by norm_num),log_pow]
  norm_num [Finset.sum_range_succ] at h' ⊢
  linarith [Real.log_two_lt_d9]
end
end RPC.FiniteRun
