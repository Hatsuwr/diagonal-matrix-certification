module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! A killed exponential of the reciprocal excess trace, and the drift clock.
    All quantities in this file are real. -/
namespace RPC
open Real
noncomputable section

def gate (r ε τ T : ℝ) : ℝ :=
  if (1 + ε) * τ < T then exp (-(2*r*ε*τ)/(T-τ)) else 0

lemma gate_nonneg (r ε τ T : ℝ) : 0 ≤ gate r ε τ T := by
  unfold gate
  split <;> positivity

lemma gate_bound {r ε τ T : ℝ} (hr : 0 < r) (he : 0 < ε) (ht : 0 < τ) :
    gate r ε τ T ≤ 1 := by
  unfold gate
  split
  next h =>
    have hT : 0 < T-τ := by nlinarith
    exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hT.le)
  exact zero_le_one

lemma gate_mono {r ε τ T U : ℝ} (hr : 0 < r) (he : 0 < ε) (ht : 0 < τ)
    (hu : U ≤ T) : gate r ε τ U ≤ gate r ε τ T := by
  by_cases h : (1+ε)*τ < U
  · rw [gate, ite_eq_left h, gate, ite_eq_left (h.trans_le hu), exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    have : 0 < U - τ := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) this (by linarith)
  rw [gate, ite_eq_right h]
  exact gate_nonneg .. 

lemma gate_lower {r ε τ T : ℝ} (hr : 0 < r) (he : 0 < ε) (ht : 0 < τ)
    (h : (1+ε)*τ < T) : 1 ≤ exp (2*r) * gate r ε τ T := by
  rw [gate, ite_eq_left h, ← exp_add, one_le_exp_iff, neg_div, ← sub_eq_add_neg, sub_nonneg]
  have hT : 0 < T-τ := by nlinarith
  rw [div_le_iff₀ hT]
  nlinarith [mul_lt_mul_of_pos_left (show ε*τ < T-τ by linarith) hr]

lemma exp_drop {z d u : ℝ} (hd0 : 0 ≤ d) (hz : 0 ≤ z) (h : u ≤ d) (h' : u ≤ d*z) :
    d * exp (-z) ≤ d - u/2 := by
  have hd : 0 ≤ d - u/2 := by linarith
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos z)]
  exact le_trans (show d ≤ (d-u/2)*(z+1) by nlinarith [mul_le_mul_of_nonneg_right h hz])
    (mul_le_mul_of_nonneg_left (add_one_le_exp z) hd)

lemma gate_step {r ε τ T U d q : ℝ} (hr : 0 < r) (he : 0 < ε) (ht : 0 < τ)
    (h : (1+ε)*τ < T) (hu : U ≤ T) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (hdrop : d - q ≤ (2*r/(T-τ)) * (d*(T-U))) :
    d * gate r ε τ U ≤ gate r ε τ T * (d - ε*τ/(T-τ)*(d-q)/2) := by
  have hT : 0 < T - τ := by nlinarith
  have ha : ε*τ/(T-τ) ≤ 1 := (div_le_one hT).mpr (by linarith)
  have ha0 : 0 ≤ ε*τ/(T-τ) := by positivity
  have hl : ε*τ/(T-τ)*(d-q) ≤ d :=
    (mul_le_mul_of_nonneg_left (sub_le_self d hq) ha0).trans (mul_le_of_le_one_left hd ha)
  by_cases hv : (1+ε)*τ < U
  · have hU : 0 < U - τ := by nlinarith
    let z := (ε*τ/(T-τ)) * (2*r/(T-τ)) * (T-U)
    have hz : 0 ≤ z := by unfold z; exact mul_nonneg (by positivity) (sub_nonneg.mpr hu)
    have hz' : ε*τ/(T-τ)*(d-q) ≤ d*z := by
      refine (mul_le_mul_of_nonneg_left hdrop ha0).trans_eq ?_
      unfold z
      ring
    have hi : -(2*r*ε*τ)/(U-τ) ≤ -(2*r*ε*τ)/(T-τ) + -z := by
      have hratio : 1/(T-τ) ≤ 1/(U-τ) :=
        div_le_div_of_nonneg_left zero_le_one hU (by linarith)
      have hineq := mul_le_mul_of_nonneg_left hratio
        (show 0 ≤ 2*r*ε*τ*(T-U)/(T-τ) by
          exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) hT.le)
      unfold z
      field_simp at hineq ⊢
      nlinarith
    rw [gate, ite_eq_left hv, gate, ite_eq_left h]
    refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hi) hd).trans ?_
    rw [exp_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (exp_drop hd hz hl hz') (exp_pos _).le
  rw [gate, ite_eq_right hv, mul_zero]
  exact mul_nonneg (gate_nonneg ..) (by linarith)

end
end RPC
