module
public import RPC.Payment
public import RPC.Examples
@[expose] public section
/-! Expected trace for the original adaptive sequential process.
The factor-two start rounds down, so the leading-one budget has only
one ceiling. The case where the pivots exhaust the rank is automatic. -/
namespace RPC
open Proof Matrix Real Block
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {ε : ℝ}

theorem start_39 (hA : A.PosSemidef) (hr : 1 ≤ r) :
    expectedResidualTrace (39*r/8) A ≤ 2*tailEigenvalueSum A hA.1 r := by
  classical
  by_cases hx : A.rank ≤ 39*r/8
  · rw [expectedResidualTrace_eq_zero_of_rank_le hA hx]
    exact mul_nonneg (by norm_num) (tailEigenvalueSum_nonneg hA r)
  have hn := Matrix.rank_le_width A
  let τ := tailEigenvalueSum A hA.1 r
  have ht : 0 < τ := tailEigenvalueSum_pos hA (by omega)
  let j := 7*r/8
  let m := 3*r+j
  have hm : 39*r/8 = r+m := by unfold m j; omega
  have hj : 7*r ≤ 8*j+7 := by unfold j; omega
  have hj' : j < r := by unfold j; omega
  let D := slope r j
  let f := fun X : Matrix (Fin n) (Fin n) ℂ =>
    if (A-X).PosSemidef then 1-2*D+(D/τ)*expectedResidualTrace m X else 0
  have h : expectation (fun X => 1-2*D+(D/τ)*expectedResidualTrace m X) r A ≤ 1 := by
    have hmono : expectation (fun X => 1-2*D+(D/τ)*expectedResidualTrace m X) r A ≤
        expectation f r A := expectation_mono hA (fun X _ hX => by simp [f,hX]) r
    refine hmono.trans (Charge.pay hA hr (by omega) (by omega)
      (weight_pos r j ht) (buy hr hj' hj ht) f ?_)
    intro X hX hh
    unfold f at hh ⊢
    split
    next hAX =>
      rw [ite_eq_left hAX] at hh
      have he : 1-2*D+(D/τ)*expectedResidualTrace m X =
          1+D*(expectedResidualTrace m X/τ-2) := by ring
      rw [he] at hh ⊢
      exact use_paths hA hX hAX hr ht rfl (by omega) rfl hh
    next hAX => simp [hAX] at hh
  have he : expectation (expectedResidualTrace m) r A = expectedResidualTrace (r+m) A := by
    rw [expectedResidualTrace_eq_expectation,expectation_add]
    congr 2
    funext X
    exact expectedResidualTrace_eq_expectation m X
  rw [expectation_affine (expectedResidualTrace m) _ _ _ hA,he] at h
  rw [hm]
  apply le_of_mul_le_mul_left _ (div_pos (show 0 < D from slope_pos hr j) ht)
  change _ ≤ D/τ * (2*τ)
  rw [mul_left_comm _ (2:ℝ),div_mul_cancel₀ _ ht.ne']
  linarith only [h]

theorem budget_39_two_stage (hA : A.PosSemidef) (hr : 1 ≤ r) (he : 0 < ε) :
    expectedResidualTrace (min n (39*r/8+⌈(r:ℝ)*(1/ε-1+log (1/ε))⌉₊)) A ≤
      (1+ε)*tailEigenvalueSum A hA.1 r := by
  refine after_start (M:=1) hA hr he (by omega) (by norm_num; exact start_39 hA hr) ?_
  refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
  rw [log_div (by norm_num) he.ne']
  unfold F
  rw [log_one]
  ring

theorem budget_39 (hA : A.PosSemidef) (hr : 1 ≤ r) (he : 0 < ε) (he1 : ε ≤ 1) :
    expectedResidualTrace (min n ⌈39*(r:ℝ)/(8*ε)⌉₊) A ≤ (1+ε)*tailEigenvalueSum A hA.1 r := by
  let N := ⌈39*(r:ℝ)/(8*ε)⌉₊
  let m := 39*r/8
  have hm : (m:ℝ) ≤ 39*r/8 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show m*8 ≤ 39*r by unfold m; omega)
  have hN : 39*(r:ℝ)/(8*ε) ≤ N := Nat.le_ceil _
  rw [show 39*(r:ℝ)/(8*ε) = 39/8*r*ε⁻¹ by field_simp] at hN
  have hu : 1 ≤ ε⁻¹ := (one_le_inv₀ he).mpr he1
  have hv := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) r)
  have h2 : m ≤ N := by exact_mod_cast (show (m:ℝ) ≤ N by linarith)
  change expectedResidualTrace (min n N) A ≤ _
  rw [show N = m+(N-m) by omega]
  refine after_start (M:=1) hA hr he (by unfold m; omega) (by norm_num; exact start_39 hA hr) ?_
  rw [Nat.cast_sub h2,F,F,log_one,one_div,one_div]
  have hl := log_le_sub_one_of_pos (inv_pos.mpr he)
  rw [log_inv] at hl
  have hj := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) r)
  linarith

theorem mean_1618 (hA : A.PosSemidef) :
    expectedResidualTrace (min n 1618) A ≤ (1+1/10)*tailEigenvalueSum A hA.1 100 := by
  refine le_trans (expectedResidualTrace_antitone hA ?_)
    (budget_39_two_stage (r:=100) (ε:=1/10) hA (by norm_num) (by norm_num))
  refine min_le_min le_rfl ?_
  have hk : ⌈((100:ℕ):ℝ)*(1/(1/10)-1+log (1/(1/10)))⌉₊ ≤ 1131 := by
    apply Nat.ceil_le.mpr
    norm_num
    linarith [log_ten_window.2]
  omega
theorem mean_473 (hA : A.PosSemidef) :
    expectedResidualTrace (min n 473) A ≤ (1+1/2)*tailEigenvalueSum A hA.1 72 := by
  refine le_trans (expectedResidualTrace_antitone hA ?_)
    (budget_39_two_stage (r:=72) (ε:=1/2) hA (by norm_num) (by norm_num))
  refine min_le_min le_rfl ?_
  have hk : ⌈((72:ℕ):ℝ)*(1/(1/2)-1+log (1/(1/2)))⌉₊ ≤ 122 := by
    apply Nat.ceil_le.mpr
    norm_num
    linarith [Real.log_two_lt_d9]
  omega
end
end RPC
