module
public import RPC.Close
public import RPC.Start39
public import RPC.Converse
@[expose] public section
/-! Explicit budgets for the exact sequential pivot law. -/
namespace RPC
open Proof Matrix Real
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {ε : ℝ}

theorem start_111 (hA : A.PosSemidef) (hr : 1 ≤ r) :
    expectedResidualTrace (111*r/25) A ≤ 2*tailEigenvalueSum A hA.1 r := by
  by_cases h1 : r = 1
  · subst r
    exact start_39 hA (by decide : 1 ≤ 1)
  by_cases hx : A.rank ≤ 111*r/25
  · rw [expectedResidualTrace_eq_zero_of_rank_le hA hx]
    exact mul_nonneg (by norm_num) (tailEigenvalueSum_nonneg hA r)
  rw [show 111*r/25 = r+86*r/25 by omega]
  exact Schedule.close hA (by omega) (by omega) (by omega) (by omega) (by omega)

theorem budget_111_two_stage (hA : A.PosSemidef) (hr : 1 ≤ r) (he : 0 < ε) :
    expectedResidualTrace (min n (111*r/25+⌈(r:ℝ)*(1/ε-1+log (1/ε))⌉₊)) A ≤
      (1+ε)*tailEigenvalueSum A hA.1 r := by
  refine after_start (M:=1) hA hr he (by omega) (by norm_num; exact start_111 hA hr) ?_
  refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
  rw [log_div (by norm_num) he.ne']
  unfold F
  rw [log_one]
  ring

theorem budget_111 (hA : A.PosSemidef) (hr : 1 ≤ r) (he : 0 < ε) (he1 : ε ≤ 1) :
    expectedResidualTrace (min n ⌈111*(r:ℝ)/(25*ε)⌉₊) A ≤ (1+ε)*tailEigenvalueSum A hA.1 r := by
  let N := ⌈111*(r:ℝ)/(25*ε)⌉₊
  let m := 111*r/25
  have hm : (m:ℝ) ≤ 111*r/25 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show m*25 ≤ 111*r by unfold m; omega)
  have hN : 111*(r:ℝ)/(25*ε) ≤ N := Nat.le_ceil _
  rw [show 111*(r:ℝ)/(25*ε) = 111/25*r*ε⁻¹ by field_simp] at hN
  have hu : 1 ≤ ε⁻¹ := (one_le_inv₀ he).mpr he1
  have hv := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) r)
  have h2 : m ≤ N := by exact_mod_cast (show (m:ℝ) ≤ N by linarith)
  change expectedResidualTrace (min n N) A ≤ _
  rw [show N = m+(N-m) by omega]
  refine after_start (M:=1) hA hr he (by unfold m; omega) (by norm_num; exact start_111 hA hr) ?_
  rw [Nat.cast_sub h2,F,F,log_one,one_div,one_div]
  have hl := log_le_sub_one_of_pos (inv_pos.mpr he)
  rw [log_inv] at hl
  have hj := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) r)
  linarith

theorem mean_1575 (hA : A.PosSemidef) :
    expectedResidualTrace (min n 1575) A ≤ (1+1/10)*tailEigenvalueSum A hA.1 100 := by
  refine le_trans (expectedResidualTrace_antitone hA ?_)
    (budget_111_two_stage (r:=100) (ε:=1/10) hA (by norm_num) (by norm_num))
  refine min_le_min le_rfl ?_
  have hk : ⌈((100:ℕ):ℝ)*(1/(1/10)-1+log (1/(1/10)))⌉₊ ≤ 1131 := by
    apply Nat.ceil_le.mpr
    norm_num
    linarith [log_ten_window.2]
  omega
theorem mean_441 (hA : A.PosSemidef) :
    expectedResidualTrace (min n 441) A ≤ (1+1/2)*tailEigenvalueSum A hA.1 72 := by
  refine le_trans (expectedResidualTrace_antitone hA ?_)
    (budget_111_two_stage (r:=72) (ε:=1/2) hA (by norm_num) (by norm_num))
  refine min_le_min le_rfl ?_
  have hk : ⌈((72:ℕ):ℝ)*(1/(1/2)-1+log (1/(1/2)))⌉₊ ≤ 122 := by
    apply Nat.ceil_le.mpr
    norm_num
    linarith [Real.log_two_lt_d9]
  omega

theorem Selection.works_111 : Selection.Works (111/25) := by
  intro n r A hA hr _
  have h := budget_111 hA hr (by norm_num : (0:ℝ) < 1) le_rfl
  rw [show 111*(r:ℝ)/(25*1) = 111/25*r by ring,show (1:ℝ)+1=2 by norm_num] at h
  exact h
end
end RPC
