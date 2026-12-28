module
public import RPC.Hybrid
public import RPC.Run2114
public import RPC.Five
@[expose] public section
/-! The numerical window at rank 100 is a statement about the least
dimension-independent count, not the smallest count for an individual matrix. -/
namespace RPC
open Proof Matrix Real
open scoped ComplexOrder
noncomputable section

lemma log_ten_window : (2.30:ℝ) ≤ log 10 ∧ log 10 ≤ (2.31:ℝ) := by
  have h := Real.sum_range_sub_log_div_le (by norm_num : |(1:ℝ)/9| < 1) 2
  rw [show (10:ℝ)=2^3*((1+1/9)/(1-1/9)) by norm_num,
    log_mul (by norm_num) (by norm_num),log_pow]
  norm_num [Finset.sum_range_succ] at h ⊢
  obtain ⟨ha,hb⟩ := abs_le.mp h
  constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]

theorem mean_1659 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    expectedResidualTrace (min n 1659) A ≤ (1+1/10)*tailEigenvalueSum A hA.1 100 := by
  refine le_trans (expectedResidualTrace_antitone hA ?_)
    (five_two_stage (r:=100) (ε:=1/10) hA (by norm_num) (by norm_num))
  refine min_le_min le_rfl ?_
  have hk : ⌈((100:ℕ):ℝ)*(-18/25-F (1/10))⌉₊ ≤ 1159 := by
    apply Nat.ceil_le.mpr
    rw [F,one_div,log_inv]
    norm_num
    linarith [log_ten_window.2]
  omega

theorem window_100 :
    1066 ≤ leastCount 100 (1/10) (1/1000) ∧ leastCount 100 (1/10) (1/1000) ≤ 2114 := by
  let k := leastCount 100 (1/10) (1/1000)
  have hg : Guarantees 100 k (1/10) (1/1000) :=
    least_works (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl := necessary_joint (r:=99) (by norm_num) (by norm_num : (0:ℝ)<1/10)
    (by norm_num : (0:ℝ)<1/1000) (by norm_num) hg
  have hlog : (6.9:ℝ) ≤ -log (1/1000) := by
    rw [one_div,log_inv,neg_neg,show (1000:ℝ)=10^3 by norm_num,log_pow]
    norm_num
    linarith [log_ten_window.1]
  constructor
  · change 1066 ≤ k
    by_contra! hbad
    have hk : (k:ℝ) ≤ 1065 := by exact_mod_cast (show k ≤ 1065 by omega)
    have hk0 := necessary_rank (by norm_num) (by norm_num) (by norm_num) hg
    norm_num at hk0
    have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hb : (99:ℝ)/1065 ≤ 99/k := div_le_div_of_nonneg_left (by norm_num) hp hk
    have h := mul_le_mul hlog (add_le_add (le_refl (1:ℝ)) hb) (by norm_num) (by linarith)
    norm_num at hl
    linarith
  · apply Nat.sInf_le
    show Guarantees 100 2114 (1/10) (1/1000)
    intro n A hA _
    by_cases h : 2114 ≤ n
    · simpa [min_eq_right h] using run_2114 hA
    rw [failure_exhausted hA ((rank_le_width A).trans (by omega))
      (mul_nonneg (by norm_num) (tailEigenvalueSum_nonneg hA _))]
    norm_num

end
end RPC
