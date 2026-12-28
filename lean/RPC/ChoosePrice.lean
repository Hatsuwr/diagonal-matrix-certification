module
public import RPC.ChargeLaw
@[expose] public section
/-! Three adjacent terms in a binomial expansion pay for rounding the
final interval down. This includes r = 1 and a zero length final interval. -/
namespace RPC.Schedule
open Finset Real
noncomputable section
variable {m r j : ℕ}

lemma adjacent (hr : 1 ≤ r) (hm : 3*r ≤ m) (hm' : m < 4*r) :
    (107/50:ℝ)*((r+m).choose r:ℝ)*(17/5)^m ≤ (22/5)^(r+m) := by
  let N := r+m
  let f := fun i => (1:ℝ)^i * (17/5)^(N-i)*(N.choose i:ℝ)
  let S : Finset ℕ := {r-1,r,r+1}
  have sub : S ⊆ range (N+1) := by
    intro i hi
    simp [S] at hi
    rw [mem_range]
    unfold N
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => by unfold f; positivity)
  have hsum : (∑ i ∈ S, f i) = f (r-1) + (f r + f (r+1)) := by
    unfold S
    rw [sum_insert (by simp; omega),sum_insert (by simp),sum_singleton]
  rw [hsum,← add_pow,show (1:ℝ)+17/5=22/5 by norm_num] at h
  have he : f r = (17/5)^m*(N.choose r:ℝ) := by simp [f,N]
  have hl : 17/20*f r ≤ f (r-1) := by
    have hstep := Nat.choose_succ_right_eq N (r-1)
    rw [Nat.sub_add_cancel hr,show N-(r-1)=m+1 by unfold N; omega] at hstep
    have hl : N.choose r ≤ 4 * N.choose (r-1) := by
      apply Nat.le_of_mul_le_mul_right _ hr
      rw [hstep,mul_comm 4,mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    have hl' : (N.choose r:ℝ) ≤ 4 * N.choose (r-1) := by exact_mod_cast hl
    rw [he,show f (r-1) = (17/5)^(m+1)*(N.choose (r-1):ℝ) by
      simp only [f,one_pow,one_mul,show N-(r-1)=m+1 by unfold N; omega],
      pow_succ,mul_assoc]
    linarith only [mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ (17/5:ℝ)^m)]
  have hu : f r / (17/5) ≤ f (r+1) := by
    have hstep := Nat.choose_succ_right_eq N r
    rw [show N-r=m by unfold N; omega] at hstep
    have hgt : N.choose r ≤ N.choose (r+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
      rw [hstep]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [he,div_le_iff₀ (by positivity)]
    simp only [f,one_pow,one_mul,show N-(r+1)=m-1 by unfold N; omega]
    rw [mul_right_comm _ _ (17/5:ℝ),← pow_succ,Nat.sub_add_cancel (show 1 ≤ m by omega)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hgt) (by positivity)
  change 107/50*(N.choose r:ℝ)*(17/5)^m ≤ (22/5)^N
  linarith only [h,hl,hu,he,show 0 ≤ f r by unfold f;positivity]


theorem entropy (hr : 1 ≤ r) (hm : 3*r ≤ m) (hm' : m < 4*r) :
    ((r+m).choose r:ℝ) ≤ exp (1.482*r+0.258*m-0.75) := by
  have h1 : (22/5:ℝ) ≤ exp 1.482 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [sum_range_succ,Nat.factorial]
  have h2 : (22/17:ℝ) ≤ exp 0.258 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [sum_range_succ,Nat.factorial]
  have h3 : exp 0.75 ≤ (107/50:ℝ) := by
    rw [← le_log_iff_exp_le (by norm_num),show (107/50:ℝ)=2*(1+7/100) by norm_num,
      log_mul (by norm_num) (by norm_num)]
    linarith [le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 7/100),log_two_gt_d9]
  rw [exp_sub,le_div_iff₀ (exp_pos _),exp_add,mul_comm (1.482:ℝ),mul_comm (0.258:ℝ),
    exp_natCast_mul,exp_natCast_mul]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ((r+m).choose r:ℝ))).trans
    (le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 r)
      (pow_le_pow_left₀ (by norm_num) h2 m) (by positivity) (by positivity)))
  apply le_of_mul_le_mul_right _ (show 0 < (17/5:ℝ)^m by positivity)
  rw [mul_assoc _ ((22/17:ℝ)^m),← mul_pow,show 22/17*(17/5:ℝ)=22/5 by norm_num,← pow_add,
    mul_comm _ (107/50:ℝ)]
  exact adjacent hr hm hm'
end
end RPC.Schedule
