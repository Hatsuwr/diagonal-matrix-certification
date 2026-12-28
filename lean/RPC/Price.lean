module
public import RPC.ChargeLaw
@[expose] public section
/-! Three adjacent terms in a binomial expansion pay for rounding the
final interval down. This includes r = 1 and a zero length final interval. -/
namespace RPC.Block
open Finset Real
noncomputable section
variable {m r j : ℕ}

lemma adjacent (hr : 1 ≤ r) (hm : 3*r ≤ m) (hm' : m < 4*r) :
    (9/4:ℝ)*((r+m).choose r:ℝ)*4^m ≤ 5^(r+m) := by
  let N := r+m
  let f := fun i => (1:ℝ)^i * 4^(N-i)*(N.choose i:ℝ)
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
  rw [hsum,← add_pow,show (1:ℝ)+4=5 by norm_num] at h
  have he : f r = 4^m*(N.choose r:ℝ) := by simp [f,N]
  have hl : f r ≤ f (r-1) := by
    have hstep := Nat.choose_succ_right_eq N (r-1)
    rw [Nat.sub_add_cancel hr,show N-(r-1)=m+1 by unfold N; omega] at hstep
    have hl : N.choose r ≤ 4 * N.choose (r-1) := by
      apply Nat.le_of_mul_le_mul_right _ hr
      rw [hstep,mul_comm 4,mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    have hl' : (N.choose r:ℝ) ≤ 4 * N.choose (r-1) := by exact_mod_cast hl
    rw [he,show f (r-1) = 4^(m+1)*(N.choose (r-1):ℝ) by
      simp only [f,one_pow,one_mul,show N-(r-1)=m+1 by unfold N; omega],
      pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left hl' (by positivity)
  have hu : f r / 4 ≤ f (r+1) := by
    have hstep := Nat.choose_succ_right_eq N r
    rw [show N-r=m by unfold N; omega] at hstep
    have hgt : N.choose r ≤ N.choose (r+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
      rw [hstep]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [he,div_le_iff₀ (by positivity)]
    simp only [f,one_pow,one_mul,show N-(r+1)=m-1 by unfold N; omega]
    rw [mul_right_comm _ _ (4:ℝ),← pow_succ,Nat.sub_add_cancel (show 1 ≤ m by omega)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hgt) (by positivity)
  change 9/4*(N.choose r:ℝ)*4^m ≤ 5^N
  linarith only [h,hl,hu,he]

lemma price {P q : ℝ} (hr : 1 ≤ r) (hm : j < r) (hfit : 7*r ≤ 8*j+7)
    (hp : 0 < P) (hq : 1 ≤ q*(4/5)) (hround : (q*(4/5))^7 ≤ (81/10:ℝ)^8)
    (hen : (409/10*(625/64):ℝ)^8 ≤ P^8*(q*(4/5))^7) :
    (409/10:ℝ)^r/(18/5)*((r+(3*r+j)).choose r:ℝ) ≤ P^r*q^j := by
  let m := 3*r+j
  let v := q*(4/5)
  have hv : 1 ≤ v := hq
  have hv' : 0 < v := by linarith
  have hh : (409/10*(625/64):ℝ)^r ≤ (81/10)*P^r*v^j := by
    apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
    rw [← pow_mul,mul_comm r 8,pow_mul]
    refine (pow_le_pow_left₀ (by positivity) hen r).trans ?_
    change (P^8 * v^7)^r ≤ _
    rw [mul_pow,← pow_mul,← pow_mul, mul_comm 7 r]
    have hvv : v^(r*7) ≤ v^(8*j)*((81/10:ℝ)^8) := by
      refine (pow_le_pow_right₀ hv (show r*7 ≤ 8*j+7 by omega)).trans ?_
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left hround (by positivity)
    refine (mul_le_mul_of_nonneg_left hvv (pow_nonneg hp.le _)).trans_eq ?_
    rw [mul_pow (_ * P^r),mul_pow (_ : ℝ) (P^r),← pow_mul P,← pow_mul v,mul_comm r 8,mul_comm j 8]
    ring
  have hc : (9/4:ℝ)*((r+m).choose r:ℝ) ≤ (625/64:ℝ)^r * (5/4)^j := by
    apply le_of_mul_le_mul_right _ (show 0 < (4:ℝ)^m by positivity)
    refine (adjacent hr (by unfold m; omega) (by unfold m; omega)).trans_eq ?_
    rw [show r+m=4*r+j by unfold m; omega,show m=3*r+j from rfl,pow_add,pow_add 4,
      pow_mul,pow_mul]
    rw [show (625/64:ℝ)=5^4/4^3 by norm_num,div_pow,div_pow]
    field_simp
  have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ (409/10:ℝ)^r by positivity)
  rw [← mul_assoc,← mul_assoc,← mul_pow] at h
  have hb := h.trans (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [mul_assoc _ (v^j),← mul_pow,show v*(5/4)=q by unfold v; ring] at hb
  change (409/10:ℝ)^r / (18/5) * ((r+m).choose r:ℝ) ≤ _
  linarith only [hb]
end
end RPC.Block
