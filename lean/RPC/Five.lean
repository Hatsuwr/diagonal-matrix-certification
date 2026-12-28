module
public import RPC.BackMean
public import RPC.Six
@[expose] public section
namespace RPC
open Proof Matrix Real Finset
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {ε : ℝ}

/-- Take the r-th term of (1+4)^(5r). -/
lemma binomial_five (r : ℕ) : ((r+4*r).choose r:ℝ) ≤ ((3125:ℝ)/256)^r := by
  have h := Finset.single_le_sum (f:=fun i => (1:ℝ)^i * 4^(r+4*r-i) * (↑((r+4*r).choose i):ℝ))
    (fun i (_ : i ∈ range (r+4*r+1)) => by positivity)
    (mem_range.mpr (by omega : r < r+4*r+1))
  rw [← add_pow,Nat.add_sub_cancel_left,one_pow,one_mul,show r+4*r=5*r by omega,pow_mul,pow_mul] at h
  rw [show r+4*r=5*r by omega,div_pow,le_div_iff₀ (by positivity),mul_comm]
  norm_num at h ⊢
  exact h

lemma five_ok (r : ℕ) : costOK r (4*r) (109/25) 1 := by
  unfold costOK
  refine (mul_le_mul (cap_four r) (pow_le_pow_left₀ (by positivity) (binomial_five r) 3)
    (by positivity) (by positivity)).trans ?_
  rw [one_pow,one_mul,← mul_pow,← mul_pow,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by norm_num) r) 3


lemma exp_back : (591:ℝ)/100 ≤ exp (16/9) := by
  have h := pow_le_pow_left₀ (by norm_num) (Real.quadratic_le_exp_of_nonneg
    (x:=1/18) (by norm_num)) 32
  rw [← exp_natCast_mul,show (↑(32:ℕ):ℝ)*(1/18)=16/9 by norm_num] at h
  exact le_trans (by norm_num) h

lemma five_mean (hA : A.PosSemidef) (hr : 1 ≤ r) :
    expectedResidualTrace (5*r) A ≤ (1+577/500)*tailEigenvalueSum A hA.1 r := by
  by_cases hx : A.rank ≤ 5*r
  · rw [expectedResidualTrace_eq_zero_of_rank_le hA hx]
    exact mul_nonneg (by norm_num) (tailEigenvalueSum_nonneg hA r)
  have hn := Matrix.rank_le_width A
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  have ht := tailEigenvalueSum_pos hA (by omega : r < A.rank)
  have h := back_budget hA hr (by omega : 2 ≤ 4*r) (by omega) (by omega) (by norm_num) (five_ok r)
  rw [back,← exp_natCast_mul,Nat.cast_mul,Nat.cast_ofNat,show 4*(r:ℝ)*(4/(9*r))=16/9 by field_simp; norm_num,
    show r+4*r=5*r by omega] at h
  by_contra! hh
  have hu := mul_le_mul_of_nonneg_right exp_back
    (show 0 ≤ expectedResidualTrace (5*r) A-3*tailEigenvalueSum A hA.1 r/2 by linarith)
  linarith

lemma f_five : F (577/500) ≤ -18/25 := by
  have h : log (577/500) ≤ 0.145 := by
    rw [log_le_iff_le_exp (by norm_num)]
    exact le_trans (by norm_num) (Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.145))
  unfold F
  linarith

/-- Fully unconditional 5.28 and the leading-one two-stage version. -/
theorem five_two_stage (hA : A.PosSemidef) (hr : 1 ≤ r) (he : 0 < ε) :
    expectedResidualTrace (min n (5*r+⌈(r:ℝ)*(-18/25-F ε)⌉₊)) A ≤
      (1+ε)*tailEigenvalueSum A hA.1 r :=
  after_start hA hr he (by omega) (five_mean hA hr)
    ((mul_le_mul_of_nonneg_left (sub_le_sub f_five le_rfl) (Nat.cast_nonneg _)).trans
      (Nat.le_ceil _))

theorem five_twenty_eight (hA : A.PosSemidef) (hr : 1 ≤ r) (he : 0 < ε) (he1 : ε ≤ 1) :
    expectedResidualTrace (min n ⌈132*(r:ℝ)/(25*ε)⌉₊) A ≤
      (1+ε)*tailEigenvalueSum A hA.1 r := by
  let N := ⌈132*(r:ℝ)/(25*ε)⌉₊
  have hN : 132*(r:ℝ)/(25*ε) ≤ N := Nat.le_ceil _
  have h5 : 5*r ≤ N := by
    have h : 5*(r:ℝ) ≤ 132*r/(25*ε) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) r]
    exact_mod_cast h.trans hN
  change expectedResidualTrace (min n N) A ≤ _
  have hx : N = 5*r+(N-5*r) := by omega
  rw [hx]
  refine after_start hA hr he (by omega) (five_mean hA hr) ?_
  rw [Nat.cast_sub h5]
  push_cast
  have hl := log_le_sub_one_of_pos (inv_pos.mpr he)
  rw [log_inv] at hl
  have hu : 1 ≤ ε⁻¹ := (one_le_inv₀ he).mpr he1
  have hi : F (577/500) - F ε ≤ 132/25*ε⁻¹-5 := by
    rw [show F ε = log ε - ε⁻¹ by rw [F,one_div]]
    linarith [f_five]
  have hj := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) r)
  rw [show 132*(r:ℝ)/(25*ε) = 132/25*r*ε⁻¹ by field_simp] at hN
  linarith

end
end RPC
