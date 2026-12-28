module
public import RPC.Budgets
@[expose] public section
namespace RPC
open Proof Matrix Real Finset
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {ε : ℝ}

/-- Take the r-th term of (1+3)^(4r). -/
lemma binomial_four (r : ℕ) : ((r+3*r).choose r:ℝ) ≤ ((256:ℝ)/27)^r := by
  have h := Finset.single_le_sum (f:=fun i => (1:ℝ)^i * 3^(r+3*r-i) * (↑((r+3*r).choose i):ℝ))
    (fun i (_ : i ∈ range (r+3*r+1)) => by positivity)
    (mem_range.mpr (by omega : r < r+3*r+1))
  rw [← add_pow,Nat.add_sub_cancel_left,one_pow,one_mul,show r+3*r=4*r by omega,pow_mul,pow_mul] at h
  rw [show r+3*r=4*r by omega,div_pow,le_div_iff₀ (by positivity),mul_comm]
  norm_num at h ⊢
  exact h

lemma cap_four (r : ℕ) : lawCap r ≤ (((135:ℝ)/2)^r)^3 := by
  have h : exp 1 ≤ (2.72:ℝ) := by linarith [exp_one_lt_d9]
  have h1 : (4:ℝ)^4*(2.72)^3*(8*2.72^2) ≤ (135/2)^3 := by norm_num
  have h2 : exp r = exp 1 ^ r := by rw [← exp_natCast_mul,mul_one]
  have h3 : exp 2 = exp 1 ^ 2 := by rw [sq,← exp_add]; norm_num
  unfold lawCap
  rw [h2,h3]
  calc
    _ ≤ (4^4 : ℝ)^r * ((2.72:ℝ)^r)^3 * (8*2.72^2)^r := by
      gcongr
      · norm_num
      · omega
    _ = ((4:ℝ)^4*2.72^3*(8*2.72^2))^r := by
      rw [← pow_mul (2.72:ℝ), Nat.mul_comm r 3, pow_mul, ← mul_pow, ← mul_pow]
    _ ≤ _ := by
      rw [← pow_mul,Nat.mul_comm r 3,pow_mul]
      exact pow_le_pow_left₀ (by positivity) h1 r

lemma four_ok (r : ℕ) : costOK r (3*r) (381/50) 1 := by
  unfold costOK
  refine (mul_le_mul (cap_four r) (pow_le_pow_left₀ (by positivity) (binomial_four r) 3)
    (by positivity) (by positivity)).trans ?_
  rw [one_pow,one_mul,← mul_pow,← mul_pow,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by norm_num) r) 3

lemma four_mean (hA : A.PosSemidef) (hr : 1 ≤ r) :
    expectedResidualTrace (4*r) A ≤ (1+381/50)*tailEigenvalueSum A hA.1 r := by
  rw [show 4*r = r+3*r by omega]
  exact mean_budget hA hr (by omega) (by norm_num) (four_ok r)

lemma f_bound : F (381/50) ≤ 19/10 := by
  have h : log (381/50) ≤ 2.0312 := by
    rw [log_le_iff_le_exp (by norm_num),show (2.0312:ℝ) = (1+1)+(0.0156+0.0156) by norm_num,
      exp_add,exp_add,exp_add]
    have h1 : (2.71828:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    refine le_trans ?_ (mul_le_mul (mul_self_le_mul_self (by norm_num) h1)
      (mul_self_le_mul_self (by norm_num) (add_one_le_exp 0.0156)) (by norm_num) (by positivity))
    norm_num
  unfold F
  linarith

/-- Fully unconditional 6.9 and the leading-one two-stage version. -/
theorem six_two_stage (hA : A.PosSemidef) (hr : 1 ≤ r) (he : 0 < ε) :
    expectedResidualTrace (min n (4*r+⌈(r:ℝ)*(19/10-F ε)⌉₊)) A ≤
      (1+ε)*tailEigenvalueSum A hA.1 r :=
  after_start hA hr he (by omega) (four_mean hA hr)
    ((mul_le_mul_of_nonneg_left (sub_le_sub f_bound le_rfl) (Nat.cast_nonneg _)).trans
      (Nat.le_ceil _))

theorem six_nine (hA : A.PosSemidef) (hr : 1 ≤ r) (he : 0 < ε) (he1 : ε ≤ 1) :
    expectedResidualTrace (min n ⌈69*(r:ℝ)/(10*ε)⌉₊) A ≤
      (1+ε)*tailEigenvalueSum A hA.1 r := by
  let N := ⌈69*(r:ℝ)/(10*ε)⌉₊
  have hN : 69*(r:ℝ)/(10*ε) ≤ N := Nat.le_ceil _
  have h4 : 4*r ≤ N := by
    have h : 4*(r:ℝ) ≤ 69*r/(10*ε) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) r]
    exact_mod_cast h.trans hN
  change expectedResidualTrace (min n N) A ≤ _
  have hx : N = 4*r+(N-4*r) := by omega
  rw [hx]
  refine after_start hA hr he (by omega) (four_mean hA hr) ?_
  rw [Nat.cast_sub h4]
  push_cast
  have hl := log_le_sub_one_of_pos (inv_pos.mpr he)
  rw [log_inv] at hl
  have hu : 1 ≤ ε⁻¹ := (one_le_inv₀ he).mpr he1
  have hi : F (381/50) - F ε ≤ 69/10*ε⁻¹-4 := by
    rw [show F ε = log ε - ε⁻¹ by rw [F,one_div]]
    linarith [f_bound]
  have hj := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) r)
  rw [show 69*(r:ℝ)/(10*ε) = 69/10*r*ε⁻¹ by field_simp] at hN
  linarith

end
end RPC
