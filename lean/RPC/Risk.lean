module

public import RPC.Confidence

@[expose] public section

open Matrix Real Proof
open scoped ComplexOrder
namespace RPC
noncomputable section
variable {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {ε τ δ : ℝ}

/-- Iterate the same conditional estimate, with no restarts or random horizons. -/
lemma after_burn (hA : A.PosSemidef) (hr : 1 ≤ r) (hrk : r < A.rank)
    (he : 0 < ε) (he1 : ε ≤ 1) (k : ℕ) :
    expectation (Z r ε (tailEigenvalueSum A hA.1 r)) (2*r+k) A ≤
      exp (8*r - k*(ε/9)) := by
  let t := tailEigenvalueSum A hA.1 r
  have ht : 0 < t := tailEigenvalueSum_pos hA hrk
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
  induction k with
  | zero =>
    simp only [Nat.add_zero,Nat.cast_zero,zero_mul,sub_zero]
    refine le_trans ?_ (expectation_potential_le hA hr hrk)
    exact expectation_mono hA (fun X hX _ =>
      mul_le_of_le_one_right (potential_pos hX (by change 0 ≤ (r:ℝ)/t; positivity)).le
        (gate_bound hr' he ht)) _
  | succ k ih =>
    rw [← Nat.add_assoc, expectation_succ_eq]
    have hc : 0 ≤ 1-ε/9 := by linarith
    have hd : 1-ε/9 ≤ exp (-(ε/9)) := by linarith [add_one_le_exp (-(ε/9))]
    calc
      _ ≤ expectation (fun X => (1-ε/9)*Z r ε t X) (2*r+k) A :=
        expectation_mono hA (fun X hX hAX =>
          Z_step hX hr ht he he1 (tailEigenvalueSum_mono hA hX hAX r)) _
      _ ≤ (1-ε/9)*exp (8*r-k*(ε/9)) := by
        rw [expectation_scale _ _ _ hA]
        exact mul_le_mul_of_nonneg_left ih hc
      _ ≤ exp (-(ε/9))*exp (8*r-k*(ε/9)) := mul_le_mul_of_nonneg_right hd (exp_pos _).le
      _ = _ := by rw [← exp_add, Nat.cast_succ]; congr 1; ring

theorem exponential_tail (hA : A.PosSemidef) (hr : 1 ≤ r) (hrk : r < A.rank)
    (he : 0 < ε) (he1 : ε ≤ 1) (k : ℕ) :
    expectation (failure ε (tailEigenvalueSum A hA.1 r)) (2*r+k) A ≤
      exp (10*r - k*(ε/9)) := by
  let t := tailEigenvalueSum A hA.1 r
  have ht : 0 < t := tailEigenvalueSum_pos hA hrk
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
  calc
    _ ≤ expectation (fun X => exp (2*r) * Z r ε t X) (2*r+k) A := by
      refine expectation_mono hA (fun X hX _ => ?_) _
      change failure ε t X ≤ _
      rw [failure]
      split
      next h =>
        refine (gate_lower hr' he ht h).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
        exact le_mul_of_one_le_left (gate_nonneg ..) (one_le_potential hX (by positivity))
      exact mul_nonneg (exp_pos _).le (Z_nonneg hX ht)
    _ ≤ exp (2*r) * exp (8*r - k*(ε/9)) := by
      rw [expectation_scale _ _ _ hA]
      exact mul_le_mul_of_nonneg_left (after_burn hA hr hrk he he1 k) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

lemma failure_exhausted (hA : A.PosSemidef) {m : ℕ} (hk : A.rank ≤ m)
    (h : 0 ≤ (1+ε)*τ) : expectation (failure ε τ) m A = 0 := by
  have hz : failure ε τ (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    simp [failure, not_lt.mpr h]
  induction m generalizing A with
  | zero =>
    rw [eq_zero_of_rank_eq_zero (Nat.le_zero.mp hk), expectation.eq_1]
    exact hz
  | succ m ih =>
    rw [expectation.eq_2]
    split
    · exact hz
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : A j j = 0
    · simp [hj]
    have := rank_pivotStep_lt hA.1 hj
    rw [ih (pivotStep_posSemidef hA j) (by omega),mul_zero]

/-- A sufficient count for every dimension, including a zero tail. -/
theorem single_run (hA : A.PosSemidef) (hr : 1 ≤ r) (he : 0 < ε) (he1 : ε ≤ 1)
    (hd : 0 < δ) :
    expectation (failure ε (tailEigenvalueSum A hA.1 r))
      (min n (2*r+⌈9*(10*(r:ℝ)-log δ)/ε⌉₊)) A ≤ δ := by
  let k := ⌈9*(10*(r:ℝ)-log δ)/ε⌉₊
  have hn := Matrix.rank_le_width A
  have h0 : 0 ≤ (1+ε)*tailEigenvalueSum A hA.1 r :=
    mul_nonneg (by positivity) (tailEigenvalueSum_nonneg hA r)
  by_cases hx : A.rank ≤ min n (2*r+k)
  · rw [failure_exhausted hA hx h0]
    exact hd.le
  have hsmall : 2*r+k ≤ n := by omega
  have hrk : r < A.rank := by omega
  rw [min_eq_right hsmall]
  refine (exponential_tail hA hr hrk he he1 k).trans ?_
  rw [← Real.le_log_iff_exp_le hd]
  have hk : 9*(10*(r:ℝ)-log δ)/ε ≤ k := Nat.le_ceil _
  rw [div_le_iff₀ he] at hk
  linarith

end
end RPC
