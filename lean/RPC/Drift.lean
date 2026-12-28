module
public import Proof.TailBound
@[expose] public section
/-! Deterministic clock for the expected excess and applications to the original adaptive rule.
    The tangent part of mean_step follows Esa's proof in Proof/TailBound.lean (Apache 2.0). -/
open Matrix Real Proof
open scoped ComplexOrder
namespace RPC
noncomputable section

def F (x : ℝ) := log x - 1/x

lemma F_loss {x y : ℝ} (hy : 0 < y) (h : y ≤ x) :
    (x-y)*(1+x)/x^2 ≤ F x - F y := by
  have hx := hy.trans_le h
  have hlog := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at hlog
  have h1 : (x-y)/x ≤ log x - log y := by
    rw [sub_div, div_self hx.ne']
    linarith
  have h2 : (x-y)/x^2 ≤ 1/y - 1/x := by
    field_simp
    nlinarith [sq_nonneg (x-y)]
  unfold F
  rw [show (x-y)*(1+x)/x^2 = (x-y)/x + (x-y)/x^2 by field_simp; ring]
  linarith

lemma F_strict {x y : ℝ} (hy : 0 < y) (h : y < x) : F y < F x := by
  have hx := hy.trans h
  have hq := F_loss hy h.le
  have hpos := sub_pos.mpr h
  have : 0 < (x-y)*(1+x)/x^2 := by positivity
  linarith

variable {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {ε : ℝ}

lemma mean_step (hA : A.PosSemidef) (hr : 1 ≤ r) (hrank : r < A.rank)
    (m : ℕ) (hm : tailEigenvalueSum A hA.1 r < expectedResidualTrace m A) :
    expectedResidualTrace (m+1) A ≤ expectedResidualTrace m A -
      (expectedResidualTrace m A-tailEigenvalueSum A hA.1 r)^2/(r*expectedResidualTrace m A) := by
  let τ := tailEigenvalueSum A hA.1 r
  let x := expectedResidualTrace m A
  have ht : 0 < τ := tailEigenvalueSum_pos hA hrank
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
  let b : ℝ := 1 - (1 - τ ^ 2 / x ^ 2) / r
  let a : ℝ := x - (x - τ) ^ 2 / (r * x) - b * x
  have h1 : expectedResidualTrace (m+1) A =
      expectation (fun R => expectedResidualTrace 1 R) m A := by
    rw [expectedResidualTrace_eq_expectation, expectation_succ_eq]
    congr 1
    funext R
    exact (expectedResidualTrace_eq_expectation 1 R).symm
  have h2 : expectation (fun R => expectedResidualTrace 1 R) m A ≤
      expectation (fun R => a + b * (trace R).re) m A := by
    refine expectation_mono hA (fun R hR hAR => ?_) _
    refine (expectedResidualTrace_one_le hA hR hAR hr).trans ?_
    refine (drift_tangent ht hm hr0).trans_eq ?_
    change x - (x-τ)^2/(r*x) + b * ((trace R).re-x) = a + b * (trace R).re
    unfold a
    ring
  rw [expectation_affine_trace a b m A hA] at h2
  rw [h1]
  refine h2.trans_eq ?_
  change a + b*x = x-(x-τ)^2/(r*x)
  unfold a
  ring

lemma clock {τ d : ℝ} (ht : 0 < τ) (hd : 0 < d) (e : ℕ → ℝ)
    (hstep : ∀ j, τ < e j → e (j+1) ≤ e j - (e j-τ)^2/(d*e j))
    (ha : ∀ j, e (j+1) ≤ e j) (k : ℕ) (h : τ < e k) :
    (k:ℝ)/d ≤ F ((e 0-τ)/τ) - F ((e k-τ)/τ) := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hj := h.trans_le (ha j)
    have h0 : 0 < e j := ht.trans hj
    have hj' : 0 < e j-τ := sub_pos.mpr hj
    have h1 := F_loss (div_pos (sub_pos.mpr h) ht)
      (div_le_div_of_nonneg_right (sub_le_sub (ha j) (le_refl τ)) ht.le)
    have h2 : 1/d ≤ ((e j-τ)/τ-(e (j+1)-τ)/τ) * (1+(e j-τ)/τ) / ((e j-τ)/τ)^2 := by
      have hs := hstep j hj
      have h3 : (e j-τ)^2 ≤ (e j-e (j+1))*(d*e j) :=
        (div_le_iff₀ (by positivity)).mp (by linarith)
      field_simp
      nlinarith only [h3]
    rw [Nat.cast_succ, add_div]
    linarith [ih hj, h2.trans h1]

theorem after_start (hA : A.PosSemidef) (hr : 1 ≤ r) (he : 0 < ε) {m k : ℕ} {M : ℝ}
    (hm : r ≤ m)
    (hw : expectedResidualTrace m A ≤ (1+M)*tailEigenvalueSum A hA.1 r)
    (hk : (r:ℝ)*(F M-F ε) ≤ k) :
    expectedResidualTrace (min n (m+k)) A ≤ (1+ε)*tailEigenvalueSum A hA.1 r := by
  have ht0 := tailEigenvalueSum_nonneg hA r
  by_cases hx : A.rank ≤ min n (m+k)
  · rw [expectedResidualTrace_eq_zero_of_rank_le hA hx]
    exact mul_nonneg (by positivity) ht0
  have hn := Matrix.rank_le_width A
  have hrk : r < A.rank := by omega
  rw [min_eq_right (show m+k ≤ n by omega)]
  let τ := tailEigenvalueSum A hA.1 r
  let e := fun j => expectedResidualTrace (m+j) A
  have ht : 0 < τ := tailEigenvalueSum_pos hA hrk
  have hd : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  have ha : Antitone e := fun _ _ h => expectedResidualTrace_antitone hA (Nat.add_le_add_left h _)
  change e k ≤ (1+ε)*τ
  by_contra! hf
  have h : ε < (e k-τ)/τ := (lt_div_iff₀ ht).mpr (by linarith)
  have h0 : 0 < (e 0-τ)/τ := (he.trans h).trans_le
    (div_le_div_of_nonneg_right (sub_le_sub (ha (Nat.zero_le k)) (le_refl τ)) ht.le)
  have hM : (e 0-τ)/τ ≤ M := by
    rw [div_le_iff₀ ht]
    change expectedResidualTrace m A - τ ≤ _
    change expectedResidualTrace m A ≤ (1+M)*τ at hw
    linarith
  have hF : F ((e 0-τ)/τ) ≤ F M := by
    rcases hM.eq_or_lt with h'|h'
    · exact (congrArg F h').le
    exact (F_strict h0 h').le
  have hclock := clock ht hd e (fun j => mean_step hA hr hrk (m+j))
    (fun j => ha (Nat.le_succ j)) k (by nlinarith)
  have hk' : F M-F ε ≤ k/(r:ℝ) := (le_div_iff₀ hd).mpr (by linarith)
  linarith [F_strict he h]

/-- This instance is unconditional. It uses Esa's factor-nine initial estimate. -/
theorem unconditional (hA : A.PosSemidef) (hr : 1 ≤ r) (he : 0 < ε) :
    expectedResidualTrace (min n (10*r+⌈(r:ℝ)*(1/ε-1/8+log (8/ε))⌉₊)) A ≤
      (1+ε) * tailEigenvalueSum A hA.1 r := by
  refine after_start (M:=8) hA hr he (by omega) ?_ ?_
  · by_cases hx : A.rank ≤ r
    · rw [expectedResidualTrace_eq_zero_of_rank_le hA (by omega)]
      exact mul_nonneg (by norm_num) (tailEigenvalueSum_nonneg hA r)
    norm_num
    exact expectedResidualTrace_ten_mul_le hA hr (by omega)
  refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
  rw [log_div (by norm_num) he.ne']
  unfold F
  ring

theorem two_stage (hA : A.PosSemidef) (hr : 1 ≤ r) (he : 0 < ε)
    (start : expectedResidualTrace ⌈223*(r:ℝ)/50⌉₊ A ≤ 2*tailEigenvalueSum A hA.1 r) :
    expectedResidualTrace (min n (⌈223*(r:ℝ)/50⌉₊+⌈(r:ℝ)*(1/ε-1+log (1/ε))⌉₊)) A ≤
      (1+ε)*tailEigenvalueSum A hA.1 r := by
  refine after_start (M:=1) hA hr he ?_ (by norm_num; exact start) ?_
  · have h : (r:ℝ) ≤ 223*(r:ℝ)/50 := by linarith [Nat.cast_nonneg (α:=ℝ) r]
    exact_mod_cast h.trans (Nat.le_ceil _)
  refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
  rw [log_div (by norm_num) he.ne']
  unfold F
  rw [log_one]
  ring

theorem revised_two_stage (hA : A.PosSemidef) (hr : 1 ≤ r) (he : 0 < ε)
    (start : expectedResidualTrace ⌈1111*(r:ℝ)/250⌉₊ A ≤ 2*tailEigenvalueSum A hA.1 r) :
    expectedResidualTrace (min n (⌈1111*(r:ℝ)/250⌉₊+⌈(r:ℝ)*(1/ε-1+log (1/ε))⌉₊)) A ≤
      (1+ε)*tailEigenvalueSum A hA.1 r := by
  refine after_start (M:=1) hA hr he ?_ (by norm_num; exact start) ?_
  · have h : (r:ℝ) ≤ 1111*(r:ℝ)/250 := by linarith [Nat.cast_nonneg (α:=ℝ) r]
    exact_mod_cast h.trans (Nat.le_ceil _)
  refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
  rw [log_div (by norm_num) he.ne']
  unfold F
  rw [log_one]
  ring

theorem factor_two_reduction (hA : A.PosSemidef) (hr : 1 ≤ r) (he : 0 < ε) (he1 : ε ≤ 1)
    (start : expectedResidualTrace (2*r) A ≤ 2*tailEigenvalueSum A hA.1 r) :
    expectedResidualTrace (min n ⌈2*(r:ℝ)/ε⌉₊) A ≤ (1+ε)*tailEigenvalueSum A hA.1 r := by
  let N := ⌈2*(r:ℝ)/ε⌉₊
  have hN : 2*(r:ℝ)/ε ≤ N := Nat.le_ceil _
  have h2 : 2*r ≤ N := by
    have h : 2*(r:ℝ) ≤ 2*r/ε := (le_div_iff₀ he).mpr
      (mul_le_of_le_one_right (by positivity) he1)
    exact_mod_cast h.trans hN
  change expectedResidualTrace (min n N) A ≤ _
  have hx : N = 2*r+(N-2*r) := by omega
  rw [hx]
  refine after_start (M:=1) hA hr he (by omega) (by norm_num; exact start) ?_
  rw [Nat.cast_sub h2, F, F, log_one, one_div, one_div]
  push_cast
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr he)
  rw [log_inv] at hlog
  have hu := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) r)
  rw [div_eq_mul_inv] at hN
  linarith

end
end RPC
