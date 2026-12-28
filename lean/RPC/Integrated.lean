module
public import RPC.HeatScore
public import RPC.Factorial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
@[expose] public section

/-! A concave integrated score on the full range used by the finite certificate.
The integral formulation does not require a special-function library. -/
namespace RPC
open Proof Matrix Real MeasureTheory
open scoped ComplexOrder
noncomputable section
variable {n r j m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {p x y ε M ρ δ : ℝ}

def reserve (p x : ℝ) := 1-p*(1+x)/x

def lossSlope (r : ℕ) (p x : ℝ) := r*(-log (reserve p x))/x

def lossClock (r : ℕ) (p ε x : ℝ) := ∫ z in ε..x, lossSlope r p z

lemma reserve_mono (hp : 0 < p) (hx : 0 < x) (hxy : x ≤ y) :
    reserve p x ≤ reserve p y := by
  unfold reserve
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (hx.trans_le hxy) hx]
  nlinarith

lemma slope_sign (hp : 0 < p) (he : 0 < ε) (hc : exp (-1) ≤ reserve p ε)
    (hx : ε ≤ x) : 0 ≤ -log (reserve p x) ∧ -log (reserve p x) ≤ 1 := by
  have h := hc.trans (reserve_mono hp he hx)
  have hx' := he.trans_le hx
  have hv := log_le_log (exp_pos _) h
  rw [log_exp] at hv
  have hu : reserve p x ≤ 1 := sub_le_self _ (by positivity)
  exact ⟨neg_nonneg.mpr (log_nonpos ((exp_pos _).le.trans h) hu),by linarith⟩

lemma slope_anti (r : ℕ) (hp : 0 < p) (he : 0 < ε) (hc : exp (-1) ≤ reserve p ε)
    (hx : ε ≤ x) (hxy : x ≤ y) : lossSlope r p y ≤ lossSlope r p x := by
  have hx' := he.trans_le hx
  have h0 := (exp_pos _).trans_le (hc.trans (reserve_mono hp he hx))
  have hk := (slope_sign hp he hc hx).1
  apply le_trans (b:=(r:ℝ)*(-log (reserve p x))/y)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (neg_le_neg (log_le_log h0 (reserve_mono hp hx' hxy))) (Nat.cast_nonneg _))
      (hx'.le.trans hxy)
  exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hk) hx' hxy

lemma slope_int (r : ℕ) (hp : 0 < p) (he : 0 < ε) (hc : exp (-1) ≤ reserve p ε)
    (hx : ε ≤ x) (hxy : x ≤ y) : IntervalIntegrable (lossSlope r p) volume x y := by
  apply AntitoneOn.intervalIntegrable
  rw [Set.uIcc_of_le hxy]
  exact fun a ha b _ hab => slope_anti r hp he hc (hx.trans ha.1) hab

theorem integrated_rate (hr : 1 ≤ r) (hp : 0 < p) (he : 0 < ε)
    (hc : exp (-1) ≤ reserve p ε) :
    HeatRate r ε (-log (1-p)) (lossClock r p ε) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  have hp' : 0 < 1-p := by
    have h := (exp_pos _).trans_le hc
    unfold reserve at h
    have hh := (div_lt_iff₀ he).mp (show p*(1+ε)/ε < 1 by linarith)
    nlinarith
  constructor
  · intro x y hx hxy
    unfold lossClock
    rw [← intervalIntegral.integral_add_adjacent_intervals (slope_int r hp he hc le_rfl hx)
      (slope_int r hp he hc hx hxy)]
    apply le_add_of_nonneg_right
    refine intervalIntegral.integral_nonneg hxy (fun z hz => ?_)
    exact div_nonneg (mul_nonneg hr'.le (slope_sign hp he hc (hx.trans hz.1)).1)
      (he.le.trans (hx.trans hz.1))
  intro x hx
  have hx' := he.trans hx
  have hsign := slope_sign hp he hc hx.le
  have hid : lossSlope r p x * (x/r) = -log (reserve p x) := by
    unfold lossSlope
    field_simp
  refine ⟨lossSlope r p x,div_nonneg (mul_nonneg hr'.le hsign.1) hx'.le,?_,?_,?_⟩
  · rw [hid]; exact hsign.2
  · have hs := (exp_pos _).trans_le (hc.trans (reserve_mono hp he hx.le))
    rw [hid,neg_neg,neg_neg,exp_log hs,exp_log hp']
    unfold reserve
    field_simp
    exact le_of_eq (by ring)
  · intro y hy hyx
    unfold lossClock
    rw [← intervalIntegral.integral_add_adjacent_intervals (slope_int r hp he hc le_rfl hy.le)
      (slope_int r hp he hc hy.le hyx)]
    have h := intervalIntegral.integral_mono_on hyx
      (intervalIntegrable_const (c:=lossSlope r p x)) (slope_int r hp he hc hy.le hyx)
      (fun z hz => slope_anti r hp he hc (hy.le.trans hz.1) hz.2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    linarith

/-- A concrete pair of scalar tests suffices for one run, including absorption and the cap. -/
theorem integrated_run (hA : A.PosSemidef) (hr : 1 ≤ r) (hp : 0 < p)
    (he : 0 < ε) (hc : exp (-1) ≤ reserve p ε)
    (hM : 0 < M) (hρ : 0 < ρ) (hd : ρ < δ)
    (hstart : (r.factorial:ℝ)*((r+j).choose r:ℝ) ≤ (1+M)^j * ρ)
    (hfinish : lossClock r p ε M - log (δ-ρ) ≤ m*(-log (1-p))) :
    expectation (failure ε (tailEigenvalueSum A hA.1 r)) (min n (r+j+m)) A ≤ δ := by
  have hn := Matrix.rank_le_width A
  by_cases hx : A.rank ≤ min n (r+j+m)
  · rw [failure_exhausted hA hx (mul_nonneg (by positivity) (tailEigenvalueSum_nonneg hA r))]
    exact (hρ.trans hd).le
  have hrk : r < A.rank := by omega
  rw [min_eq_right (by omega : r+j+m ≤ n)]
  have h1 := le_of_mul_le_mul_left
    ((epperly_trace hA hrk (by omega : r+j ≤ n) hM).trans hstart) (by positivity)
  have h2 : exp (lossClock r p ε M - lossClock r p ε ε - m*(-log (1-p))) ≤ δ-ρ := by
    rw [← le_log_iff_exp_le (sub_pos.mpr hd)]
    rw [show lossClock r p ε ε = 0 by simp [lossClock]]
    linarith
  refine (heat_split (integrated_rate hr hp he hc) hr (tailEigenvalueSum_pos hA hrk)
    he hA le_rfl M (r+j) m).trans ?_
  exact (add_le_add h2 h1).trans_eq (by ring)

end
end RPC
