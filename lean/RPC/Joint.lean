module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
/-! Scalar inequality coupling the head determinant and the shared Gaussian cost. -/
namespace RPC
open Real
noncomputable section
variable {u l d : ℝ}

lemma small_log : log (4/3) ≤ (29:ℝ)/100 := by
  have h := log_le_sub_one_of_pos (show 0 < (4/3:ℝ)^5 / 2^2 by positivity)
  rw [log_div (by norm_num) (by norm_num), log_pow, log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9]

lemma knot_log : log (2489/1000) ≤ (91189:ℝ)/100000 := by
  have h := log_le_sub_one_of_pos (show 0 < (2489/1000:ℝ)^19 / 2^25 by positivity)
  rw [log_div (by norm_num) (by norm_num), log_pow, log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9]

lemma log_tangent {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    log x ≤ log z + x/z - 1 := by
  have h := log_le_sub_one_of_pos (div_pos hx hz)
  rw [log_div hx.ne' hz.ne'] at h
  linarith

lemma joint_zero (hu : 0 ≤ u) (hl : 0 ≤ l) :
    log ((l+u+3/5)/(l+1)) ≤ u/2 := by
  by_cases h : u+3/5 ≤ 1
  · have hb := log_le_sub_one_of_pos (show 0 < (l+u+3/5)/(l+1) by positivity)
    exact hb.trans (by rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; nlinarith)
  have hx : (l+u+3/5)/(l+1) ≤ u+3/5 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine (log_le_log (by positivity) hx).trans ?_
  linarith [log_tangent (show 0 < u+3/5 by positivity) (show (0:ℝ)<2 by norm_num),log_two_lt_d9]

lemma joint_one (hu : 0 ≤ u) (hl : 0 ≤ l) :
    log ((l+u+3/5)/(l+1)) - 2/(3*(2*(l+u)+3)) ≤ 431/1000*u := by
  by_cases h : u+3/5 ≤ 1
  · have hb := log_le_sub_one_of_pos (show 0 < (l+u+3/5)/(l+1) by positivity)
    have hj : (l+u+3/5)/(l+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith [show 0 ≤ 2/(3*(2*(l+u)+3)) by positivity]
  by_cases hg : u+3/5 ≤ 4/3
  · have hx : (l+u+3/5)/(l+1) ≤ u+3/5 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hh := log_le_log (by positivity) hx
    linarith [log_tangent (show 0 < u+3/5 by positivity) (show (0:ℝ)<4/3 by norm_num),
      small_log, show 0 ≤ 2/(3*(2*(l+u)+3)) by positivity]
  have ha : log ((l+u+3/5)/(l+1)) ≤ log (u+3/5) - l/(4*(l+1)) := by
    refine (log_tangent (show 0 < (l+u+3/5)/(l+1) by positivity) (show 0 < u+3/5 by positivity)).trans ?_
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    apply add_le_add le_rfl
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hg) hl]
  have hb : 2/(3*(2*u+3))-2/(3*(2*(l+u)+3)) ≤ l/(4*(l+1)) := by
    field_simp
    ring_nf
    nlinarith [show 0 ≤ l*u^2 by positivity, show 0 ≤ l^2*u by positivity,
      show 0 ≤ l*u by positivity]
  have hc : log (u+3/5) - 2/(3*(2*u+3)) ≤ 431/1000*u := by
    have ht := log_tangent (show 0 < u+3/5 by positivity) (show (0:ℝ)<2489/1000 by norm_num)
    have hline : 2/(3*(2*u+3)) ≥
        2/(3*(2*(1889/1000)+3))-4*(u-1889/1000)/(3*(2*(1889/1000)+3)^2) := by
      field_simp
      nlinarith [sq_nonneg (u-1889/1000)]
    calc
      _ ≤ 91189/100000 + (u+3/5)/(2489/1000) - 1 -
        (2/(3*(2*(1889/1000)+3))-4*(u-1889/1000)/(3*(2*(1889/1000)+3)^2)) :=
          sub_le_sub (ht.trans (sub_le_sub (add_le_add knot_log le_rfl) le_rfl)) hline
      _ ≤ _ := by norm_num; linarith
  linarith

theorem joint (hu : 0 ≤ u) (hl : 0 ≤ l) (hd : 0 < d) (hd1 : d ≤ 1) :
    log ((l+u+3/5)/(l+1)) - log ((l+u+2*d)/(l+u+d))/3 ≤
      ((1-d)/2+431/1000*d)*u := by
  have hg : 2*d/(2*(l+u)+3) ≤ log ((l+u+2*d)/(l+u+d)) := by
    rw [show (l+u+2*d)/(l+u+d) = 1 + d/(l+u+d) by field_simp; ring]
    refine le_trans ?_ (le_log_one_add_of_nonneg (by positivity))
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hd1 hd.le]
  have h0 := mul_le_mul_of_nonneg_left (joint_zero hu hl) (sub_nonneg.mpr hd1)
  have h1 := mul_le_mul_of_nonneg_left (joint_one hu hl) hd.le
  rw [show 2*d/(2*(l+u)+3) = 3*(d*(2/(3*(2*(l+u)+3)))) by field_simp] at hg
  linarith

end
end RPC
