module
public import RPC.Envelope
@[expose] public section
/-! A family of local certificates with an exact geometric multiplier.
    Also contains the fixed multiple of the ordinary drift clock. -/
namespace RPC
open Proof Matrix Real
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {q x y a ε : ℝ}

/-- Use stable expressions near zero by splitting off the logarithm of a ratio. -/
def speed (r : ℕ) (q x : ℝ) : ℝ := r*(q*log (x-q) + log ((x-q)/x))

lemma speed_tangent (r : ℕ) (hq : 0 < q) (hy : q < y) (hxy : y ≤ x) :
    speed r q y ≤ speed r q x - (r*q*(1+x)/(x*(x-q)))*(x-y) := by
  have hy0 := hq.trans hy
  have hx0 := hy0.trans_le hxy
  have hy' := sub_pos.mpr hy
  have hx' := sub_pos.mpr (hy.trans_le hxy)
  have h1 := log_le_sub_one_of_pos (div_pos hy' hx')
  rw [log_div hy'.ne' hx'.ne'] at h1
  have h2 := log_le_sub_one_of_pos (div_pos (div_pos hy' hy0) (div_pos hx' hx0))
  rw [log_div (div_pos hy' hy0).ne' (div_pos hx' hx0).ne'] at h2
  have h3 : q*((y-q)/(x-q)-1)+((y-q)/y/((x-q)/x)-1) ≤
      -(q*(1+x)/(x*(x-q)))*(x-y) := by
    have h : 0 ≤ q*(x-y)^2 := mul_nonneg hq.le (sq_nonneg _)
    field_simp
    nlinarith only [h]
  have h4 : q*log (y-q) + log ((y-q)/y) ≤ q*log (x-q) + log ((x-q)/x) -
      (q*(1+x)/(x*(x-q)))*(x-y) := by linarith only [mul_le_mul_of_nonneg_left h1 hq.le,h2,h3]
  unfold speed
  exact (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) r)).trans_eq (by ring)

theorem speed_rate (hr : 1 ≤ r) (hq : 0 < q) (he : q < ε) :
    Rate r ε (log (1+q)) (speed r q) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  constructor
  · intro x y hx hy
    have hx' := sub_pos.mpr (he.trans_le hx)
    have hy' := sub_pos.mpr ((he.trans_le hx).trans_le hy)
    exact (speed_tangent r hq (he.trans_le hx) hy).trans
      (sub_le_self _ (mul_nonneg (by have := (hq.trans he).trans_le (hx.trans hy); positivity)
        (sub_nonneg.mpr hy)))
  intro x hx
  have hx0 := (hq.trans he).trans hx
  have hx' := sub_pos.mpr (he.trans hx)
  refine ⟨r*q*(1+x)/(x*(x-q)),by positivity,?_,fun y hy h =>
    speed_tangent r hq (he.trans hy) h⟩
  rw [exp_neg,exp_log (by positivity)]
  apply le_of_eq
  field_simp
  ring

/-- The earlier fixed-clock estimate. -/
theorem fixed_rate (hr : 1 ≤ r) (he : 0 < ε) (ha : 0 < a) :
    Rate r ε (a/(r+a*((1+ε)/ε))) (fun x => a*F x) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  constructor
  · intro x y hx hy
    rcases hy.eq_or_lt with h|h
    · exact (congrArg (fun z => a*F z) h).le
    exact mul_le_mul_of_nonneg_left (F_strict (he.trans_le hx) h).le ha.le
  intro x hx
  have hx' := he.trans hx
  refine ⟨a*(1+x)/x^2,by positivity,?_,?_⟩
  · have hratio : (1+x)/x ≤ (1+ε)/ε := by
      rw [div_le_div_iff₀ hx' he]
      linarith
    have h1 : a/(r+a*((1+ε)/ε)) ≤ a/(r+a*((1+x)/x)) :=
      div_le_div_of_nonneg_left ha.le (by positivity)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hratio ha.le))
    calc
      _ = (1-a/(r+a*((1+x)/x)))*(1+x) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp (-(a/(r+a*((1+ε)/ε))))]) (by positivity)
  intro y hy hyx
  apply le_sub_comm.mp
  have hh := mul_le_mul_of_nonneg_left (F_loss (he.trans hy) hyx) ha.le
  rw [mul_sub] at hh
  exact le_trans (le_of_eq (by ring)) hh

end
end RPC
