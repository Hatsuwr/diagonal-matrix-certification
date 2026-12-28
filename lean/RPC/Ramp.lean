module
public import RPC.Schedule
@[expose] public section
namespace RPC.Schedule
open Proof Real Finset
noncomputable section
variable {r k : ℕ} {c u v t m : ℝ}

def ramp (c x : ℝ) := max 0 (x-c)
def poly (r : ℕ) (c x : ℝ) :=
  (r:ℝ)*(ramp c x)^2/2 + ramp c x/2

lemma diff (hr : 0 < (r:ℝ)) (hx : v = u+1/r) (c : ℝ) :
    poly r c v ≤ poly r c u + ramp c v := by
  have huv : u < v := by rw [hx]; exact lt_add_of_pos_right _ (by positivity)
  have hv : (r:ℝ)*(v-c) = (r:ℝ)*(u-c)+1 := by rw [hx];field_simp;ring
  unfold poly ramp
  rcases le_total v c with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_left (sub_nonpos.mpr (huv.le.trans h))]
    norm_num
  rw [max_eq_right (sub_nonneg.mpr h)]
  rcases le_total u c with h'|h'
  · rw [max_eq_left (sub_nonpos.mpr h')]
    have ht : (r:ℝ)*(v-c) ≤ 1 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr h')]
    nlinarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h)]
  rw [max_eq_right (sub_nonneg.mpr h')]
  linarith only [congrArg (fun x : ℝ => x*(v-c+(u-c))) hv]

lemma poly_sum (hr : 0 < (r:ℝ)) (hc : 0 ≤ c) (k : ℕ) :
    poly r c (k/r) ≤ area r k (ramp c) := by
  induction k with
  | zero => simp [poly,ramp,area,hc]
  | succ k ih =>
    unfold area at *
    rw [sum_range_succ,Nat.cast_succ]
    exact (diff hr (by rw [add_div] : ((k:ℝ)+1)/r = (k:ℝ)/r+1/r) c).trans (add_le_add ih le_rfl)

def contribution (c : ℝ) (r k : ℕ) :=
    (3.44-c)^2/2*r+(3.44-c)*((k:ℝ)-3.44*r)+(3-c)/2

lemma estimate (hr : 0 < (r:ℝ)) (hk : 3*r ≤ k) (hc : 0 ≤ c) (hc' : c ≤ 3.44) :
    contribution c r k ≤ area r k (ramp c) := by
  refine le_trans ?_ (poly_sum hr hc k)
  let x := ramp c (k/r)
  have hx : k/r-c ≤ x := le_max_right _ _
  have hk' : (3:ℝ) ≤ k/r := (le_div_iff₀ hr).mpr (by exact_mod_cast hk)
  have h1 : k - c*r ≤ x*(r:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hx hr.le
    rw [sub_mul,div_mul_cancel₀ _ hr.ne'] at h
    exact h
  change contribution c r k ≤ (r:ℝ)*x^2/2+x/2
  unfold contribution
  linarith only [mul_nonneg hr.le (sq_nonneg (x-(3.44-c))),
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hc'), hx,hk']

/-- Affine minorant in clock time, obtained from two elementary
logarithmic inequalities. -/
lemma tangent {y e : ℝ} (hy : 0 < y) (he : 2 ≤ e) (ht : t-1 ≤ F (e-1))
    (hm : m = (y/(1+y))^2) {a : ℝ}
    (ha : a ≤ log (1+y)-m*(1+log y-1/y)) : a+m*t ≤ log e := by
  let x := e-1
  have hx : 0 < x := by unfold x;linarith
  have hw := strictConcaveOn_log_Ioi.concaveOn.2 (show (1:ℝ) ∈ Set.Ioi 0 from one_pos)
    (show x/y ∈ Set.Ioi (0:ℝ) from div_pos hx hy) (by positivity : 0 ≤ 1/(1+y))
    (by positivity : 0 ≤ y/(1+y)) (by field_simp)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,log_one,mul_zero,zero_add,
    show 1/(1+y)*1+y/(1+y)*(x/y) = e/(1+y) by field_simp;unfold x;ring,
    log_div (by linarith : e ≠ 0) (by positivity),log_div hx.ne' hy.ne'] at hw
  have h0 := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h0
  have h1 : m*(log x-log y+1/y-1/x) ≤ y/(1+y)*(log x-log y) := by
    rw [hm]
    have hh : 0 ≤ y/(1+y)^2 := by positivity
    have heq : m*(1/y-1/x) = y/(1+y)^2*(1-y/x) := by rw [hm];field_simp
    rw [hm] at heq
    have hs := mul_le_mul_of_nonneg_left (show 1-y/x ≤ log x-log y by linarith) hh
    rw [← heq] at hs
    rw [div_pow]
    rw [div_pow] at hs
    field_simp at hs ⊢
    linarith
  have h2 : 0 ≤ m := hm.symm ▸ sq_nonneg _
  change t-1 ≤ log x - 1/x at ht
  linarith only [mul_le_mul_of_nonneg_left ht h2,h1,ha,hw]
end
end RPC.Schedule
