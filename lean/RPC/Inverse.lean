module
public import RPC.Support
public import RPC.Price
@[expose] public section
/-! Discrete inverse drift. The reference level and the slope are
chosen at the exact inverse, so there is no discretization loss. -/
namespace RPC.Schedule
open Proof Matrix Real Finset Block
open scoped ComplexOrder
noncomputable section
variable {n r k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {x y e τ d : ℝ}

def p (r : ℕ) (e : ℝ) : ℝ := 1-(1-1/e^2)/r
def liftSlope (r : ℕ) (d y e : ℝ) := d*y/(e*p r e)

lemma solve (hr : (2:ℝ) ≤ r) (hy : 2 ≤ y) :
    ∃ e, y ≤ e ∧ y = e - (e-1)^2 / ((r:ℝ)*e) := by
  let f := fun e : ℝ => e - (e-1)^2/((r:ℝ)*e)
  have hr' : 0 < (r:ℝ) := by linarith
  have hy' : 0 < y := by linarith
  have hc : ContinuousOn f (Set.Icc y (2*y)) := by
    unfold f
    refine continuousOn_id.sub (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro z hz
    exact (mul_pos hr' (hy'.trans_le hz.1)).ne'
  have h0 : f y ≤ y := sub_le_self _ (by positivity)
  have h1 : y ≤ f (2*y) := by
    unfold f
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg y)]
  obtain ⟨e,he,hh⟩ := intermediate_value_Icc (by linarith : y ≤ 2*y) hc
    (show y ∈ Set.Icc (f y) (f (2*y)) from ⟨h0,h1⟩)
  exact ⟨e,he.1,hh.symm⟩

lemma clock_next (hr : (2:ℝ) ≤ r) (hy : 2 ≤ y) (he : y ≤ e)
    (heq : y = e - (e-1)^2/((r:ℝ)*e)) (h : (k:ℝ)/r-1 ≤ F (y-1)) :
    (↑(k+1:ℕ):ℝ)/r-1 ≤ F (e-1) := by
  have hr' : 0 < (r:ℝ) := by linarith
  have he' : 0 < e := by linarith
  have he1 : 0 < e-1 := by linarith
  have hh := F_loss (by linarith : 0 < y-1) (sub_le_sub he (le_refl 1))
  rw [show (e-1-(y-1))*(1+(e-1))/(e-1)^2 = 1/(r:ℝ) by rw [heq];field_simp;ring] at hh
  push_cast
  rw [add_div]
  linarith

lemma bounds (hr : (2:ℝ) ≤ r) (he : 2 ≤ e) :
    1/2 ≤ p r e ∧ p r e ≤ 1 := by
  have hr' : 0 < (r:ℝ) := by linarith
  have he' : 0 < e := by linarith
  have hb : 1/e^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  unfold p
  constructor
  · rw [le_sub_comm,div_le_iff₀ hr']
    linarith [show 0 < 1/e^2 by positivity]
  exact sub_le_self _ (div_nonneg (sub_nonneg.mpr hb) hr'.le)

lemma slope_bounds (hr : (2:ℝ) ≤ r) (hy : 2 ≤ y) (he : y ≤ e)
    (heq : y = e - (e-1)^2/((r:ℝ)*e)) (hd : 0 < d) :
    d ≤ liftSlope r d y e ∧ liftSlope r d y e ≤ 2*d := by
  have hp := (bounds hr (hy.trans he)).1
  have hr' : 0 < (r:ℝ) := by linarith
  have he' : 0 < e := by linarith
  have hb : 0 < p r e := by linarith
  unfold liftSlope
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hd.le
    rw [heq,p]
    field_simp
    nlinarith
  have hh := mul_le_mul_of_nonneg_left hp he'.le
  nlinarith [mul_le_mul_of_nonneg_left (show y ≤ 2*(e*p r e) by linarith) hd.le]

def ray (τ y d x : ℝ) := y*τ*(1+d*(x/τ-2))

lemma affine (hr : (2:ℝ) ≤ r) (hy : 2 ≤ y) (he : y ≤ e) (ht : 0 < τ)
    (heq : y = e - (e-1)^2/((r:ℝ)*e)) (d x : ℝ) :
    line (2*e/(e+1)*τ) (p r e)⁻¹ (ray τ y d x) = ray τ e (liftSlope r d y e) x := by
  have hp := (bounds hr (hy.trans he)).1
  have hr' : 0 < (r:ℝ) := by linarith
  have he' : 0 < e := by linarith
  have hb : 0 < p r e := by linarith
  have hh : 2*e/(e+1)*(p r e -1) + y = e*p r e := by
    rw [p,heq]
    field_simp
    ring
  unfold line ray liftSlope
  field_simp
  field_simp at hh
  linear_combination τ*hh

end
end RPC.Schedule
