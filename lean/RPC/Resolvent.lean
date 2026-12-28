module
public import RPC.Risk
public import RPC.Drift
@[expose] public section
/-!
Exponential trace-drop control by a resolvent. The diagonal lower tangent uses
the actual weighted trace change, with no change to the sampling rule.
-/
namespace RPC
open Proof Matrix Real
open scoped ComplexOrder
noncomputable section

variable {n r : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} {b x τ : ℝ}

lemma lower_tangent {v w : ℝ} (hv : 0 ≤ v) (hb : 0 ≤ b) :
    (2*w-w^2)*v - b*w^2*(v*v) ≤ v/(1+b*v) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [mul_nonneg hv (sq_nonneg (1-(1+b*v)*w))]

lemma upper_tangent {v z : ℝ} (hv : 0 ≤ v) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    v/(1+b*v) ≤ (v+b*z^2)/(1+b*z)^2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg hb (sq_nonneg (v-z))]

lemma drop_diagonal (hR : R.PosSemidef) (hb : 0 ≤ b) (i : Fin n) :
    (R i i).re * exp (-(b*((trace R).re-(trace (pivotStep R i)).re))) ≤
      (damped b R i i).re := by
  let Δ := (trace R).re-(trace (pivotStep R i)).re
  let v := hR.1.eigenvalues
  let U := hR.1.eigenvectorUnitary
  let w := 1/(1+b*Δ)
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (trace_pivotStep_re_le hR i)
  have hd := re_diag_nonneg hR i
  have hw : 0 < 1 + b*Δ := by positivity
  have h := inBasis_psd U
    (fun j => v j/(1+b*v j)-((2*w-w^2)*v j - b*w^2*(v j*v j)))
    (fun j => sub_nonneg.mpr (lower_tangent (hR.eigenvalues_nonneg j) hb))
  have h1 : inBasis U v = R := inBasis_self hR.1
  have h2 : inBasis U (fun j => v j/(1+b*v j)) = damped b R := (damped_spectral hR hb).symm
  rw [inBasis_sub,h2,inBasis_sub,inBasis_smul,inBasis_smul,inBasis_mul,h1] at h
  have hi := re_diag_nonneg h i
  simp only [Matrix.sub_apply,Complex.sub_re,Matrix.smul_apply,smul_eq_mul,
    Complex.re_ofReal_mul] at hi
  have he : ((R*R) i i).re = (R i i).re * Δ := by
    unfold Δ
    linarith [weighted_trace_pivot hR i]
  rw [he] at hi
  refine le_trans ?_ (sub_nonneg.mp hi)
  calc
    _ ≤ (R i i).re * w := by
      refine mul_le_mul_of_nonneg_left ?_ hd
      change exp (-(b*Δ)) ≤ 1/(1+b*Δ)
      rw [exp_neg,one_div]
      exact (inv_le_inv₀ (exp_pos _) hw).mpr (by linarith [add_one_le_exp (b*Δ)])
    _ = _ := by unfold w; field_simp; ring

lemma damped_excess (hR : R.PosSemidef) (hb : 0 ≤ b) (hr : 1 ≤ r)
    (hx : 0 ≤ x) (hτ : tailEigenvalueSum R hR.1 r ≤ τ)
    (hT : (trace R).re = τ+x) :
    (trace (damped b R)).re ≤ τ + r*x/(r+b*x) := by
  let H := headIndices n r
  let v := hR.1.eigenvalues
  let z := x/(r:ℝ)
  let u := tailEigenvalueSum R hR.1 r
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  have hz : 0 ≤ z := by unfold z; positivity
  have hpos : 0 < (1+b*z)^2 := by positivity
  have htail : ∑ i ∈ Hᶜ, v i/(1+b*v i) ≤ u := by
    unfold u
    rw [tail_eq_sum_compl]
    exact Finset.sum_le_sum fun i _ => div_le_self (hR.eigenvalues_nonneg i)
      (le_add_of_nonneg_right (mul_nonneg hb (hR.eigenvalues_nonneg i)))
  have hhead : ∑ i ∈ H, v i/(1+b*v i) ≤ (τ+x-u+r*(b*z^2))/(1+b*z)^2 := by
    refine le_trans (Finset.sum_le_sum (s:=H) (fun i _ =>
      upper_tangent (hR.eigenvalues_nonneg i) hb hz)) ?_
    rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    have hc : (H.card:ℝ) ≤ r := by exact_mod_cast card_headIndices_le n r
    have he : ∑ i ∈ H, v i = τ+x-u := by
      apply eq_sub_of_add_eq
      exact (head_sum_add_tail hR.1 r).trans hT
    rw [he]
    exact div_le_div_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hc (by positivity))) hpos.le
  rw [damped_spectral hR hb,trace_inBasis,← Finset.sum_add_sum_compl H]
  refine (add_le_add hhead htail).trans ?_
  have hid : (x+r*(b*z^2))/(1+b*z)^2 = r*x/(r+b*x) := by
    unfold z
    field_simp
  rw [← hid,show τ+x-u+r*(b*z^2) = τ-u+(x+r*(b*z^2)) by ring,add_div]
  have hu : 0 ≤ τ-u := sub_nonneg.mpr hτ
  have hc : 1 ≤ (1+b*z)^2 := one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hb hz))
  linarith [div_le_self hu hc]

end
end RPC
