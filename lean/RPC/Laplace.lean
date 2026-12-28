module
public import RPC.Staged
@[expose] public section
/-! Laplace transform of the actual one-step trace drop. -/
namespace RPC
open Proof Matrix Real
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} {b x z v τ : ℝ}

def heat (hR : R.PosSemidef) (b : ℝ) := inBasis hR.1.eigenvectorUnitary
  (fun j => hR.1.eigenvalues j * exp (-(b*hR.1.eigenvalues j)))

lemma heat_psd (hR : R.PosSemidef) (b : ℝ) : (heat hR b).PosSemidef :=
  inBasis_psd _ _ (fun i => mul_nonneg (hR.eigenvalues_nonneg i) (exp_pos _).le)

lemma heat_lower (hv : 0 ≤ v) (b d : ℝ) :
    ((1+b*d)*exp (-(b*d)))*v - (b*exp (-(b*d)))*(v*v) ≤ v*exp (-(b*v)) := by
  have he : exp (-(b*v)) = exp (-(b*d))*exp (b*d-b*v) := by
    rw [← exp_add]; congr 1; ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (b*d-b*v))
    (mul_nonneg hv (exp_pos (-(b*d))).le)]

lemma laplace_diagonal (hR : R.PosSemidef) (b : ℝ) (i : Fin n) :
    (R i i).re * exp (-(b*((trace R).re-(trace (pivotStep R i)).re))) ≤
      (heat hR b i i).re := by
  let d := (trace R).re-(trace (pivotStep R i)).re
  let v := hR.1.eigenvalues
  let U := hR.1.eigenvectorUnitary
  have h := inBasis_psd U
    (fun j => v j*exp (-(b*v j))-(((1+b*d)*exp (-(b*d)))*v j -
      (b*exp (-(b*d)))*(v j*v j)))
    (fun j => sub_nonneg.mpr (heat_lower (hR.eigenvalues_nonneg j) b d))
  have h1 : inBasis U v = R := inBasis_self hR.1
  have h2 : inBasis U (fun j => v j*exp (-(b*v j))) = heat hR b := rfl
  rw [inBasis_sub,h2,inBasis_sub,inBasis_smul,inBasis_smul,inBasis_mul,h1] at h
  have hi := re_diag_nonneg h i
  simp only [Matrix.sub_apply,Complex.sub_re,Matrix.smul_apply,smul_eq_mul,
    Complex.re_ofReal_mul] at hi
  have he : ((R*R) i i).re = (R i i).re * d := by
    unfold d
    linarith [weighted_trace_pivot hR i]
  rw [he] at hi
  refine le_trans ?_ (sub_nonneg.mp hi)
  unfold d
  exact le_of_eq (by ring)

lemma heat_upper (hv : 0 ≤ v) (hb : 0 ≤ b) (hz : b*z ≤ 1) :
    v*exp (-(b*v)) ≤ ((1-b*z)*v+b*z^2)*exp (-(b*z)) := by
  have hp : 0 ≤ (1-b*z)*v+b*z^2 := add_nonneg (mul_nonneg (sub_nonneg.mpr hz) hv)
    (mul_nonneg hb (sq_nonneg _))
  have he : exp (-(b*z)) = exp (b*v-b*z)*exp (-(b*v)) := by
    rw [← exp_add]; congr 1; ring
  rw [he,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (b*v-b*z)) hp)
  nlinarith only [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hz)) (sq_nonneg (v-z))]

lemma heat_trace (hR : R.PosSemidef) (hb : 0 ≤ b) (hr : 1 ≤ r)
    (hx : 0 ≤ x) (hτ : tailEigenvalueSum R hR.1 r ≤ τ)
    (hT : (trace R).re = τ+x) (hz : b*(x/r) ≤ 1) :
    (trace (heat hR b)).re ≤ τ+x*exp (-(b*(x/r))) := by
  let H := headIndices n r
  let v := hR.1.eigenvalues
  let z := x/(r:ℝ)
  let u := tailEigenvalueSum R hR.1 r
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  have hz0 : 0 ≤ z := by unfold z; positivity
  have htail : ∑ i ∈ Hᶜ, v i*exp (-(b*v i)) ≤ u := by
    unfold u
    rw [tail_eq_sum_compl]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hR.eigenvalues_nonneg i)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb (hR.eigenvalues_nonneg i))))
  have hhead : ∑ i ∈ H, v i*exp (-(b*v i)) ≤
      ((1-b*z)*(τ+x-u)+r*(b*z^2))*exp (-(b*z)) := by
    refine le_trans (Finset.sum_le_sum (s:=H) (fun i _ =>
      heat_upper (hR.eigenvalues_nonneg i) hb hz)) ?_
    rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
    have hc : (H.card:ℝ) ≤ r := by exact_mod_cast card_headIndices_le n r
    have he : ∑ i ∈ H, v i = τ+x-u := by
      apply eq_sub_of_add_eq
      exact (head_sum_add_tail hR.1 r).trans hT
    rw [he]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hc (by positivity))) (exp_pos _).le
  rw [heat,trace_inBasis,← Finset.sum_add_sum_compl H]
  refine (add_le_add hhead htail).trans ?_
  have hid : (1-b*z)*(τ+x-u)+r*(b*z^2) = (1-b*z)*(τ-u)+x := by
    unfold z
    field_simp
    ring
  rw [hid,add_mul]
  have hu : 0 ≤ τ-u := sub_nonneg.mpr hτ
  have hs : (1-b*z)*exp (-(b*z)) ≤ 1 :=
    (mul_le_of_le_one_left (exp_pos _).le (sub_le_self _ (mul_nonneg hb hz0))).trans
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb hz0)))
  change _ ≤ τ+x*exp (-(b*z))
  linarith [mul_le_mul_of_nonneg_right hs hu]
end
end RPC
