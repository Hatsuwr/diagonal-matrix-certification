/-
Adapted from Ezzeri Esa, Proof/MeanDet.lean and Proof/ConditionalMean.lean.
Apache-2.0, see LICENSE. The revised scale uses the active trace invariant.
-/
module
public import RPC.Weight
@[expose] public section
namespace RPC.Charge
open Matrix Proof
open scoped ComplexOrder
noncomputable section
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {S : Finset (Fin n)} {ξ : ℝ}

lemma degree (hA : A.PosSemidef) (hp : (principal A S).PosDef) (hξ : 0 < ξ)
    (hc : ξ * (((S.card:ℝ)+1)/2) = (trace (setResidual A S)).re) :
    esymmEigenvalues A hA.1 S.card ≤
      (principal A S).det.re * (meanWeight A S ξ).det.re * Real.exp (((S.card:ℝ)+1)/2) := by
  let E := setResidual A S
  have hE := setResidual_posSemidef hA hp
  have hF : (A - E).PosSemidef := by
    unfold E
    rw [terminal_part hA.1, extensionMatrix]
    exact hp.inv.posSemidef.mul_mul_conjTranspose_same _
  have h1 := potential_add_le hF hE (inv_nonneg.mpr hξ.le)
  rw [show A - E + setResidual A S = A from sub_add_cancel _ _, ← hc,
    inv_mul_cancel_left₀ hξ.ne'] at h1
  have h2 := (esymm_term_le hA (inv_nonneg.mpr hξ.le) S.card).trans h1
  have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hξ.le S.card)
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hξ.ne', one_pow, one_mul,
    ← mul_assoc, det_terminal_weight hA.1 hp hξ] at h3
  exact h3

theorem mean_det {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    {S : Finset (Fin n)} (hS : S.card = r) (hrank : r < A.rank) (hμ : 0 < pivotLaw A S) :
    (det (principal (rootMean A S) S)).re ≤ Real.exp (((r:ℝ)+1)/2) * volumeLaw A hA.1 S := by
  subst r
  have hp := principal_posDef_of_pivotLaw_pos hA hrank hμ
  have hm := rootMean_posDef hA hrank hμ
  let c := (trace (setResidual A S)).re
  let ξ := c / (((S.card:ℝ)+1)/2)
  have hc : 0 < c := (tailEigenvalueSum_pos hA hrank).trans_le (terminal_cost_ge_tail hA hp)
  have hr' : 0 < ((S.card:ℝ)+1)/2 := by positivity
  have hξ : 0 < ξ := div_pos hc hr'
  have he : ξ * (((S.card:ℝ)+1)/2) = c := div_mul_cancel₀ _ hr'.ne'
  have hw := meanWeight_pd hp hξ
  have h1 := root hA hp hξ (by change _ = 2*c; linarith)
  have h2 := det_mul_le_exp_trace hw.posSemidef hm.posSemidef
  rw [Fintype.card_coe] at h2
  have h3 := h2.trans (Real.exp_le_one_iff.mpr (sub_nonpos.mpr h1))
  have h4 := degree hA hp hξ he
  have h5 := (Complex.lt_def.mp hm.det_pos).1.le
  have h6 := (Complex.lt_def.mp hp.det_pos).1.le
  rw [volumeLaw, ← mul_div_assoc, le_div_iff₀ (esymmEigenvalues_pos hA hrank.le)]
  refine (mul_le_mul_of_nonneg_left h4 h5).trans ?_
  have hh := mul_le_mul_of_nonneg_left h3 (mul_nonneg (Real.exp_pos _).le h6 :
    0 ≤ Real.exp (((S.card:ℝ)+1)/2) * (principal A S).det.re)
  rw [mul_one] at hh
  exact le_trans (le_of_eq (by ring)) hh

end
end RPC.Charge
