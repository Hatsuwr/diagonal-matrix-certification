module
public import RPC.Ordered
public import RPC.RatioJoint
@[expose] public section
namespace RPC.Ordered
open Proof Matrix Finset Real
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ} {ξ t : ℝ}

def multiplier (hA : A.IsHermitian) (ξ : ℝ) := ∏ i, adj (hA.eigenvalues i) ξ

lemma multiplier_pos (hA : A.PosSemidef) (hξ : 0 < ξ) : 0 < multiplier hA.1 ξ :=
  prod_pos fun i _ => adj_pos (hA.eigenvalues_nonneg i) hξ

lemma split_prod (h : A.IsHermitian) (hr : r ≤ n) (ht : 0 < t) :
    t^r * potential t⁻¹ A =
      (∏ i ∈ headIndices n r, (h.eigenvalues i+t)) *
        ∏ i ∈ (headIndices n r)ᶜ, (1+t⁻¹*h.eigenvalues i) := by
  rw [potential_eq_prod h,← prod_mul_prod_compl (headIndices n r),← mul_assoc]
  congr 1
  rw [show t^r = ∏ _i ∈ headIndices n r, t by rw [prod_const,card_head hr],← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  field_simp
  ring

theorem full_spectrum (hA : A.PosSemidef) (hL : L.PosSemidef)
    (hle : (A-L).PosSemidef) (hr : r ≤ n) (hrk : L.rank ≤ r) (hξ : 0 < ξ) (ht : ξ ≤ t) :
    (esymmEigenvalues A hA.1 r)^3 * multiplier hA.1 ξ ≤
      (t^r*potential t⁻¹ L)^3 * 2^r *
        exp (3*beta (ξ/t)/t*((trace (A-L)).re-tailEigenvalueSum A hA.1 r) +
          rate t ξ*tailEigenvalueSum A hA.1 r) := by
  let a := hA.1.eigenvalues
  let l := hL.1.eigenvalues
  let S := headIndices n r
  have ht' := hξ.trans_le ht
  have hz : 0 < z*t := mul_pos (by norm_num [z]) ht'
  have he := mul_le_mul_of_nonneg_left (esymm_term_le hA (inv_pos.mpr hz).le r) (pow_pos hz r).le
  rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ hz.ne',one_pow,one_mul,split_prod hA.1 hr hz] at he
  have h0 : 0 ≤ esymmEigenvalues A hA.1 r := by
    unfold esymmEigenvalues
    exact sum_nonneg fun s _ => prod_nonneg fun i _ => hA.eigenvalues_nonneg i
  have h1 := prod_le_prod₀ (s:=S)
    (fun i _ => mul_nonneg (pow_nonneg (add_nonneg (hA.eigenvalues_nonneg i) hz.le) 3)
      (adj_pos (hA.eigenvalues_nonneg i) hξ).le)
    (fun i _ => pair (hL.eigenvalues_nonneg i) (eigen_le hA.1 hL.1 hle i) hξ ht)
  have h2 := prod_le_prod₀ (s:=Sᶜ)
    (fun i _ => mul_nonneg (pow_nonneg (add_nonneg zero_le_one
      (mul_nonneg (inv_pos.mpr hz).le (hA.eigenvalues_nonneg i))) 3)
        (adj_pos (hA.eigenvalues_nonneg i) hξ).le)
    (fun i _ => small (hA.eigenvalues_nonneg i) ht' hξ)
  have h3 : (∏ i ∈ Sᶜ, (1+t⁻¹*l i)) = 1 := prod_eq_one fun i hi => by
    simp [l,after_rank hL hrk i hi]
  rw [prod_mul_distrib,prod_pow,prod_mul_distrib,prod_mul_distrib,prod_pow,
    prod_const,show S.card = r from card_head hr,← exp_sum,← Finset.mul_sum] at h1
  rw [prod_mul_distrib,prod_pow,← exp_sum,← Finset.mul_sum] at h2
  unfold S at h1 h2 h3
  unfold l at h3
  rw [gap hA.1 hL hrk] at h1
  rw [← tail_eq_sum_compl] at h2
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 he _) (multiplier_pos hA hξ).le).trans ?_
  rw [multiplier,← prod_mul_prod_compl (headIndices n r) (fun i => adj (hA.1.eigenvalues i) ξ),split_prod hL.1 hr ht',
    h3,mul_one,mul_pow,exp_add,← mul_assoc _ (exp _) (exp _),mul_mul_mul_comm]
  have hn : 0 ≤ ∏ i ∈ Sᶜ, (1+(z*t)⁻¹*a i) :=
    prod_nonneg fun i _ => add_nonneg zero_le_one (mul_nonneg (inv_pos.mpr hz).le (hA.eigenvalues_nonneg i))
  have hn' : 0 ≤ ∏ i ∈ S, (l i+t) :=
    prod_nonneg fun i _ => add_nonneg (hL.eigenvalues_nonneg i) ht'.le
  exact mul_le_mul h1 h2 (mul_nonneg (pow_nonneg hn _) (prod_nonneg fun i _ =>
    (adj_pos (hA.eigenvalues_nonneg i) hξ).le)) (mul_nonneg
      (mul_nonneg (pow_nonneg hn' _) (by positivity)) (exp_pos _).le)
end
end RPC.Ordered
