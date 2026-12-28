/-
The occupation recursion and matrix decomposition use Ezzeri Esa,
Proof/Terminal.lean (Apache 2.0, see LICENSE). The precision invariant
and exact trace correction are added for the larger regularizer.
-/
module
public import RPC.Active
@[expose] public section
namespace RPC.Charge
open Proof Matrix Real
open scoped ComplexOrder
noncomputable section
variable {n d : ℕ} {A R E : Matrix (Fin n) (Fin n) ℂ} {S J : Finset (Fin n)} {ξ : ℝ}

lemma trace_active (hR : R.PosSemidef)
    (h : R = E + extensionMatrix A S * principal R S * (extensionMatrix A S)ᴴ)
    (hz : ∀ i ∈ S, i ∉ J → ∀ b, R i b = 0)
    (ht : trace ((principal A S)⁻¹ * principal R S) = (d:ℂ)) (hpos : 0 < (trace R).re) (ξ : ℝ) :
    (trace (meanWeight A S ξ * principal (occupationStep R J) S)).re =
      1-((trace E).re-ξ*d)/(trace R).re := by
  have he : principal (occupationStep R J) S =
      (((trace R).re)⁻¹ : ℝ) • principal R S := by
    ext a b
    change (if a.val ∈ J ∧ b.val ∈ J then R a b / trace R else 0) =
      ((trace R).re)⁻¹ • R a b
    rw [Complex.real_smul, Complex.ofReal_inv, coe_re_of_nonneg hR.trace_nonneg]
    split_ifs with hab
    · rw [div_eq_mul_inv, mul_comm]
    · have he0 : R a b = 0 := by
        by_cases ha : a.val ∈ J
        · rw [← hR.1.apply, hz _ b.property (fun hb => hab ⟨ha, hb⟩), star_zero]
        exact hz _ a.property ha _
      rw [he0, mul_zero]
  rw [he, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, inv_mul_eq_div]
  have he' := congrArg (fun M => (trace M).re) h
  change (trace R).re = (trace (E + _)).re at he'
  rw [trace_add,Complex.add_re,trace_mul_cycle] at he'
  rw [meanWeight,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,
    Complex.add_re,Complex.re_ofReal_mul,ht,Complex.natCast_re,eq_sub_iff_add_eq,← add_div,
    div_eq_iff hpos.ne']
  linarith

def debt (ξ c : ℝ) (d : ℕ) := (d:ℝ)*c-ξ*d*(d+1)/2

lemma cost_rec (hp : (principal A S).PosDef) (he : columns E S = 0)
    (hξ : 0 ≤ ξ) (hc : ξ * (S.card+1) ≤ 2*(trace E).re) (he0 : 0 < (trace E).re)
    (hR : R.PosSemidef) (h : R = E + extensionMatrix A S * principal R S * (extensionMatrix A S)ᴴ)
    (hJ : J ⊆ S) (hP : (principal R J).PosDef)
    (hz : ∀ i ∈ S, i ∉ J → ∀ b, R i b = 0) (hd : J.card = d)
    (hinv : principal R S * (principal A S)⁻¹ * principal R S = principal R S)
    (ht : trace ((principal A S)⁻¹ * principal R S) = (d:ℂ)) :
    (trace (meanWeight A S ξ * principal (occupationMean d R J) S)).re ≤
      d - debt ξ (trace E).re d/(trace R).re := by
  have aux {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosSemidef)
      (hBE : B = E + extensionMatrix A S * principal B S * (extensionMatrix A S)ᴴ) :
      0 < (trace B).re := by
    have hb : (B-E).PosSemidef := by
      rw [sub_eq_iff_eq_add'.mpr hBE]
      exact (show (principal B S).PosSemidef from hB.submatrix _).mul_mul_conjTranspose_same _
    have hh := re_trace_nonneg hb
    rw [trace_sub,Complex.sub_re] at hh
    linarith
  induction d generalizing R J with
  | zero =>
    have h0 : principal (occupationMean 0 R J) S = 0 := by ext; simp [principal,occupationMean]
    simp [h0,debt]
  | succ d ih =>
    have hdebt : 0 ≤ debt ξ (trace E).re d := by
      have hle : (d:ℝ) ≤ S.card := by
        exact_mod_cast (show d ≤ S.card by have := Finset.card_le_card hJ; omega)
      have hh : ξ * (d+1) ≤ 2*(trace E).re :=
        (mul_le_mul_of_nonneg_left (add_le_add hle le_rfl) hξ).trans hc
      unfold debt
      linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) d)]
    have hs := sum_completionStepProb (orderWeight_pos hR hP hd)
    have h1 := trace_active hR h hz ht (aux hR h) ξ
    rw [occupationMean_succ (orderWeight_pos hR hP hd)]
    let W := meanWeight A S ξ
    let Y := ∑ i ∈ J,
      (completionStepProb d R J i : ℂ) • occupationMean d (pivotStep R i) (J.erase i)
    change (trace (W * (principal (occupationStep R J) S + principal Y S))).re ≤ _
    have hw : (trace (W * principal Y S)).re ≤ d - debt ξ (trace E).re d/(trace R).re := by
      unfold Y
      rw [trace_principal_weighted]
      refine le_trans (b := ∑ i ∈ J, completionStepProb d R J i *
          (d - debt ξ (trace E).re d/(trace R).re)) ?_ (by rw [← Finset.sum_mul,hs,one_mul])
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_
        (completionStepProb_nonneg hR d J i)
      have hii : R i i ≠ 0 := (hP.diag_pos (i := ⟨i,hi⟩)).ne'
      have hR' := pivotStep_posSemidef hR i
      have h' := pivot_decomp (extension_rows hp) he hR h (hJ hi)
      have hle := re_trace_nonneg (sub_pivotStep_posSemidef hR i)
      rw [trace_sub,Complex.sub_re,sub_nonneg] at hle
      obtain ⟨hnew,tnew⟩ := principal_invariant (hJ hi) hii hinv ht
      refine le_trans ?_ (sub_le_sub le_rfl (div_le_div_of_nonneg_left hdebt (aux hR' h') hle))
      refine ih hR' h' ((Finset.erase_subset i J).trans hJ) (principal_child_posDef hR hP hi)
        ?_ (by rw [Finset.card_erase_of_mem hi, hd]; rfl) hnew tnew
      intro a ha hdel b
      by_cases hai : a = i
      · subst a
        simp [pivotStep, vecMulVec_apply, hii]
      have hn : a ∉ J := fun hmem => hdel (Finset.mem_erase.mpr ⟨hai,hmem⟩)
      simp [pivotStep, vecMulVec_apply, hz a ha hn]
    unfold W at hw ⊢
    rw [Matrix.mul_add,trace_add,Complex.add_re,h1]
    refine le_trans (add_le_add le_rfl hw) (le_of_eq ?_)
    unfold debt
    push_cast
    ring

theorem root (hA : A.PosSemidef) (hp : (principal A S).PosDef) (hξ : 0 < ξ)
    (hc : ξ * (S.card+1) = 2*(trace (setResidual A S)).re) :
    (trace (meanWeight A S ξ * principal (rootMean A S) S)).re ≤ S.card := by
  have ht : 0 < (trace (setResidual A S)).re := by
    have hu : 0 < ξ * (S.card+1) := by positivity
    linarith
  have h0 := cost_rec hp (terminal_columns_zero hA.1 hp) hξ.le hc.le ht hA
    (terminal_decomp hA.1 hp) (Finset.Subset.refl _) hp (fun _ hi hn => (hn hi).elim)
    rfl (by rw [pd_mul_inv hp,Matrix.one_mul])
    (by rw [pd_inv_mul hp,trace_one,Fintype.card_coe])
  have hd : debt ξ (trace (setResidual A S)).re S.card = 0 := by
    unfold debt
    linarith only [congrArg (fun x : ℝ => S.card*x) hc]
  rwa [hd,zero_div,sub_zero] at h0
end
end RPC.Charge
