module
public import RPC.Budgets
@[expose] public section
/-! The trace bound in Epperly, arXiv:2608.20633, Theorem 1.2.
We obtain the falling factorial by following pre-pivot traces and degree_step. -/
namespace RPC
open Matrix Real Proof Finset
open scoped ComplexOrder
noncomputable section
variable {n r i j m : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ} {M τ : ℝ}

lemma update_rank (A R : Matrix (Fin n) (Fin n) ℂ) (a : Fin n) :
    (A-pivotStep R a).rank ≤ (A-R).rank+1 := by
  have h (X Y : Matrix (Fin n) (Fin n) ℂ) : (X+Y).rank ≤ X.rank+Y.rank := by
    rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
      mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [← sub_add_sub_cancel A R (pivotStep R a)]
  apply (h _ _).trans
  apply Nat.add_le_add_left
  rw [pivotStep,sub_sub_cancel,← smul_vecMulVec]
  exact rank_vecMulVec_le _ _

lemma path_prefix (hA : A.PosSemidef) (hR : R.PosSemidef) (hAR : (A-R).PosSemidef)
    (hi : (A-R).rank ≤ i) (hj : i+j ≤ n) (hW : 0 < (1+M)*τ) (m : ℕ) :
    esymmEigenvalues A hA.1 (i+j) * (((1+M)*τ)^m * expectation (failure M τ) (j+m) R) ≤
      esymmEigenvalues A hA.1 i * pathCost (fun _ => 1) (j+m) R := by
  induction j generalizing R i with
  | zero =>
    rw [Nat.zero_add,Nat.add_zero,← expectation_scale _ _ _ hR]
    apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ =>
      prod_nonneg fun l _ => hA.eigenvalues_nonneg l)
    refine le_trans ?_ (terminal_bound hR m)
    refine expectation_mono hR (fun X hX _ => ?_) _
    rw [failure]
    split
    next h => rw [mul_one]; exact pow_le_pow_left₀ hW.le h.le _
    rw [mul_zero]
    exact pow_nonneg (re_trace_nonneg hX) _
  | succ j ih =>
    by_cases h0 : R = 0
    · subst R
      rw [failure_exhausted hR (by simp) hW.le]
      simp [Nat.succ_add,pathCost]
    have he : 0 ≤ esymmEigenvalues A hA.1 i := sum_nonneg fun _ _ =>
      prod_nonneg fun l _ => hA.eigenvalues_nonneg l
    have hdeg : esymmEigenvalues A hA.1 (i+1) ≤ esymmEigenvalues A hA.1 i * (trace R).re := by
      have hs := degree_step hA (le_refl i) (by omega)
      rw [show (i:ℝ)+1-i=1 by ring,one_mul] at hs
      exact hs.trans (mul_le_mul_of_nonneg_left (tail_le_remainder hA hR hAR hi) he)
    rw [Nat.succ_add,expectation.eq_2,ite_eq_right h0,pathCost,← mul_assoc
      (esymmEigenvalues A hA.1 i),Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    refine sum_le_sum (fun a _ => ?_)
    have ha := pivotStep_posSemidef hR a
    have hsub : (A-pivotStep R a).PosSemidef := by
      rw [← sub_add_sub_cancel A R]
      exact hAR.add (sub_pivotStep_posSemidef hR a)
    have hm := ih ha hsub ((update_rank A R a).trans (Nat.succ_le_succ hi)) (by omega)
    rw [show i+1+j=i+(j+1) by omega] at hm
    have h' := hm.trans (mul_le_mul_of_nonneg_right hdeg (cost_nonneg ha (j+m)))
    have hw := mul_le_mul_of_nonneg_left h'
      (div_nonneg (re_diag_nonneg hR a) (re_trace_nonneg hR))
    linarith only [hw]

theorem epperly_trace (hA : A.PosSemidef) (hr : r < A.rank) (hn : r+j ≤ n)
    (hM : 0 < M) :
    (1+M)^j * expectation (failure M (tailEigenvalueSum A hA.1 r)) (r+j) A ≤
      (r.factorial:ℝ)*((r+j).choose r:ℝ) := by
  have ht := tailEigenvalueSum_pos hA hr
  have he := esymmEigenvalues_pos hA hr.le
  have h := path_prefix (i:=0) (j:=r) hA hA (by rw [sub_self]; exact PosSemidef.zero)
    (by simp) (by omega) (mul_pos (by positivity : 0 < 1+M) ht) j
  rw [Nat.zero_add,mul_pow,path_add,path_minors hA,
      show esymmEigenvalues A hA.1 0 = 1 by simp [esymmEigenvalues],one_mul] at h
  have hb := h.trans (mul_le_mul_of_nonneg_left (volume_bound hA r j hn)
    (Nat.cast_nonneg (α:=ℝ) r.factorial))
  apply le_of_mul_le_mul_left _ (mul_pos he (pow_pos ht j))
  linarith only [hb]
end
end RPC
