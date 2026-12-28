module
public import RPC.TailRatio
@[expose] public section
/-! Best subset bound, for matrices of rank greater than the selected cardinality. -/
namespace RPC
open Matrix Finset Proof Real
open scoped ComplexOrder
noncomputable section
variable {n r k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

lemma cost_one (hA : A.PosSemidef) :
    pathCost (fun _ => 1) 1 A = (trace A).re := by
  by_cases h : A = 0
  · simp [h,pathCost]
  simp only [pathCost,mul_one,sum_weight_eq_one hA h]

lemma minor_trace (hA : A.PosSemidef) (hk : k < n) :
    minorMean (fun X => (trace X).re) k A = (k+1:ℝ)*esymmEigenvalues A hA.1 (k+1) := by
  have hw := volume_product hA k 1 hk
  have he : minorMean (pathCost (fun _ => 1) 1) k A =
      minorMean (fun X => (trace X).re) k A := by
    unfold minorMean
    refine Finset.sum_congr rfl (fun S _ => ?_)
    by_cases hd : (principal A S).det = 0
    · simp [hd]
    have hp : (principal A S).PosDef := (hA.submatrix _).posDef_iff_det_ne_zero.mpr hd
    rw [cost_one (setResidual_posSemidef hA hp)]
  rw [he,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at hw
  apply mul_left_cancel₀ (by positivity : (k.factorial:ℝ) ≠ 0)
  rw [hw]
  ring

theorem best_set (hA : A.PosSemidef) (hr : r ≤ k) (hk : k < A.rank) :
    ∃ S : Finset (Fin n), S.card=k ∧ (principal A S).PosDef ∧
    ((n:ℝ)-r)*(k+1-(r:ℝ))*(trace (setResidual A S)).re ≤
      ((n:ℝ)-k)*(k+1:ℝ)*tailEigenvalueSum A hA.1 r := by
  let τ := tailEigenvalueSum A hA.1 r
  let b := ((n:ℝ)-k)*(k+1:ℝ)*τ
  let d := ((n:ℝ)-r)*(k+1-(r:ℝ))
  have hn := hk.trans_le (rank_le_width A)
  have hsum : d * minorMean (fun X => (trace X).re) k A ≤ b * esymmEigenvalues A hA.1 k := by
    rw [minor_trace hA hn]
    have hc := finite_tail hA.eigenvalues_nonneg (headIndices n r)ᶜ k
    rw [card_compl,Fintype.card_fin,card_headIndices (hr.trans hn.le),Nat.cast_sub (hr.trans hn.le),
        ← tail_eq_sum_compl] at hc
    have ht := mul_le_mul_of_nonneg_left hc (show 0 ≤ (k+1:ℝ) by positivity)
    unfold d b τ esymmEigenvalues
    unfold elem at ht
    linarith
  let w := fun S => (principal A S).det.re
  let T := (univ : Finset (Fin n)).powersetCard k
  have hw : ∀ S, 0 ≤ w S := fun S =>
    (Complex.le_def.mp (show (principal A S).PosSemidef from hA.submatrix _).det_nonneg).1
  have hs : 0 < ∑ S ∈ T, w S := by
    unfold T w
    rw [sum_principal_eq_esymm hA.1 hn.le]
    exact esymmEigenvalues_pos hA hk.le
  have hpos : ∃ S ∈ T, 0 < w S := by
    by_contra! hnone
    exact (not_lt.mpr (Finset.sum_nonpos hnone)) hs
  obtain ⟨S,hS,hwS⟩ := hpos
  by_contra! bad
  have strict (U : Finset (Fin n)) (hU : U ∈ T) (hpos : 0 < w U) :
      b*w U < d*(w U*(trace (setResidual A U)).re) := by
    have hdet : (principal A U).det ≠ 0 := by
      intro h
      simp [w,h] at hpos
    have hp : (principal A U).PosDef := (hA.submatrix _).posDef_iff_det_ne_zero.mpr hdet
    have h : b < d*(trace (setResidual A U)).re := bad U (mem_powersetCard.mp hU).2 hp
    exact (mul_lt_mul_of_pos_right h hpos).trans_eq (by ring)
  rw [minorMean, ← sum_principal_eq_esymm hA.1 hn.le,Finset.mul_sum,Finset.mul_sum] at hsum
  refine (not_lt.mpr hsum) (Finset.sum_lt_sum ?_ ⟨S,hS,strict S hS hwS⟩)
  intro U hU
  rcases (hw U).eq_or_lt with hh | hh
  · unfold w at hh
    simp [← hh]
  exact (strict U hU hh).le

lemma degree_step (hA : A.PosSemidef) (hr : r ≤ k) (hk : k < n) :
    (k+1-(r:ℝ))*esymmEigenvalues A hA.1 (k+1) ≤
      esymmEigenvalues A hA.1 k * tailEigenvalueSum A hA.1 r := by
  have h := finite_tail hA.eigenvalues_nonneg (headIndices n r)ᶜ k
  have hrn : (r:ℝ) < n := by exact_mod_cast hr.trans_lt hk
  rw [card_compl,Fintype.card_fin,card_headIndices (hr.trans hk.le),Nat.cast_sub (hr.trans hk.le),
      ← tail_eq_sum_compl] at h
  have hh : 0 ≤ esymmEigenvalues A hA.1 k := sum_nonneg fun _ _ =>
    prod_nonneg fun i _ => hA.eigenvalues_nonneg i
  have ht := mul_le_mul_of_nonneg_right
    (sub_le_sub_left (show (r:ℝ) ≤ k by exact_mod_cast hr) (n:ℝ))
      (mul_nonneg hh (tailEigenvalueSum_nonneg hA r))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hrn)
  unfold esymmEigenvalues at *
  unfold elem at h
  linarith

theorem factorial_tail (hA : A.PosSemidef) (r m : ℕ) (hn : r+m ≤ n) :
    (m.factorial:ℝ)*esymmEigenvalues A hA.1 (r+m) ≤
      esymmEigenvalues A hA.1 r * (tailEigenvalueSum A hA.1 r)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := degree_step hA (show r ≤ r+m by omega) (by omega)
    rw [Nat.cast_add,show (r:ℝ)+m+1-r=m+1 by ring] at h
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,Nat.add_succ]
    have ht := mul_le_mul_of_nonneg_right (ih (by omega)) (tailEigenvalueSum_nonneg hA r)
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) m.factorial)]

/-- Unnormalized version of the volume comparison (2), without division by e_r. -/
theorem volume_bound (hA : A.PosSemidef) (r m : ℕ) (hn : r+m ≤ n) :
    minorMean (pathCost (fun _ => 1) m) r A ≤
      ((r+m).choose r:ℝ)*esymmEigenvalues A hA.1 r*(tailEigenvalueSum A hA.1 r)^m := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (r.factorial:ℝ))
  rw [volume_product hA r m hn]
  have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ r+m by omega)
  rw [Nat.add_sub_cancel_left] at h
  rw [← h,Nat.cast_mul,Nat.cast_mul]
  have ht := mul_le_mul_of_nonneg_left (factorial_tail hA r m hn)
    (by positivity : 0 ≤ (r.factorial:ℝ)*((r+m).choose r))
  linarith

end
end RPC
