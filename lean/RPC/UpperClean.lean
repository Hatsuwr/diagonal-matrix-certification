module

public import RPC.UpperResidual

@[expose] public section

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace UpperResidual

variable {I : Type} [Fintype I] [DecidableEq I]

def cleanOutput (d : I → ℝ) (S : Finset I) : Matrix I I ℂ :=
  Matrix.diagonal fun i => ((if i ∈ S then d i else 0 : ℝ) : ℂ)

def keepFactor (S : Finset I) : I → ℂ := fun i => if i ∈ S then 0 else 1

def keepProjection (S : Finset I) : Matrix I I ℂ := Matrix.diagonal (keepFactor S)

omit [Fintype I] in
theorem keepProjection_h (S : Finset I) : (keepProjection S)ᴴ = keepProjection S := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S <;> simp [keepProjection, keepFactor, Matrix.conjTranspose_apply, hi]
  · simp [keepProjection, Matrix.conjTranspose_apply, hij, Ne.symm hij]

theorem clean_residual_compress (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (d : I → ℝ) (S : Finset I) (hd : ∀ i, A i i = (d i : ℂ))
    (hclean : ∀ j ∈ S, ∀ i, i ≠ j → A i j = 0) :
    A-cleanOutput d S = keepProjection S * A * (keepProjection S)ᴴ := by
  rw [keepProjection_h]
  have hrow (i : I) (hi : i ∈ S) (j : I) (hij : i ≠ j) : A i j = 0 := by
    rw [← hA.apply i j, hclean i hi j hij.symm, star_zero]
  ext i j
  rw [Matrix.sub_apply, keepProjection, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S <;> simp [cleanOutput, keepFactor, hd, hi]
  · rw [cleanOutput, Matrix.diagonal_apply_ne _ hij, sub_zero]
    by_cases hi : i ∈ S
    · simp [keepFactor, hi, hrow i hi j hij]
    by_cases hj : j ∈ S
    · simp [keepFactor, hi, hj, hclean j hj i hij]
    · simp [keepFactor, hi, hj]

theorem clean_residual_psd (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (d : I → ℝ) (S : Finset I) (hd : ∀ i, A i i = (d i : ℂ))
    (hclean : ∀ j ∈ S, ∀ i, i ≠ j → A i j = 0) :
    (A-cleanOutput d S).PosSemidef := by
  rw [clean_residual_compress A hA.isHermitian d S hd hclean]
  exact hA.mul_mul_conjTranspose_same (keepProjection S)

theorem cleanOutput_trace (d : I → ℝ) (S : Finset I) :
    (cleanOutput d S).trace.re = ∑ i ∈ S, d i := by
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, cleanOutput, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  rw [← Finset.sum_filter]
  simp

theorem clean_loss (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (d : I → ℝ) (S : Finset I) (hd : ∀ i, A i i = (d i : ℂ))
    (hclean : ∀ j ∈ S, ∀ i, i ≠ j → A i j = 0) :
    Capture.nuclear (A-cleanOutput d S) = A.trace.re - ∑ i ∈ S, d i := by
  rw [nuclear_eq_trace_psd _ (clean_residual_psd A hA d S hd hclean),
    Matrix.trace_sub, Complex.sub_re, cleanOutput_trace]

theorem clean_loss_uniform (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (S : Finset I) (htr : A.trace.re = 1)
    (hd : ∀ i, A i i = (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ))
    (hclean : ∀ j ∈ S, ∀ i, i ≠ j → A i j = 0) :
    Capture.nuclear (A-cleanOutput (fun _ => (Fintype.card I : ℝ)⁻¹) S) =
      1 - (S.card : ℝ) / Fintype.card I := by
  rw [clean_loss A hA _ S hd hclean, htr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end UpperResidual

#print axioms UpperResidual.clean_residual_compress
#print axioms UpperResidual.clean_loss
