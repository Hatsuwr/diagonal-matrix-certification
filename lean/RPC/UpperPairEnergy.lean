module

public import RPC.UpperMatrixEnergy
public import RPC.UpperSampling

@[expose] public section

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace UpperResidual

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem uniform_entry_normSq_le (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (d : ℝ) (hdpos : 0 < d) (hd : ∀ i, A i i = (d : ℂ)) (i j : I) :
    Complex.normSq (A i j) ≤ d^2 := by
  let f : Fin 2 → I := ![i,j]
  let z := A i j
  let x : Fin 2 → ℂ := ![z,-(d : ℂ)]
  have hc : A j i = star z := (hA.isHermitian.apply j i).symm
  have h := (Complex.le_def.mp ((hA.submatrix f).dotProduct_mulVec_nonneg x)).1
  change 0 ≤ (star x ⬝ᵥ (A.submatrix f f).mulVec x).re at h
  have hx : (star x ⬝ᵥ (A.submatrix f f).mulVec x).re =
      d * (d^2-Complex.normSq z) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
      f, x, hc, hd, ← show A i j = z by rfl, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]; ring
  rw [hx] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hdpos)

theorem energy_hitPairs (A : Matrix I I ℂ) :
    (∑ i, ∑ j, if i = j then 0 else Complex.normSq (A i j)) =
      ∑ ij ∈ UpperSampling.hitPairs A, Complex.normSq (A ij.1 ij.2) := by
  classical
  rw [← Finset.sum_product', Finset.univ_product_univ]
  unfold UpperSampling.hitPairs
  rw [Finset.sum_filter]
  apply Finset.sum_congr (by simp)
  intro ij _
  rcases ij with ⟨i,j⟩
  by_cases hij : i=j
  · simp [hij]
  by_cases h : A i j=0 <;> simp [hij,h]

end UpperResidual
