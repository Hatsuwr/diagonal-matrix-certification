module

public import RPC.UpperDetection

@[expose] public section

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace UpperResidual

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Exact support of the column detector. -/
noncomputable def activeCols (A : Matrix I I ℂ) : Finset I := by
  classical
  exact Finset.univ.filter (fun j => ∃ i, i ≠ j ∧ A i j ≠ 0)

/-- Ordered scalar detector under uniform matching diagonal. Diagonal
    probes never detect a difference. -/
noncomputable def hitPairs (A : Matrix I I ℂ) : Finset (I × I) := by
  classical
  exact Finset.univ.filter (fun ij => ij.1 ≠ ij.2 ∧ A ij.1 ij.2 ≠ 0)

theorem mem_activeCols {A : Matrix I I ℂ} {j : I} :
    j ∈ activeCols A ↔ ∃ i, i ≠ j ∧ A i j ≠ 0 := by
  classical
  simp [activeCols]

theorem mem_hitPairs {A : Matrix I I ℂ} {i j : I} :
    (i,j) ∈ hitPairs A ↔ i ≠ j ∧ A i j ≠ 0 := by
  classical
  simp [hitPairs]

/-- Balanced square factor also proves upper loss for Capture.nuclear,
    without using conventional trace-norm equivalence. -/
theorem nuclear_eq_trace_factor (X U : Matrix I I ℂ) (h : X = U * Uᴴ) :
    Capture.nuclear X = X.trace.re := by
  have htr : (Uᴴ * U).trace.re = X.trace.re := by
    rw [h, Matrix.trace_mul_comm]
  have hc : Capture.energyCost U U = X.trace.re := by
    unfold Capture.energyCost
    rw [htr]
    ring
  apply le_antisymm
  · rw [← hc]
    unfold Capture.nuclear
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro a ⟨P,Q,_,rfl⟩
      unfold Capture.energyCost
      exact div_nonneg (add_nonneg (Capture.nn P) (Capture.nn Q)) (by norm_num)
    · exact ⟨U,U,h,rfl⟩
  · have hd := Capture.dual X (0 : Matrix I I ℂ) 0 (by simp) (by simp) (by simp)
    simpa using hd

theorem nuclear_eq_trace_psd (X : Matrix I I ℂ) (hX : X.PosSemidef) :
    Capture.nuclear X = X.trace.re := by
  let h := hX.isHermitian
  let V : Matrix I I ℂ := h.eigenvectorUnitary
  let f := fun i : I => (Real.sqrt (h.eigenvalues i) : ℂ)
  let D : Matrix I I ℂ := Matrix.diagonal f
  let e := fun i : I => (h.eigenvalues i : ℂ)
  have hD : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D, f, Matrix.conjTranspose_apply]
    · simp [D, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hs (i : I) : f i * f i = e i := by
    have hreal : Real.sqrt (h.eigenvalues i) * Real.sqrt (h.eigenvalues i) =
        h.eigenvalues i := by nlinarith only [Real.sq_sqrt (hX.eigenvalues_nonneg i)]
    change (↑(Real.sqrt (h.eigenvalues i)) : ℂ) *
        (↑(Real.sqrt (h.eigenvalues i)) : ℂ) = (↑(h.eigenvalues i) : ℂ)
    simpa only [Complex.ofReal_mul] using congrArg Complex.ofReal hreal
  have hDD : D * D = Matrix.diagonal e := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext hs)
  have he : X = V * Matrix.diagonal e * Vᴴ := by
    simpa [V, e, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using h.spectral_theorem
  apply nuclear_eq_trace_factor X (V*D)
  calc
    X = V * Matrix.diagonal e * Vᴴ := he
    _ = V * (D*D) * Vᴴ := by rw [hDD]
    _ = (V*D) * (V*D)ᴴ := by
      simp only [Matrix.conjTranspose_mul, hD, Matrix.mul_assoc]

end UpperResidual
