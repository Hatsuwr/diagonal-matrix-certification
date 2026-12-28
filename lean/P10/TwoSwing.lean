module

public import P10.TwoEqualize

@[expose] public section

/-! Exact algebra for the off-diagonal Hermitian block. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

def swing (z : ℂ) : Block := !![0,z;star z,0]

theorem swing_add (z w : ℂ) : swing (z+w) = swing z + swing w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swing]

theorem swing_sub (z w : ℂ) : swing (z-w) = swing z - swing w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swing]

theorem swing_smul (t : ℝ) (z : ℂ) : swing (t • z) = t • swing z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swing]

theorem swing_zero : swing 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swing]

theorem swing_trace (z : ℂ) : (swing z).trace = 0 := by
  simp [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,swing]

theorem swing_herm (z : ℂ) : (swing z).IsHermitian := by
  rw [IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swing,Matrix.conjTranspose_apply]

theorem unit_factor (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ z = ‖z‖ • u := by
  by_cases h : z = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  have hz := norm_pos_iff.mpr h
  refine ⟨‖z‖⁻¹ • z,?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hz,inv_mul_cancel₀ hz.ne']
  · rw [smul_smul,mul_inv_cancel₀ hz.ne',one_smul]

theorem swing_square {z : ℂ} (hz : ‖z‖=1) : swing z * swing z = 1 := by
  have h : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    norm_num
  have h' : star z * z = 1 := by rwa [mul_comm]
  rw [Complex.star_def] at h h'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swing,Matrix.mul_apply,Fin.sum_univ_two,h,h']

theorem unit_swing {z : ℂ} (hz : ‖z‖ = 1) :
    (1 : Block) + swing z = vecMulVec ![z,1] (star ![z,1]) := by
  have h : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    norm_num
  rw [Complex.star_def] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swing,vecMulVec,h]

theorem swing_psd {z : ℂ} (hz : ‖z‖ ≤ 1) : ((1 : Block)+swing z).PosSemidef := by
  obtain ⟨u,hu,he⟩ := unit_factor z
  have hp : ((1 : Block)+swing u).PosSemidef := by
    rw [unit_swing hu]
    exact posSemidef_vecMulVec_self_star _
  have h : ((1-‖z‖) • (1 : Block) + ‖z‖ • ((1 : Block)+swing u)).PosSemidef :=
    (PosSemidef.one.smul (sub_nonneg.mpr hz)).add (hp.smul (norm_nonneg z))
  rw [smul_add,←add_assoc,←add_smul,sub_add_cancel,one_smul,←swing_smul,←he] at h
  exact h

theorem swing_compl {z : ℂ} (hz : ‖z‖ ≤ 1) : ((1 : Block)-swing z).PosSemidef := by
  have h := swing_psd (z := 0-z) (by simpa using hz)
  rwa [swing_sub,swing_zero,zero_sub,←sub_eq_add_neg] at h

theorem swing_sign (z w : ℂ) : ∃ S : Block, (1-S).PosSemidef ∧ (1+S).PosSemidef ∧
    (S*(swing z-swing w)).trace.re = 2 * ‖z-w‖ := by
  obtain ⟨u,hu,he⟩ := unit_factor (z-w)
  refine ⟨swing u,swing_compl hu.le,swing_psd hu.le,?_⟩
  rw [←swing_sub]
  conv_lhs => rw [he,swing_smul,Matrix.mul_smul,swing_square hu,Matrix.trace_smul,
    Complex.smul_re,smul_eq_mul,trace_I]
  simp [Pair,mul_comm]

end P10.Two
#print axioms P10.Two.unit_swing
#print axioms P10.Two.swing_sign
