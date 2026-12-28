module

public import P10.TwoPoint
public import P10.ZeroModel

@[expose] public section

/-! Coordinate planes and trace-one pair inputs. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}

def plane (i j : I) : Matrix I Pair ℂ :=
  Matrix.of fun a b => if a = ![i,j] b then 1 else 0

theorem plane_iso (hij : i ≠ j) : (plane i j)ᴴ * plane i j = 1 := by
  ext a b
  rw [Matrix.mul_apply,Finset.sum_eq_single (![i,j] b)]
  · fin_cases a <;> fin_cases b <;>
      simp [plane,Matrix.conjTranspose_apply,hij,hij.symm]
  · intro x _ hne
    simp [plane,hne]
  · simp

omit [Fintype I] in
theorem plane_raw (hij : i ≠ j) (z : ℂ) (a b : I) :
    raw (plane i j) z a b =
      if a=b then 1 else if a=i ∧ b=j then z else if a=j ∧ b=i then star z else 0 := by
  simp only [raw,Matrix.add_apply,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.conjTranspose_apply,plane,Matrix.of_apply,swing]
  by_cases ha : a=i <;> by_cases hb : a=j <;> by_cases hc : b=i <;> by_cases hd : b=j <;>
    by_cases he : a=b <;> subst_vars <;> simp_all

theorem raw_pos {J : Matrix I Pair ℂ} (hJ : Jᴴ*J = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (raw J z).PosSemidef := by
  have hh := (Matrix.posSemidef_self_mul_conjTranspose J).isHermitian
  have hp : J*Jᴴ*(J*Jᴴ) = J*Jᴴ := by
    rw [←Matrix.mul_assoc,Matrix.mul_assoc J Jᴴ J,hJ,Matrix.mul_one]
  obtain ⟨hc,hi⟩ := comp_proj _ hh hp
  have h := (proj_psd _ hc hi).add ((swing_psd hz).mul_mul_conjTranspose_same J)
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,←add_assoc,sub_add_cancel] at h
  exact h

theorem raw_trace {J : Matrix I Pair ℂ} (hJ : Jᴴ*J = 1) (z : ℂ) :
    (raw J z).trace.re = Fintype.card I := by
  rw [raw,Matrix.trace_add,Matrix.trace_mul_cycle,hJ,Matrix.one_mul,swing_trace,add_zero,trace_I]

def level (I : Type) [Fintype I] : ℝ := (Fintype.card I : ℝ)⁻¹
def uniform (I : Type) [Fintype I] := fun _ : I => level I
def pair (i j : I) (z : ℂ) := level I • raw (plane i j) z

omit [DecidableEq I] in
theorem level_pos (_hij : i ≠ j) : 0 < level I := by
  have h : Nonempty I := ⟨i⟩
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem pair_input (hij : i ≠ j) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Input (uniform I) (pair i j z) := by
  refine ⟨(raw_pos (plane_iso hij) hz).smul (level_pos hij).le,?_⟩
  intro a
  simp [pair,plane_raw hij,uniform]

theorem pair_real (hij : i ≠ j) {z : ℂ} (hz : z.im = 0) : IsReal (pair i j z) := by
  intro a b
  rw [pair,Matrix.smul_apply,Complex.smul_im,plane_raw hij]
  split_ifs <;> simp [hz]

theorem pair_zero (i j : I) : pair i j 0 = diagR (uniform I) := by
  ext a b
  by_cases h : a=b <;> simp [pair,raw,swing_zero,diagR,uniform,h]

theorem pair_value (hij : i ≠ j) (z : ℂ) :
    pair i j z i j = level I • z := by
  simp [pair,plane_raw hij,hij]

theorem pair_norm (hij : i ≠ j) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    traceNorm (pair i j z) = 1 := by
  have h : Nonempty I := ⟨i⟩
  rw [norm_psd _ (pair_input hij hz).psd,pair,Matrix.trace_smul,Complex.smul_re,
    smul_eq_mul,raw_trace (plane_iso hij),level,inv_mul_cancel₀]
  exact (Nat.cast_pos.mpr Fintype.card_pos).ne'

end P10.Two
#print axioms P10.Two.plane_raw
#print axioms P10.Two.pair_input
#print axioms P10.Two.pair_norm
