module

public import P10.ZeroProjection
public import P10.GameCompact

@[expose] public section

/-! Trace-norm duality for general Hermitian contractions and positive
homogeneity on the existing conventional singular-value definition. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem psd_trace (A : Matrix I I ℂ) (ha : A.PosSemidef) : 0 ≤ A.trace.re :=
  (Complex.le_def.mp ha.trace_nonneg).1

omit [DecidableEq I] in
theorem psd_cross {Q : Matrix I I ℂ} (hq : Q.PosSemidef) (U V : Matrix I I ℂ) :
    2 * (Vᴴ*Q*U).trace.re ≤ (Uᴴ*Q*U).trace.re + (Vᴴ*Q*V).trace.re := by
  have h := psd_trace _ (hq.conjTranspose_mul_mul_same (U-V))
  have he : (Uᴴ*Q*V).trace.re = (Vᴴ*Q*U).trace.re := by
    have ht : (Vᴴ*Q*U)ᴴ = Uᴴ*Q*V := by
      rw [conjTranspose_mul,conjTranspose_mul,hq.isHermitian.eq,conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [←ht,Matrix.trace_conjTranspose,Complex.star_def,Complex.conj_re]
  rw [conjTranspose_sub,sub_mul,sub_mul,mul_sub,mul_sub] at h
  simp only [Matrix.trace_sub,Complex.sub_re,he] at h
  linarith

theorem dual (X A : Matrix I I ℂ) (h₁ : (1-X).PosSemidef) (h₂ : (1+X).PosSemidef) :
    (X*A).trace.re ≤ traceNorm A := by
  obtain ⟨U,V,hA,hcost⟩ := factors A
  have hp := psd_cross h₂ U V
  have hn := psd_cross h₁ U (-V)
  rw [←hcost,energyCost,hA,←Matrix.mul_assoc,Matrix.trace_mul_comm,←Matrix.mul_assoc]
  simp only [conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,mul_sub,mul_add,
    Matrix.mul_one,sub_mul,add_mul,Matrix.trace_neg,Matrix.trace_sub,Matrix.trace_add,
    Complex.neg_re,Complex.sub_re,Complex.add_re] at hp hn
  linarith

theorem trace_smul {a : ℝ} (ha : 0 ≤ a) (A : Matrix I I ℂ) :
    traceNorm (a • A) = a * traceNorm A := by
  apply le_antisymm
  · obtain ⟨Y,V,he,hb⟩ := Game.trace_exposes (a • A)
    rw [←he,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hb A) ha
  · obtain ⟨Y,V,he,hb⟩ := Game.trace_exposes A
    have h := hb (a • A)
    rwa [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,he] at h

omit [DecidableEq I] in
theorem proj_psd (X : Matrix I I ℂ) (hh : X.IsHermitian) (hp : X*X=X) : X.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self X
  rwa [hh.eq,hp] at h

theorem comp_proj (X : Matrix I I ℂ) (hh : X.IsHermitian) (hp : X*X=X) :
    (1-X).IsHermitian ∧ (1-X)*(1-X) = 1-X := by
  exact ⟨by rw [IsHermitian,conjTranspose_sub,conjTranspose_one,hh.eq],
    by rw [sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero]⟩

theorem trace_I : (1 : Matrix I I ℂ).trace.re = Fintype.card I := by
  simp [Matrix.trace_one]

end P10.Two
#print axioms P10.Two.dual
#print axioms P10.Two.trace_smul
