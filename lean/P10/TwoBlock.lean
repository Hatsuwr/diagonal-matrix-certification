module

public import P10.TwoDiameter

@[expose] public section

/-! The two-dimensional trace-norm estimate used by the upper orbit.
The proof decomposes a scalar diagonal plus an off-diagonal block into
a difference of positive matrices. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

variable {I : Type} [Fintype I] [DecidableEq I] {J : Matrix I Pair ℂ}
    {b a s E t : ℝ} {z u : ℂ}

theorem normalized {b : ℝ} (hz : ‖z‖ ≤ b) :
    ∃ v : ℂ, ‖v‖ ≤ 1 ∧ z = b • v := by
  rcases ((norm_nonneg _).trans hz).eq_or_lt with he | hb
  · rw [←he] at hz
    exact ⟨0,by simp,by simpa using norm_le_zero_iff.mp hz⟩
  · refine ⟨b⁻¹ • z,?_,?_⟩
    · rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hb]
      exact (inv_mul_le_iff₀ hb).mpr (by simpa using hz)
    · rw [smul_smul,mul_inv_cancel₀ hb.ne',one_smul]

theorem embedded_psd_norm (hJ : Jᴴ*J=1) (M : Block) (hM : M.PosSemidef) :
    traceNorm (J*M*Jᴴ) = M.trace.re := by
  rw [norm_psd _ (hM.mul_mul_conjTranspose_same J),Matrix.trace_mul_cycle,hJ,Matrix.one_mul]

theorem block_norm (hJ : Jᴴ*J=1) (ha : |a| ≤ b) (hz : ‖z‖ ≤ b) :
    traceNorm (J*(a • (1 : Block)+swing z)*Jᴴ) ≤ 2*b := by
  obtain ⟨v,hv,he⟩ := normalized hz
  let p := (b+a)/2
  let m := (b-a)/2
  have hp : 0 ≤ p := by unfold p; linarith [(abs_le.mp ha).1]
  have hm : 0 ≤ m := by unfold m; linarith [(abs_le.mp ha).2]
  have ht : a • (1 : Block) + swing z =
      p • ((1 : Block)+swing v) - m • ((1 : Block)-swing v) := by
    rw [he,swing_smul,smul_add,smul_sub,show a=p-m by unfold p m; ring,
      show b=p+m by unfold p m; ring,sub_smul,add_smul]
    abel
  rw [ht,Matrix.mul_sub,Matrix.sub_mul,sub_eq_add_neg]
  refine (Game.trace_add _ _).trans ?_
  rw [Game.trace_neg,embedded_psd_norm hJ _ ((swing_psd hv).smul hp),
    embedded_psd_norm hJ _ ((swing_compl hv).smul hm),Matrix.trace_smul,
    Matrix.trace_smul,Matrix.trace_add,Matrix.trace_sub,swing_trace,add_zero,sub_zero,
    Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul,trace_I]
  norm_num [Pair]
  unfold p m
  linarith

theorem chord_sq (hz : ‖z‖=1) (hu : ‖u‖=1) (s : ℝ) :
    ‖z-(s/2) • u‖^2 = 1+(s/2)^2-s*(z*star u).re := by
  have hz' := Complex.normSq_eq_norm_sq z
  have hu' := Complex.normSq_eq_norm_sq u
  rw [hz,Complex.normSq_apply,one_pow] at hz'
  rw [hu,Complex.normSq_apply,one_pow] at hu'
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,Complex.star_def,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  calc
    _ = (z.re*z.re + z.im*z.im) + (s/2)^2 * (u.re*u.re + u.im*u.im) -
          s*(z.re*u.re-z.im*(-u.im)) := by ring
    _ = _ := by rw [hz',hu',mul_one]

theorem chord_le (hz : ‖z‖=1) (hu : ‖u‖=1) (hE : 0 ≤ E)
    (hs : 4+s^2-4*s*(z*star u).re ≤ E^2) : ‖z-(s/2) • u‖ ≤ E/2 := by
  have ht := chord_sq hz hu s
  nlinarith [norm_nonneg (z-(s/2) • u)]

end P10.Two
#print axioms P10.Two.block_norm
#print axioms P10.Two.chord_le
