module

public import P10.ZeroReal

@[expose] public section

/-! Residual masks have a real infinite witness family. A fixed
rank-capped output can succeed at most once. The proof uses one strictly
improving projector and linearity, including at tied reference weights. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge
open scoped ComplexOrder
namespace P10.Zero
variable {I : Type} [Fintype I] [DecidableEq I]

def stepSize (m : ℕ) : ℝ := ((m:ℝ)+2)⁻¹

theorem step_range (m : ℕ) : 0 < stepSize m ∧ stepSize m < 1 := by
  have h : 1 < (m:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact ⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ h⟩

theorem step_inj : Function.Injective stepSize := by
  intro m l h
  rw [stepSize,stepSize,_root_.inv_inj,add_left_inj] at h
  exact Nat.cast_injective (R := ℝ) h

def blend (d : I → ℝ) (A : Matrix I I ℂ) (s : ℝ) :=
  (↑(1-s) : ℂ) • A + (s : ℂ) • diagR d

variable {d : I → ℝ} {T : Finset I} {c : ℝ} {A B Q : Matrix I I ℂ} {H : Mask I}

theorem blend_data (h : Top d T c) (hA : Input d A) (hre : IsReal A) (hs : Within A H)
    (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    Input d (blend d A s) ∧ IsReal (blend d A s) ∧ Within (blend d A s) H := by
  have hp := (hA.psd.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hs₁))).add
    ((reference h).psd.smul (Complex.zero_le_real.mpr hs₀))
  refine ⟨⟨hp,?_⟩,?_,?_⟩
  · intro i
    simp only [blend,Matrix.add_apply,Matrix.smul_apply,hA.diag,diagR,
      Matrix.diagonal_apply_eq,smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  · intro i j
    simp only [blend,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.add_im,
      Complex.mul_im,hre i j,reference_real d i j,Complex.ofReal_im,zero_mul,mul_zero,zero_add]
  · intro i j hij hn
    apply hs i j hij
    intro h₀
    exact hn (by simp [blend,diagR,hij,h₀])

theorem blend_score (d : I → ℝ) (A Q : Matrix I I ℂ) (s : ℝ) :
    (Q*blend d A s).trace.re = (1-s)*(Q*A).trace.re + s*(Q*diagR d).trace.re := by
  rw [blend,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_smul,Complex.add_re]
  simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem Proj.score_nonneg (h : Top d T c) {r : ℕ} (hq : Proj r Q) :
    0 ≤ (Q*diagR d).trace.re := by
  rw [trace_diag,Capture.diagMass]
  exact sum_nonneg fun i _ => mul_nonneg (h.nn i) (Capture.qinterval Q hq.herm hq.idem i).1

theorem success_dominates (hA : A.PosSemidef) {r : ℕ} (hq : Proj r Q)
    (hb : Q*B=B) (hs : Success r A B) {P : Matrix I I ℂ} (hp : Proj r P) :
    (P*A).trace.re ≤ (Q*A).trace.re := by
  have he := (success_structure A B Q hA hq hb hs).2.2.2.2
  exact (sub_le_sub_iff_left _).mp (he.le.trans (upper_by_projector A P hA hp))

/-- If the output succeeds at two distinct affine parameters, its
projected score must be constant along the line, hence bounded by the
reference optimum. -/
theorem blend_replay (h : Top d T c) (A : Matrix I I ℂ) (hq : Proj T.card Q)
    {s t : ℝ} (he : Q*blend d A s = Q*blend d A t)
    (hgain : gamma d T < (Q*blend d A s).trace.re) : s = t := by
  have heq := congrArg (fun M : Matrix I I ℂ => M.trace.re) he
  change (Q*blend d A s).trace.re = (Q*blend d A t).trace.re at heq
  rw [blend_score,blend_score] at heq
  have hm : (s-t)*((Q*diagR d).trace.re-(Q*A).trace.re) = 0 := by linarith
  rcases mul_eq_zero.mp hm with hst | hforce
  · exact sub_eq_zero.mp hst
  rw [blend_score,← sub_eq_zero.mp hforce] at hgain
  linarith [ref_upper h hq]

theorem blend_hard (h : Top d T c) (hA : Input d A) (hre : IsReal A) (hs : Within A H)
    {P : Matrix I I ℂ} (hp : Proj T.card P) (hg : gamma d T < (P*A).trace.re) :
    Hard d T H := by
  let g := (P*A).trace.re
  let δ := (g-gamma d T)/(g+1)
  have hγ : 0 ≤ gamma d T := sum_nonneg fun i _ => h.nn i
  have hg' : gamma d T < g := hg
  have hg0 : 0 < g := hγ.trans_lt hg'
  have hp0 : 0 < g+1 := by linarith
  have hd : 0 < δ := div_pos (sub_pos.mpr hg') hp0
  have hd1 : δ < 1 := (div_lt_one hp0).mpr (by linarith)
  let s := fun m => δ * stepSize m
  have hr (m : ℕ) : 0 ≤ s m ∧ s m ≤ δ :=
    ⟨(mul_pos hd (step_range m).1).le,mul_le_of_le_one_right hd.le (step_range m).2.le⟩
  let F := fun m => blend d A (s m)
  have hf (m : ℕ) : Input d (F m) ∧ IsReal (F m) ∧ Within (F m) H :=
    blend_data h hA hre hs _ (hr m).1 ((hr m).2.trans hd1.le)
  have hgain (m : ℕ) : gamma d T < (P*F m).trace.re := by
    have hdg : δ*(g+1) = g-gamma d T := div_mul_cancel₀ _ hp0.ne'
    have hsmall := mul_le_mul_of_nonneg_right (hr m).2 hg0.le
    have hterm := mul_nonneg (hr m).1 (hp.score_nonneg h)
    rw [show F m = blend d A (s m) by rfl,blend_score]
    change gamma d T < (1-s m)*g + _
    linarith
  refine ⟨F,hf,?_⟩
  intro B hB m l hm hl
  obtain ⟨Q,hq,hb⟩ := range_exists B hB
  have h₁ := (success_structure _ _ _ (hf m).1.psd hq hb hm).1
  have h₂ := (success_structure _ _ _ (hf l).1.psd hq hb hl).1
  have hwin := (hgain m).trans_le (success_dominates (hf m).1.psd hq hb hm hp)
  have he := blend_replay h A hq (s := s m) (t := s l) (h₁.trans h₂.symm) hwin
  exact step_inj (mul_left_cancel₀ hd.ne' he)

theorem residual_hard (h : Top d T c) (hh : ResidualHit d T c H) : Hard d T H := by
  obtain ⟨A,hA,hre,_,hs,x,hz,hx⟩ := real_residual hh
  obtain ⟨P,hp,hgain⟩ := high_replacement h hA hz hx
  exact blend_hard h hA hre hs hp hgain

end P10.Zero
#print axioms P10.Zero.blend_hard
#print axioms P10.Zero.residual_hard
