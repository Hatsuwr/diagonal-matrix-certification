module

public import P10.ZeroDual

@[expose] public section

/-! The conventional matrix trace norm is subadditive and continuous.
The proof uses an actual exposing functional and the existing partial SVD. -/
noncomputable section
open Matrix Finset Capture Capture.TraceNormBridge P10.Zero Filter Topology
open scoped ComplexOrder
namespace P10.Game
variable {I : Type} [Fintype I] [DecidableEq I]

theorem trace_exposes (X : Matrix I I ℂ) :
    ∃ Y V : Matrix I I ℂ, (Yᴴ * X * V).trace.re = traceNorm X ∧
      ∀ A : Matrix I I ℂ, (Yᴴ * A * V).trace.re ≤ traceNorm A := by
  obtain ⟨Y,V,a,_,he,hy,hyp,hv,hv',hx⟩ := exists_partial_svd X
  refine ⟨Y,V,?_,?_⟩
  · have h : Yᴴ * X * V = diagR a := by
      calc
        _ = (Yᴴ*Y) * diagR a * (Vᴴ*V) := by rw [hx]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hy,hv,supportDiag_mul_sigma,Matrix.mul_one]
    rw [h,diagR_trace,he]
  · intro A
    obtain ⟨U,W,hA,hcost⟩ := factors A
    have h := Capture.cross (Yᴴ * U) (Vᴴ * W)
    have ht : Yᴴ * A * V = (Yᴴ * U) * (Vᴴ * W)ᴴ := by
      rw [hA,conjTranspose_mul,conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [ht,← hcost]
    refine h.trans ?_
    unfold energyCost
    rw [unitary_star_energy V W hv']
    exact div_le_div_of_nonneg_right (add_le_add_left (partial_star_contract Y U _ hy hyp) _)
      (by norm_num)

theorem trace_add (X Y : Matrix I I ℂ) :
    traceNorm (X+Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨U,V,he,h⟩ := trace_exposes (X+Y)
  rw [← he,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,Complex.add_re]
  exact add_le_add (h _) (h _)

theorem trace_neg (X : Matrix I I ℂ) : traceNorm (-X) = traceNorm X := by
  unfold traceNorm
  simp only [conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]

theorem trace_change (X Y : Matrix I I ℂ) :
    |traceNorm X - traceNorm Y| ≤ traceNorm (X-Y) := by
  have h₁ := trace_add (X-Y) Y
  have h₂ := trace_add (Y-X) X
  rw [sub_add_cancel] at h₁
  rw [sub_add_cancel,← neg_sub X Y,trace_neg] at h₂
  rw [abs_le]
  constructor <;> linarith

theorem trace_zero : traceNorm (0 : Matrix I I ℂ) = 0 := by
  rw [norm_psd _ PosSemidef.zero,Matrix.trace_zero,Complex.zero_re]

theorem tail_change (X Y : Matrix I I ℂ) (r : ℕ) :
    |conventionalRankTail r X - conventionalRankTail r Y| ≤ traceNorm (X-Y) := by
  have haux (A B : Matrix I I ℂ) :
      conventionalRankTail r A - traceNorm (A-B) ≤ conventionalRankTail r B := by
    apply le_csInf
    · exact ⟨traceNorm (B-0),0,by simp,rfl⟩
    rintro _ ⟨M,hm,rfl⟩
    have h := trace_add (A-B) (B-M)
    rw [sub_add_sub_cancel] at h
    linarith [tail_le_loss A M hm]
  have h := haux Y X
  rw [← neg_sub X Y,trace_neg] at h
  rw [abs_le]
  constructor <;> linarith [haux X Y]

def frob2 (X : Matrix I I ℂ) : ℝ := (Xᴴ * X).trace.re

omit [DecidableEq I] in
theorem frob2_sum (X : Matrix I I ℂ) : frob2 X = ∑ i, ∑ j, ‖X j i‖ ^ 2 := by
  simp [frob2,Matrix.trace,Matrix.mul_apply,Complex.re_sum,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]

theorem frob2_sigma (X : Matrix I I ℂ) :
    frob2 X = ∑ i, (posSemidef_conjTranspose_mul_self X).isHermitian.eigenvalues i := by
  unfold frob2
  rw [(posSemidef_conjTranspose_mul_self X).isHermitian.trace_eq_sum_eigenvalues]
  simp [Complex.re_sum]

theorem frob2_le (X : Matrix I I ℂ) : frob2 X ≤ traceNorm X ^ 2 := by
  let h := posSemidef_conjTranspose_mul_self X
  have he := Finset.sum_sq_le_sq_sum_of_nonneg (s := univ)
    (f := fun i => Real.sqrt (h.isHermitian.eigenvalues i)) (fun _ _ => Real.sqrt_nonneg _)
  simp_rw [Real.sq_sqrt (h.eigenvalues_nonneg _)] at he
  rw [frob2_sigma]
  exact he

theorem entry_le_norm (X : Matrix I I ℂ) (i j : I) : ‖X i j‖ ≤ traceNorm X := by
  have he : ‖X i j‖^2 ≤ frob2 X := by
    rw [frob2_sum]
    exact le_trans (single_le_sum (s:=univ) (f:=fun a => ‖X a j‖^2)
      (fun a _ => sq_nonneg _) (mem_univ i)) (single_le_sum (f:=fun i => ∑ j, ‖X j i‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j))
  exact le_of_sq_le_sq (he.trans (frob2_le X)) (norm_nn _)

theorem trace_frob (X : Matrix I I ℂ) :
    traceNorm X ≤ (Fintype.card I : ℝ) * Real.sqrt (frob2 X) := by
  let h := posSemidef_conjTranspose_mul_self X
  have he : ∀ i, h.isHermitian.eigenvalues i ≤ frob2 X := by
    intro i
    rw [frob2_sigma]
    exact single_le_sum (fun a _ => h.eigenvalues_nonneg a) (mem_univ i)
  refine (sum_le_sum (s:=univ) (fun i _ => Real.sqrt_le_sqrt (he i))).trans_eq ?_
  simp

omit [DecidableEq I] in
theorem frob2_cont : Continuous (frob2 (I:=I)) :=
  Complex.continuous_re.comp ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_trace)

theorem of_trace_bound {f : Matrix I I ℂ → ℝ}
    (h : ∀ A B, |f A - f B| ≤ traceNorm (A-B)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro X
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  let g := fun Y => (Fintype.card I : ℝ) * Real.sqrt (frob2 (Y-X))
  have hc : Continuous g :=
    continuous_const.mul (Real.continuous_sqrt.comp (frob2_cont.comp (continuous_id.sub continuous_const)))
  have h0 : g X = 0 := by simp [g,frob2]
  apply squeeze_zero (fun Y => dist_nonneg)
      (fun Y => (Real.dist_eq (f Y) (f X)).le.trans ((h Y X).trans (trace_frob _)))
  exact h0 ▸ (hc.tendsto X)

theorem trace_cont : Continuous (traceNorm (I:=I)) := of_trace_bound trace_change

theorem tail_cont (r : ℕ) : Continuous (conventionalRankTail (I:=I) r) :=
  of_trace_bound fun X Y => tail_change X Y r

#print axioms trace_cont
#print axioms tail_cont
end P10.Game
