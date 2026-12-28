module

public import P10.TwoEdges

@[expose] public section

/-! The only undetermined matrix entries on a missed schedule are the
two opposite orientations of its hidden pair. At most one such schedule
can miss a nonreference input. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two
open P10.Global UpperUnreadMatrix

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ} {i j : I}

omit [DecidableEq I] in
theorem entry_bound (hA : Input (uniform I) A) (i j : I) :
    ‖A i j‖ ≤ level I := by
  have h := Complex.re_le_re (hA.psd.submatrix ![i,j]).det_nonneg
  rw [Matrix.det_fin_two] at h
  simp only [submatrix_apply,Matrix.cons_val_zero,Matrix.cons_val_one,hA.diag,
    uniform] at h
  rw [← hA.psd.isHermitian.apply j i,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,←Complex.ofReal_mul,←Complex.ofReal_sub,
    Complex.ofReal_re,Complex.zero_re] at h
  have hp : 0 ≤ level I := by unfold level; positivity
  nlinarith

theorem unique_or_reference (hA : Input (uniform I) A) :
    A = diagR (uniform I) ∨ ∃ E : Edge I,
      ∀ F : Edge I, Miss (mask F) (unorderedHits A) → F=E := by
  by_cases ho : ∀ i j, i ≠ j → A i j = 0
  · left
    ext i j
    by_cases h : i = j
    · subst j
      simp [diagR,hA.diag]
    · simp [diagR,ho i j h,h]
  · right
    push Not at ho
    obtain ⟨i,j,hij,hne⟩ := ho
    refine ⟨⟨{i,j},mem_powersetCard.mpr ⟨subset_univ _,card_pair hij⟩⟩,fun F hm => ?_⟩
    exact Subtype.ext (only_omitted hm hij hne).symm

theorem completion (hA : Input (uniform I) A) {E : Edge I}
    (hm : Miss (mask E) (unorderedHits A)) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ (IsReal A → z.im = 0) ∧ A = pair (left E) (right E) z := by
  let i := left E
  let j := right E
  have hij : i ≠ j := edge_ne E
  let z := (level I)⁻¹ • A i j
  have hl := level_pos hij
  have hz : ‖z‖ ≤ 1 := by
    rw [show z=(level I)⁻¹ • A i j from rfl,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hl]
    exact (inv_mul_le_iff₀ hl).mpr (by simpa using entry_bound hA i j)
  have hi : A i j = level I • z := by
    unfold z
    rw [smul_smul,mul_inv_cancel₀ hl.ne',one_smul]
  refine ⟨z,hz,?_,?_⟩
  · intro hr
    simp [z,hr i j]
  · change A = pair i j z
    ext a b
    by_cases hab : a=b
    · subst b
      rw [hA.diag,(pair_input hij hz).diag]
    rw [pair,Matrix.smul_apply,plane_raw hij,ite_eq_right hab]
    split
    · obtain ⟨rfl,rfl⟩ := ‹a=i ∧ b=j›
      exact hi
    split
    · obtain ⟨rfl,rfl⟩ := ‹a=j ∧ b=i›
      rw [← hA.psd.isHermitian.apply,hi,star_smul,star_trivial]
    rw [smul_zero]
    by_contra hn
    have he : ({a,b} : Finset I) = {i,j} := (only_omitted hm hab hn).trans (edge_eq E)
    have ha : a=i ∨ a=j := by simpa using (show a ∈ ({i,j} : Finset I) by rw [←he]; simp)
    have hb : b=i ∨ b=j := by simpa using (show b ∈ ({i,j} : Finset I) by rw [←he]; simp)
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all

theorem real_sign {z : ℂ} (hr : z.im = 0) :
    (z = ‖z‖ • (1:ℂ)) ∨ (z = ‖z‖ • (-1:ℂ)) := by
  have hx : z = (z.re : ℂ) := Complex.ext rfl (by simp [hr])
  have he : ‖z‖ = |z.re| := by
    calc
      _ = ‖(z.re : ℂ)‖ := congrArg norm hx
      _ = _ := by simp
  rcases le_total 0 z.re with h|h
  · left
    rw [he,abs_of_nonneg h,Complex.real_smul,mul_one,hx.symm]
  · right
    rw [he,abs_of_nonpos h,Complex.real_smul,Complex.ofReal_neg]
    simpa using hx

end P10.Two
#print axioms P10.Two.completion
#print axioms P10.Two.unique_or_reference
#print axioms P10.Two.real_sign
