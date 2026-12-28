module

public import RPC.UpperClean

@[expose] public section

open Matrix Finset
noncomputable section
namespace UpperResidual

variable {I : Type} [Fintype I] [DecidableEq I]

theorem cleanOutput_rank_le (d : I → ℝ) (S : Finset I) :
    (cleanOutput d S).rank ≤ S.card := by
  classical
  rw [cleanOutput, Matrix.rank_diagonal]
  let f : {i : I // (((if i ∈ S then d i else 0 : ℝ) : ℂ)) ≠ 0} → ↥S :=
    fun i => ⟨i.val, by
      by_contra h
      exact i.property (by simp [h])⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Subtype.ext (congrArg (fun z : ↥S => z.1) hij)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- The matrix gives actual ordered off-diagonal energy; the diagonalized
    spectrum is centered by its fixed constant diagonal. Both sides are real. -/
theorem offdiag_energy_eq_centered_spectrum
    (A U : Matrix I I ℂ) (hA : A.IsHermitian) (e : I → ℝ) (d : ℝ)
    (hu : Uᴴ * U = 1)
    (he : A = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ)
    (hd : ∀ i, A i i = (d : ℂ)) :
    (∑ i, ∑ j, if i = j then 0 else Complex.normSq (A i j)) =
      ∑ i, (e i - d)^2 := by
  let D : Matrix I I ℂ := Matrix.diagonal (fun i => (e i : ℂ))
  have trconj (B : Matrix I I ℂ) :
      (U*B*Uᴴ).trace.re = B.trace.re := by
    rw [Matrix.trace_mul_comm (U*B) Uᴴ, ← Matrix.mul_assoc, hu, one_mul]
  have hD : D*D = Matrix.diagonal (fun i => ((e i)^2 : ℂ)) := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    simp [pow_two]
  have hAsq : A*A = U*(D*D)*Uᴴ := by
    have h : A = U*D*Uᴴ := he
    rw [h]
    calc
      _ = U*(D*(Uᴴ*U)*D)*Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu, mul_one]
  have trD (f : I → ℝ) :
      (Matrix.diagonal (fun i => (f i : ℂ))).trace.re = ∑ i, f i := by
    rw [Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  have hsum : (∑ i,e i) = (Fintype.card I : ℝ)*d := by
    calc
      _ = D.trace.re := (trD e).symm
      _ = A.trace.re := by
        have h : A = U*D*Uᴴ := he
        rw [h, trconj]
      _ = _ := by rw [Matrix.trace, Complex.re_sum]; simp [Matrix.diag_apply, hd]
  have hsq : (A*A).trace.re = ∑ i, (e i)^2 := by
    rw [hAsq, trconj, hD]
    have hc : (fun i : I => (e i : ℂ)^2) =
        (fun i : I => (((e i)^2 : ℝ) : ℂ)) := by
      funext i
      simp only [pow_two, Complex.ofReal_mul]
    rw [hc]
    exact trD (fun i => (e i)^2)
  have hrow (i : I) :
      ((A*A) i i).re = d^2 + ∑ j, if i=j then 0 else Complex.normSq (A i j) := by
    rw [Matrix.mul_apply, Complex.re_sum]
    have hp (j : I) : (A i j*A j i).re = Complex.normSq (A i j) := by
      rw [← hA.apply j i, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hp]
    have hx : (∑ j, Complex.normSq (A i j)) =
        ∑ j, ((if i=j then d^2 else 0) + (if i=j then 0 else Complex.normSq (A i j))) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i=j
      · subst j; simp [hd, Complex.normSq_apply, pow_two]
      · simp [hij]
    rw [hx, Finset.sum_add_distrib]
    simp
  have hoff : (A*A).trace.re =
      (Fintype.card I : ℝ)*d^2 + ∑ i, ∑ j, if i=j then 0 else Complex.normSq (A i j) := by
    rw [Matrix.trace, Complex.re_sum]
    simp_rw [Matrix.diag_apply, hrow]
    rw [Finset.sum_add_distrib]
    simp
  have hcent : (∑ i, (e i-d)^2) =
      (∑ i,(e i)^2) - (Fintype.card I : ℝ)*d^2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hm : (∑ i, 2 * e i * d) = 2 * (∑ i, e i) * d := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hm, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hcent, ← hsq, hoff]
  ring

end UpperResidual
