module

public import RPC.UpperActiveSupport
public import RPC.UpperActualHits
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/- Candidate active-support adapter for the sorted spectrum.
   Does not attempt the stronger block-conditioned slot inequality. -/
open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace UpperIntegrated

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "n" => Fintype.card I

theorem centered_spectrum_support_le (A U : Matrix I I ℂ)
    (hA : A.IsHermitian) (e : I → ℝ) (d : ℝ)
    (huL : Uᴴ * U = 1) (huR : U * Uᴴ = 1)
    (he : A = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ)
    (hd : ∀ i, A i i = (d : ℂ)) :
    (Finset.univ.filter fun i => e i - d ≠ 0).card ≤
      (UpperSampling.activeColumns A).card := by
  classical
  let x : I → ℝ := fun i => e i - d
  let D : Matrix I I ℂ := Matrix.diagonal (fun i => (x i : ℂ))
  let D0 : Matrix I I ℂ := Matrix.diagonal (fun _ => (d : ℂ))
  let D1 : Matrix I I ℂ := Matrix.diagonal (fun i => (e i : ℂ))
  let C := UpperResidual.centered A (fun _ => d)
  have hD : D = D1 - D0 := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [D,D1,D0,x,Matrix.sub_apply]
    · simp [D,D1,D0,Matrix.sub_apply,Matrix.diagonal_apply_ne _ hij]
  have hcomm : U*D0 = D0*U := by
    ext i j
    simp [D0,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
  have hdiag : U*D0*Uᴴ = D0 := by
    rw [hcomm,Matrix.mul_assoc,huR,mul_one]
  have hC : C = U*D*Uᴴ := by
    change A-D0 = _
    rw [hD, Matrix.mul_sub, Matrix.sub_mul,hdiag]
    rw [he]
  have hback : D = Uᴴ*C*U := by
    symm
    rw [hC]
    calc
      _ = (Uᴴ*U)*D*(Uᴴ*U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [huL,one_mul,mul_one]
  have hrank : D.rank ≤ C.rank := by
    rw [hback]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  let Z : Finset I := Finset.univ.filter (fun i => x i ≠ 0)
  have hcount : D.rank = Z.card := by
    unfold D
    rw [Matrix.rank_diagonal]
    let E : {i : I // (x i : ℂ) ≠ 0} ≃ ↥Z := {
      toFun := fun i => ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        intro hzero
        exact i.property (by simp [hzero])⟩⟩
      invFun := fun i => ⟨i.val, by
        have hnz := (Finset.mem_filter.mp i.property).2
        exact_mod_cast hnz⟩
      left_inv := fun i => Subtype.ext rfl
      right_inv := fun i => Subtype.ext rfl }
    simpa only [Fintype.card_coe] using Fintype.card_congr E
  change Z.card ≤ _
  rw [← hcount]
  exact hrank.trans (UpperResidual.rank_centered_le_active A hA (fun _ => d) hd)

theorem centered_selected_support_bound (A U : Matrix I I ℂ) (hA : A.PosSemidef)
    (e : I → ℝ) (hn : 0 < n) (htr : A.trace.re = 1)
    (huL : Uᴴ * U = 1) (huR : U * Uᴴ = 1)
    (he : A = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ)
    (hd : ∀ i, A i i = (((n : ℝ)⁻¹ : ℝ) : ℂ)) (hen : ∀ i, 0 ≤ e i)
    (S : Finset I) (hpos : 0 < (∑ i ∈ S, e i) - (S.card : ℝ)/(n : ℝ)) :
    (∑ i ∈ S, e i) - (S.card : ℝ)/(n : ℝ) ≤
      (((UpperSampling.activeColumns A).card - 1 : ℕ) : ℝ)/(n : ℝ) := by
  classical
  let d : ℝ := (n : ℝ)⁻¹
  let x : I → ℝ := fun i => e i - d
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdpos : 0 ≤ d := by positivity
  have hsum : (∑ i,e i) = 1 := by
    calc
      _ = (Matrix.diagonal (fun i => (e i : ℂ))).trace.re := by
        rw [Matrix.trace,Complex.re_sum]
        simp [Matrix.diag_apply]
      _ = A.trace.re := by
        rw [he,Matrix.trace_mul_comm (U*Matrix.diagonal (fun i => (e i : ℂ))) Uᴴ,
          ← Matrix.mul_assoc,huL,one_mul]
      _ = 1 := htr
  have hxsum : (∑ i,x i) = 0 := by
    unfold x d
    rw [Finset.sum_sub_distrib,hsum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp; norm_num
  have hSx : (∑ i ∈ S,x i) = (∑ i ∈ S,e i) - (S.card : ℝ)/(n : ℝ) := by
    unfold x d
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
  have hxpos : 0 < ∑ i ∈ S,x i := by rwa [hSx]
  have hlow (i : I) : -d ≤ x i := by unfold x; linarith [hen i]
  have hcount := centered_spectrum_support_le A U hA.isHermitian e d huL huR he hd
  have hb := UpperResidual.excess_le_support_minus_one x S hdpos hlow hxsum hxpos
  rw [← hSx,div_eq_mul_inv]
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ hdpos
  exact_mod_cast Nat.sub_le_sub_right hcount 1

theorem sorted_active_support (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (hn : 0 < n) (htr : A.trace.re = 1)
    (hd : ∀ i, A i i = (((n : ℝ)⁻¹ : ℝ) : ℂ)) (r : ℕ)
    (hpos : 0 < 1-Capture.SpectralBridge.sortedTail r A -
      ((min r n : ℕ) : ℝ)/(n : ℝ)) :
    1-Capture.SpectralBridge.sortedTail r A - ((min r n : ℕ) : ℝ)/(n : ℝ) ≤
      (((UpperSampling.activeColumns A).card-1 : ℕ) : ℝ)/(n : ℝ) := by
  classical
  let h := hA.isHermitian
  let E : Fin n ≃ I := Fintype.equivOfCardEq (Fintype.card_fin n)
  let m := min r n
  let inc : Fin m ↪ I := (Fin.castLEEmb (min_le_right r n)).trans E.toEmbedding
  let S := (Finset.univ : Finset (Fin m)).map inc
  let e := h.eigenvalues
  have e_apply (i : I) : e i = h.eigenvalues₀ (E.symm i) := by rfl
  have hcard : S.card = m := by simp [S]
  let U : Matrix I I ℂ := h.eigenvectorUnitary
  have huL : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have huR : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have heig : A = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ := by
    simpa [U,e,Unitary.conjStarAlgAut_apply,Function.comp_def,
      Matrix.star_eq_conjTranspose] using h.spectral_theorem
  have htop : (∑ i ∈ S,e i) =
      ∑ j : Fin m,h.eigenvalues₀ (Fin.castLE (min_le_right r n) j) := by
    simp only [S,Finset.sum_map,e_apply]
    apply Finset.sum_congr rfl
    intro j _
    change h.eigenvalues₀ (E.symm (E (Fin.castLE (min_le_right r n) j))) = _
    rw [Equiv.symm_apply_apply]
  have hmass : 1-Capture.SpectralBridge.sortedTail r A = ∑ i ∈ S,e i := by
    rw [Capture.SpectralBridge.sortedTail,dite_eq_left h,Capture.SpectralBridge.sortedTailOf,htr,htop]
    ring
  have hp : 0 < (∑ i ∈ S,e i)-(S.card : ℝ)/(n : ℝ) := by
    rw [hcard,← hmass]
    exact hpos
  have hb := centered_selected_support_bound A U hA e hn htr huL huR heig hd
    (fun i => hA.eigenvalues_nonneg i) S hp
  rw [hcard,← hmass] at hb
  exact hb

end UpperIntegrated

#print axioms UpperIntegrated.centered_spectrum_support_le
#print axioms UpperIntegrated.sorted_active_support
