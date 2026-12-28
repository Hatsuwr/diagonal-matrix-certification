module

public import RPC.UpperPairEnergy
public import RPC.UpperIntegrated
public import RPC.SpectralSorted

@[expose] public section

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace UpperIntegrated

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "n" => Fintype.card I

theorem activeColumns_agree (A : Matrix I I ℂ) :
    UpperResidual.activeCols A = UpperSampling.activeColumns A := by
  classical
  ext i
  simp [UpperResidual.activeCols, UpperSampling.activeColumns]

theorem matrix_hit_count (A U : Matrix I I ℂ) (hA : A.PosSemidef)
    (e : I → ℝ) (hn : 0 < n) (htr : A.trace.re = 1)
    (hu : Uᴴ * U = 1)
    (he : A = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ)
    (hd : ∀ i, A i i = (((n : ℝ)⁻¹ : ℝ) : ℂ))
    (S : Finset I) :
    (n : ℝ)^3 * ((∑ i ∈ S, e i) - (S.card : ℝ)/(n : ℝ))^2 ≤
      ((S.card : ℝ)*((n-S.card : ℕ) : ℝ)) * (UpperSampling.hitPairs A).card := by
  classical
  let T : Finset I := Finset.univ \ S
  let x : I → ℝ := fun i => e i - (n : ℝ)⁻¹
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdis : Disjoint S T := by
    exact Finset.disjoint_left.mpr (fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi)
  have hUnion : S ∪ T = Finset.univ := by
    ext i
    simp [T]
  have split (f : I → ℝ) :
      (∑ i ∈ S, f i) + (∑ i ∈ T, f i) = ∑ i, f i := by
    rw [← Finset.sum_union hdis, hUnion]
  have hcardNat : T.card + S.card = n := by
    simpa [T] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have hcardT : T.card = n-S.card := by omega
  have hcard : (S.card : ℝ) + T.card = n := by
    exact_mod_cast (show S.card + T.card = n by omega)
  have hsum : (∑ i,e i) = 1 := by
    calc
      _ = (Matrix.diagonal (fun i => (e i : ℂ))).trace.re := by
        rw [Matrix.trace, Complex.re_sum]
        simp [Matrix.diag_apply]
      _ = A.trace.re := by
        rw [he, Matrix.trace_mul_comm (U*Matrix.diagonal (fun i => (e i : ℂ))) Uᴴ,
          ← Matrix.mul_assoc, hu, one_mul]
      _ = 1 := htr
  have hxsum : (∑ i,x i) = 0 := by
    unfold x
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp; norm_num
  have ha : (∑ i ∈ S,x i) = -(∑ i ∈ T,x i) := by
    have hh := split x
    rw [hxsum] at hh
    linarith
  have henergy : (∑ i ∈ S, (x i)^2) + (∑ i ∈ T, (x i)^2) =
      ∑ ij ∈ UpperSampling.hitPairs A, Complex.normSq (A ij.1 ij.2) := by
    rw [split (fun i => (x i)^2), ← UpperResidual.energy_hitPairs A]
    exact (UpperResidual.offdiag_energy_eq_centered_spectrum A U hA.isHermitian
      e (n : ℝ)⁻¹ hu he hd).symm
  have hw (ij : I × I) (_ : ij ∈ UpperSampling.hitPairs A) :
      Complex.normSq (A ij.1 ij.2) ≤ (n : ℝ)⁻¹^2 :=
    UpperResidual.uniform_entry_normSq_le A hA (n : ℝ)⁻¹ (inv_pos.mpr hn') hd ij.1 ij.2
  have hh := UpperDetection.hit_count x S T (UpperSampling.hitPairs A)
      (fun ij => Complex.normSq (A ij.1 ij.2)) (n : ℝ) hn' hcard ha henergy hw
  have hSx : (∑ i ∈ S, x i) = (∑ i ∈ S,e i) - (S.card : ℝ)/(n : ℝ) := by
    unfold x
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hSx, hcardT] at hh
  exact hh

theorem sorted_hit_count (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (hn : 0 < n) (htr : A.trace.re = 1)
    (hd : ∀ i, A i i = (((n : ℝ)⁻¹ : ℝ) : ℂ))
    (r : ℕ) :
    (n : ℝ)^3 * (1 - Capture.SpectralBridge.sortedTail r A -
      ((min r n : ℕ) : ℝ)/(n : ℝ))^2 ≤
      (((min r n : ℕ) : ℝ)*((n-min r n : ℕ) : ℝ)) * (UpperSampling.hitPairs A).card := by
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
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have heig : A = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ := by
    simpa [U, e, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using h.spectral_theorem
  have htop : (∑ i ∈ S, e i) =
      ∑ j : Fin m, h.eigenvalues₀ (Fin.castLE (min_le_right r n) j) := by
    simp only [S, Finset.sum_map, e_apply]
    apply Finset.sum_congr rfl
    intro j _
    change h.eigenvalues₀ (E.symm (E (Fin.castLE (min_le_right r n) j))) = _
    rw [Equiv.symm_apply_apply]
  have hmass : 1 - Capture.SpectralBridge.sortedTail r A = ∑ i ∈ S, e i := by
    rw [Capture.SpectralBridge.sortedTail, dite_eq_left h, Capture.SpectralBridge.sortedTailOf,
      htr, htop]
    ring
  rw [hmass]
  have hh := matrix_hit_count A U hA e hn htr hu heig hd S
  rw [hcard] at hh
  simpa [m] using hh

end UpperIntegrated

#print axioms UpperIntegrated.matrix_hit_count
#print axioms UpperIntegrated.sorted_hit_count
