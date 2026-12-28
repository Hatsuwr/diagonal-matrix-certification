module

public import RPC.SpectralTopSet
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace Capture
namespace SpectralBridge

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "n" => Fintype.card I

def sortedTailOf (k : ℕ) (A : Matrix I I ℂ) (h : A.IsHermitian) : ℝ :=
  A.trace.re - ∑ j : Fin (min k n), h.eigenvalues₀ (Fin.castLE (min_le_right k n) j)

def sortedTail (k : ℕ) (A : Matrix I I ℂ) : ℝ := by
  classical
  exact if h : A.IsHermitian then sortedTailOf k A h else 0

theorem sortedTail_le_rankTail (k : ℕ) (A : Matrix I I ℂ) (hA : A.PosSemidef) :
    sortedTail k A ≤ Capture.MarkedWitness.rankTail k A := by
  classical
  let h := hA.isHermitian
  let E : Fin n ≃ I := Fintype.equivOfCardEq (Fintype.card_fin n)
  let m := min k n
  let inc : Fin m ↪ I := (Fin.castLEEmb (min_le_right k n)).trans E.toEmbedding
  let S := (Finset.univ : Finset (Fin m)).map inc
  let e := h.eigenvalues
  have e_apply (i : I) : e i = h.eigenvalues₀ (E.symm i) := by rfl
  have hnon (i : I) : 0 ≤ e i := hA.eigenvalues_nonneg i
  have hindex (i : I) : i ∈ S ↔ (E.symm i).val < m := by
    constructor
    · intro hi
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hi
      change E (Fin.castLE (min_le_right k n) j) = i at hj
      have hj' := congrArg E.symm hj
      rw [Equiv.symm_apply_apply] at hj'
      rw [← hj']
      exact j.isLt
    · intro hi
      refine Finset.mem_map.mpr ⟨⟨(E.symm i).val, hi⟩, Finset.mem_univ _, ?_⟩
      change E (Fin.castLE (min_le_right k n) (⟨(E.symm i).val, hi⟩ : Fin m)) = i
      apply E.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Fin.ext rfl
  have hcard : S.card = m := by simp [S]
  obtain ⟨t,ht,hinside,houtside⟩ :
      ∃ t : ℝ, 0 ≤ t ∧ (∀ i ∈ S, t ≤ e i) ∧ (∀ i ∉ S, e i ≤ t) := by
    by_cases hm : m < n
    · let a : Fin n := ⟨m,hm⟩
      have ha : 0 ≤ h.eigenvalues₀ a := by
        simpa only [e_apply, Equiv.symm_apply_apply] using hnon (E a)
      refine ⟨h.eigenvalues₀ a, ha, ?_, ?_⟩
      · intro i hi
        rw [e_apply]
        exact h.eigenvalues₀_antitone (le_of_lt ((hindex i).mp hi))
      · intro i hi
        rw [e_apply]
        exact h.eigenvalues₀_antitone (Nat.le_of_not_gt fun hk => hi ((hindex i).mpr hk))
    · refine ⟨0, le_rfl, fun i _ => hnon i, ?_⟩
      intro i hi
      exact False.elim (hi ((hindex i).mpr (lt_of_lt_of_le (E.symm i).isLt (Nat.le_of_not_gt hm))))
  let U : Matrix I I ℂ := h.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have heig : A = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ := by
    simpa [U, e, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using h.spectral_theorem
  have htop : (∑ i ∈ S, e i) =
      ∑ j : Fin m, h.eigenvalues₀ (Fin.castLE (min_le_right k n) j) := by
    simp only [S, Finset.sum_map, e_apply]
    apply Finset.sum_congr rfl
    intro j _
    change h.eigenvalues₀ (E.symm (E (Fin.castLE (min_le_right k n) j))) = _
    rw [Equiv.symm_apply_apply]
  have hb := spectral_le_variational A U e hu heig k S (le_of_eq hcard.symm)
    t ht hinside houtside
  rw [htop] at hb
  simpa [sortedTail, dite_eq_left h, sortedTailOf, m] using hb

theorem sortedTail_gram (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (h1 : ∑ i,d i = 1) {r : ℕ} (x : I → Avoidance.Label r) (s : I → Bool) :
    sortedTail r (Capture.gram d (Capture.MarkedWitness.label x) s) ≤
      1 - Avoidance.msum d x := by
  have hb := Capture.MarkedWitness.rankTail_le d hd h1 s x
  rw [Capture.MarkedWitness.markedMass_eq_msum] at hb
  exact (sortedTail_le_rankTail r _ (Capture.positive d _ s)).trans hb

end SpectralBridge
end Capture

#print axioms Capture.SpectralBridge.sortedTail_le_rankTail
#print axioms Capture.SpectralBridge.sortedTail_gram
