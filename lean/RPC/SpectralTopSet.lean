module

public import RPC.SpectralBridge
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max

@[expose] public section

open Matrix Finset
noncomputable section
namespace Capture
namespace SpectralBridge

variable {I : Type} [Fintype I] [DecidableEq I]

theorem exists_top_set (e : I → ℝ) (he : ∀ i, 0 ≤ e i)
    (m : ℕ) (hm : m ≤ Fintype.card I) :
    ∃ S : Finset I, ∃ t : ℝ,
      S.card = m ∧ 0 ≤ t ∧ (∀ i ∈ S, t ≤ e i) ∧ (∀ i ∉ S, e i ≤ t) ∧
      ∀ T : Finset I, T.card = m → (∑ i ∈ T, e i) ≤ ∑ i ∈ S, e i := by
  classical
  let C := (Finset.univ : Finset I).powersetCard m
  have hC : C.Nonempty := by
    apply Finset.powersetCard_nonempty.mpr
    simpa using hm
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image C (fun T => ∑ i ∈ T, e i) hC
  have hcard : S.card = m := (Finset.mem_powersetCard.mp hS).2
  have hopt (T : Finset I) (hT : T.card = m) : (∑ i ∈ T, e i) ≤ ∑ i ∈ S, e i :=
    hmax T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hT⟩)
  have hcross (i j : I) (hi : i ∈ S) (hj : j ∉ S) : e j ≤ e i := by
    have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    have hswap : (insert j (S.erase i)).card = m := by
      rw [Finset.card_insert_of_notMem hj', Finset.card_erase_add_one hi, hcard]
    have hb := hopt (insert j (S.erase i)) hswap
    rw [Finset.sum_insert hj'] at hb
    have ha := Finset.sum_erase_add S e hi
    linarith
  let R := (Finset.univ : Finset I) \ S
  by_cases hR : R.Nonempty
  · obtain ⟨j,hj,hjmax⟩ := Finset.exists_max_image R e hR
    have hj' : j ∉ S := (Finset.mem_sdiff.mp hj).2
    refine ⟨S,e j,hcard,he j,fun i hi => hcross i j hi hj',?_,hopt⟩
    intro i hi
    exact hjmax i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩)
  · refine ⟨S,0,hcard,le_rfl,fun i _ => he i,?_,hopt⟩
    intro i hi
    exact False.elim (hR ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩)

theorem spectral_le_variational_top (A U : Matrix I I ℂ) (e : I → ℝ)
    (he : ∀ i, 0 ≤ e i)
    (hu : U * Uᴴ = 1)
    (hA : A = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ)
    (k : ℕ) :
    ∃ S : Finset I, S.card = min k (Fintype.card I) ∧
      (∀ T : Finset I, T.card = min k (Fintype.card I) →
        (∑ i ∈ T, e i) ≤ ∑ i ∈ S, e i) ∧
      A.trace.re - (∑ i ∈ S, e i) ≤ Capture.MarkedWitness.rankTail k A := by
  obtain ⟨S,t,hS,ht,hi,ho,hopt⟩ :=
    exists_top_set e he (min k (Fintype.card I)) (min_le_right _ _)
  refine ⟨S,hS,hopt,?_⟩
  exact spectral_le_variational A U e hu hA k S (le_of_eq hS.symm) t ht hi ho

end SpectralBridge
end Capture
