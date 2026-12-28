/-
Adapted from Ezzeri Esa, Proof/LikelihoodBound.lean.
Copyright (c) 2026 Ezzeri Esa. Apache-2.0. Changed powers, bounds and supporting comparisons.
-/
module
public import RPC.WeightDet
@[expose] public section
namespace RPC.Charge
open Proof Matrix Real
open scoped ComplexOrder
noncomputable section
variable {n : ℕ}

def cap (r : ℕ) := (4^4 : ℝ)^(r-1) * exp (((r:ℝ)+1)/2) ^ 3 * (8 * exp 2)^r

theorem law {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    (hr : 1 ≤ r) (hrank : r < A.rank) :
    ∑ S ∈ (Finset.univ.powersetCard r).filter (fun S => 0 < volumeLaw A hA.1 S),
      pivotLaw A S ^ 4 / volumeLaw A hA.1 S ^ 3 ≤ cap r := by

  set F := (Finset.univ.powersetCard r).filter (fun S => 0 < volumeLaw A hA.1 S) with hFdef
  set G := F.filter (fun S => 0 < pivotLaw A S) with hGdef
  have memG : ∀ S ∈ G, S.card = r ∧ 0 < volumeLaw A hA.1 S ∧ 0 < pivotLaw A S := by
    intro S hS
    simp only [hGdef, hFdef, Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact ⟨hS.1.1.2, hS.1.2, hS.2⟩
  -- Sets with `μ(S) = 0` contribute nothing.
  have h1 : ∑ S ∈ F, pivotLaw A S ^ 4 / volumeLaw A hA.1 S ^ 3 =
      ∑ S ∈ G, pivotLaw A S ^ 4 / volumeLaw A hA.1 S ^ 3 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S hSF hSG => ?_
    have hle : pivotLaw A S ≤ 0 :=
      not_lt.mp fun h => hSG (Finset.mem_filter.mpr ⟨hSF, h⟩)
    have h0 : pivotLaw A S = 0 := le_antisymm hle (pivotLaw_nonneg hA S)
    simp [h0]
  -- Lemmas 3.1 and 4.1, set by set.
  have h2 : ∀ S ∈ G, pivotLaw A S ^ 4 / volumeLaw A hA.1 S ^ 3 ≤
      ((4^4) ^ (r - 1) * Real.exp (((r:ℝ)+1)/2) ^ 3) * ∏ i ∈ S, (rootMean A S i i).re := by
    intro S hS
    obtain ⟨hcard, hν, hμ⟩ := memG S hS
    have hrankS : S.card < A.rank := hcard ▸ hrank
    have hprod : 0 ≤ ∏ i ∈ S, (rootMean A S i i).re := by
      refine Finset.prod_nonneg fun i hi => ?_
      have hpos := (rootMean_posDef hA hrankS hμ).diag_pos (i := ⟨i, hi⟩)
      exact (Complex.lt_def.mp hpos).1.le
    rw [div_le_iff₀ (pow_pos hν 3)]
    calc pivotLaw A S ^ 4
        ≤ (4^4) ^ (r - 1) * (det (principal (rootMean A S) S)).re ^ 3 *
            ∏ j ∈ S, (rootMean A S j j).re := fourth_occupation hA hcard hrank hμ
      _ ≤ (4^4) ^ (r - 1) * (Real.exp (((r:ℝ)+1)/2) * volumeLaw A hA.1 S)^3 *
            ∏ j ∈ S, (rootMean A S j j).re := by
          have : 0 ≤ (det (principal (rootMean A S) S)).re :=
            (Complex.lt_def.mp (rootMean_posDef hA hrankS hμ).det_pos).1.le
          gcongr
          exact mean_det hA hcard hrank hμ
      _ = (4^4) ^ (r - 1) * Real.exp (((r:ℝ)+1)/2) ^ 3 * (∏ i ∈ S, (rootMean A S i i).re) *
            volumeLaw A hA.1 S ^ 3 := by ring
  -- Lemma 5.1 with `B = B₀`.
  have h3 : ∑ S ∈ G, ∏ i ∈ S, (rootMean A S i i).re ≤ (8 * Real.exp 2) ^ r := by
    refine gaussian_sum (ridgeMatrix_posSemidef hA r) (one_sub_ridgeMatrix_posSemidef hA r)
      (trace_ridgeMatrix_le hA hr hrank) G (fun S hS => ⟨(memG S hS).1, ?_⟩) (fun S => rootMean A S)
      (fun S hS => ?_) (fun S hS => ?_)
    · obtain ⟨hcard, -, hμ⟩ := memG S hS
      exact principal_ridgeMatrix_posDef hA hcard hrank hμ
    · obtain ⟨hcard, -, hμ⟩ := memG S hS
      exact rootMean_posDef hA (hcard ▸ hrank) hμ
    · obtain ⟨hcard, -, hμ⟩ := memG S hS
      exact conditionalMean_trace_le hA hcard hrank hμ
  have hc : 0 ≤ ((4 : ℝ)^4) ^ (r - 1) * Real.exp (((r:ℝ)+1)/2) ^ 3 := by positivity
  calc ∑ S ∈ F, pivotLaw A S ^ 4 / volumeLaw A hA.1 S ^ 3
      = ∑ S ∈ G, pivotLaw A S ^ 4 / volumeLaw A hA.1 S ^ 3 := h1
    _ ≤ ∑ S ∈ G, ((4^4) ^ (r - 1) * Real.exp (((r:ℝ)+1)/2) ^ 3) * ∏ i ∈ S, (rootMean A S i i).re :=
        Finset.sum_le_sum h2
    _ = ((4^4) ^ (r - 1) * Real.exp (((r:ℝ)+1)/2) ^ 3) * ∑ S ∈ G, ∏ i ∈ S, (rootMean A S i i).re := by
        rw [Finset.mul_sum]
    _ ≤ ((4^4) ^ (r - 1) * Real.exp (((r:ℝ)+1)/2) ^ 3) * (8 * Real.exp 2) ^ r := by gcongr
    _ = cap r := rfl


end
end RPC.Charge
