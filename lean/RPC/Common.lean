/-
Adapted from Ezzeri Esa, Proof/GaussianUpper.lean (Apache-2.0).
Keep the full product on the right until the spectral comparison.
-/
module
public import RPC.TiltBridge
public import RPC.FullSpectrum
public import RPC.LocalCost
@[expose] public section
namespace RPC.Ordered
open Proof Proof.Gaussian Matrix MeasureTheory Real Finset
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {A V : Matrix (Fin n) (Fin n) ℂ} {ξ : ℝ}

lemma upper {V : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℝ}
    (_hb : ∀ i, 0 ≤ b i) (hb' : ∀ i, b i ≤ 1)
    (hv : ∀ z, energy (V *ᵥ z) = ∑ i, b i * ‖z i‖ ^ 2)
    (F : Finset (Finset (Fin n))) (hF : ∀ S ∈ F, S.card = r) :
    (∀ S ∈ F, Integrable (moment V S)) ∧
      ∑ S ∈ F, (∫ z, moment V S z) ≤ 2 ^ r * (π ^ n * ∏ i, (1-b i/2)⁻¹) := by
  let d := fun i => 1 - b i / 2
  have hd (i : Fin n) : 0 < d i := by unfold d; linarith [hb' i]
  let g := fun z : Fin n → ℂ => (2 : ℝ) ^ r * Real.exp (∑ i, -(d i) * ‖z i‖ ^ 2)
  have hg : ∫ z, g z = 2 ^ r * (π ^ n * ∏ i, (d i)⁻¹) := by
    unfold g
    rw [integral_const_mul, integral_product hd, Fintype.card_fin]
  have hi : Integrable g := by
    apply Integrable.of_integral_ne_zero
    rw [hg]
    have hp : 0 < ∏ i, (d i)⁻¹ := Finset.prod_pos fun i _ => inv_pos.mpr (hd i)
    positivity
  have hle (z : Fin n → ℂ) : ∑ S ∈ F, moment V S z ≤ g z := by
    unfold moment g
    rw [← Finset.sum_mul]
    have hs := subset_products F hF (V *ᵥ z)
    refine (mul_le_mul_of_nonneg_right hs (density_pos z).le).trans_eq ?_
    rw [mul_assoc, density, ← Real.exp_add, hv, energy, Finset.sum_div,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by unfold d; ring
  have hm (S : Finset (Fin n)) (hS : S ∈ F) : Integrable (moment V S) := by
    apply hi.mono' (moment_measurable V S).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (moment_nonneg V S z)]
    exact (Finset.single_le_sum (fun T _ => moment_nonneg V T z) hS).trans (hle z)
  refine ⟨hm, ?_⟩
  rw [← integral_finsetSum F hm]
  refine (integral_mono (integrable_finsetSum F hm) hi hle).trans ?_
  rw [hg]

theorem common (hA : A.PosSemidef) (hξ : 0 < ξ) (G : Finset (Finset (Fin n)))
    (hg : ∀ S ∈ G, S.card = r) :
    ∃ V : Matrix (Fin n) (Fin n) ℂ, V * Vᴴ = Tilt.ridge A ξ ∧
      (∀ S ∈ G, Integrable (moment V S)) ∧
        ∑ S ∈ G, (∫ w, moment V S w) ≤ 2^r*(π^n*multiplier hA.1 ξ) := by
  let b := fun i => hA.1.eigenvalues i / (hA.1.eigenvalues i + ξ)
  have hb (i) : 0 ≤ b i := div_nonneg (hA.eigenvalues_nonneg i) (add_nonneg (hA.eigenvalues_nonneg i) hξ.le)
  have hb' (i) : b i ≤ 1 := (div_le_one (add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hξ)).mpr
    (le_add_of_nonneg_right hξ.le)
  refine ⟨factor hA.1.eigenvectorUnitary b, ?_, upper hb hb' (factor_energy hA.1.eigenvectorUnitary hb) G hg⟩
  rw [factor_cov _ hb,Tilt.ridge,ridge_spectral hA hξ]
end
end RPC.Ordered
