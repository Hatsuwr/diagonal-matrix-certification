/-
Adapted from Ezzeri Esa, Proof/GaussianLower.lean (Apache-2.0, see LICENSE).
The new comparison retains the Jacobian and uses signed log losses.
-/
module
public import RPC.LogRow
@[expose] public section
namespace RPC.Tilt
open Proof Proof.Gaussian Matrix MeasureTheory Real
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {S : Finset (Fin n)}

lemma log_tangent {x d m : Fin n → ℝ} (hx : ∀ i ∈ S, 0 < x i)
  (hm : ∀ i ∈ S, 0 < m i ∧ m i ≤ d i) (c b : ℝ) :
  (∏ i ∈ S, m i) * (b + 1 - ∑ i ∈ S, -log (x i / d i) - c) ≤
    Real.exp (b) * (∏ i ∈ S, x i) * Real.exp (-c) := by
  let l := fun i => -log (x i / d i)
  have hp : 0 ≤ ∏ i ∈ S, m i := Finset.prod_nonneg fun i hi => (hm i hi).1.le
  have hrow (i : Fin n) (hi : i ∈ S) : m i * Real.exp (-l i) ≤ x i := by
    obtain ⟨hmi, hdi⟩ := hm i hi
    have hd := hmi.trans_le hdi
    calc
      _ ≤ d i * Real.exp (-l i) := mul_le_mul_of_nonneg_right hdi (Real.exp_pos _).le
      _ ≤ d i * (x i / d i) := by rw [show -l i = log (x i/d i) by unfold l; ring,exp_log (div_pos (hx i hi) hd)]
      _ = _ := mul_div_cancel₀ _ hd.ne'
  have hprod := Finset.prod_le_prod₀
    (fun i hi => mul_nonneg (hm i hi).1.le (Real.exp_pos (-l i)).le) hrow
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib] at hprod
  calc
    _ ≤ (∏ i ∈ S, m i) * Real.exp (b - ∑ i ∈ S, l i - c) := by
      apply mul_le_mul_of_nonneg_left _ hp
      change b + 1 - ∑ i ∈ S, l i - c ≤ _
      linarith [Real.add_one_le_exp (b - ∑ i ∈ S, l i - c)]
    _ = Real.exp (b) * ((∏ i ∈ S, m i) * Real.exp (-∑ i ∈ S, l i)) * Real.exp (-c) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by gcongr

noncomputable def floorFn (W : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n))
    (a : Fin n → ℝ) (b : ℝ) (z : Fin n → ℂ) :=
  (b + 1) * density z - (∑ i ∈ S, logRow (W i) z) -
    (∑ j, a j * (‖z j‖ ^ 2 * density z))

lemma floorFn_le {V T : Matrix (Fin n) (Fin n) ℂ} {a m : Fin n → ℝ}
    (he : ∀ z, energy (T *ᵥ z) = energy z + ∑ i, a i * ‖z i‖ ^ 2)
    (hm : ∀ i ∈ S, 0 < m i ∧ m i ≤ energy ((V * T) i)) (b : ℝ) (z : Fin n → ℂ)
    (hx : ∀ i ∈ S, 0 < ‖(V * T) i ⬝ᵥ z‖^2) :
    (∏ i ∈ S, m i) * floorFn (V * T) S a b z ≤ Real.exp (b) * moment V S (T *ᵥ z) := by
  have h := log_tangent hx hm (∑ i, a i * ‖z i‖ ^ 2) b
  have hde : density (T *ᵥ z) = Real.exp (-(∑ i, a i * ‖z i‖ ^ 2)) * density z := by
    rw [density, he, neg_add_rev, Real.exp_add, density]
  unfold floorFn logRow moment
  simp only [← mul_assoc, ← Finset.sum_mul, ← sub_mul, mulVec_mulVec, hde]
  simpa only [mul_assoc, mulVec] using mul_le_mul_of_nonneg_right h (density_pos z).le

lemma integral_floorFn {W : Matrix (Fin n) (Fin n) ℂ} {a : Fin n → ℝ} {b : ℝ}
    (hS : S.card = r) (ha : (∑ i, a i)+r*eulerMascheroniConstant ≤ b) (hw : ∀ i ∈ S, 0 < energy (W i)) :
    Integrable (floorFn W S a b) ∧ π ^ n ≤ ∫ z, floorFn W S a b z := by
  let k : ℝ := b + 1
  let f := fun i => logRow (W i)
  let u := fun (i : Fin n) (z : Fin n → ℂ) => ‖z i‖ ^ 2 * density z
  let g := fun i z => a i * u i z
  have hd : (∫ z : Fin n → ℂ, density z) = π ^ n := by
    rw [integral_density, Fintype.card_fin]
  have hf (i : Fin n) (hi : i ∈ S) : (∫ z, f i z) = eulerMascheroniConstant * π ^ n := by
    exact integral_logRow (hw i hi)
  have hu (i : Fin n) : (∫ z, u i z) = π ^ n := by
    simpa only [Fintype.card_fin] using
      integral_one_coordinate i (fun z => ‖z‖ ^ 2) scalar_moment
  have hg (i : Fin n) : (∫ z, g i z) = a i * π ^ n := by
    unfold g
    rw [integral_const_mul, hu]
  have hp := (pow_pos Real.pi_pos n).ne'
  have iden : Integrable (density (ι := Fin n)) := Integrable.of_integral_ne_zero (hd.trans_ne hp)
  have if' (i : Fin n) (hi : i ∈ S) : Integrable (f i) :=
    Integrable.of_integral_ne_zero ((hf i hi).trans_ne (mul_ne_zero (lt_trans (by norm_num) one_half_lt_eulerMascheroniConstant).ne' hp))
  have ig (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (g i) :=
    (Integrable.of_integral_ne_zero ((hu i).trans_ne hp)).const_mul (a i)
  have ia : Integrable (fun z => k * density z - ∑ i ∈ S, f i z) :=
    (iden.const_mul k).sub (integrable_finsetSum S if')
  refine ⟨ia.sub (integrable_finsetSum Finset.univ ig), ?_⟩
  change π ^ n ≤ ∫ z, (k * density z - ∑ i ∈ S, f i z) - ∑ i, g i z
  rw [integral_sub ia (integrable_finsetSum _ ig),
    integral_sub (iden.const_mul k) (integrable_finsetSum _ if'), integral_const_mul, hd,
    integral_finsetSum S if', integral_finsetSum Finset.univ ig,
    Finset.sum_congr rfl hf, Finset.sum_const, hS, nsmul_eq_mul]
  simp_rw [hg, ← Finset.sum_mul]
  unfold k
  linarith [mul_le_mul_of_nonneg_right ha (pow_pos Real.pi_pos n).le]


lemma change {V T : Matrix (Fin n) (Fin n) ℂ} {a m : Fin n → ℝ}
    (hi : Integrable (moment V S)) (ht : 0 < ‖T.det‖ ^ 2)
    (he : ∀ z, energy (T *ᵥ z) = energy z + ∑ i, a i * ‖z i‖ ^ 2)
    (hm : ∀ i ∈ S, 0 < m i ∧ m i ≤ energy ((V * T) i)) (hS : S.card = r)
    {b : ℝ} (ha : (∑ i, a i) + r*eulerMascheroniConstant ≤ b) :
    (∏ i ∈ S, m i) * π ^ n * ‖T.det‖ ^ 2 ≤ exp b * ∫ z, moment V S z := by
  have hw (i) (h : i ∈ S) := (hm i h).1.trans_le (hm i h).2
  obtain ⟨hf,hle⟩ := integral_floorFn hS ha hw
  have it := integrable_change T ht hi
  have hrow : ∀ᵐ z : Fin n → ℂ, ∀ i ∈ S, 0 < ‖(V*T) i ⬝ᵥ z‖^2 :=
    (Finset.eventually_all S).mpr fun i h => row_ae (hw i h)
  have h := integral_mono_ae (hf.const_mul (∏ i ∈ S, m i)) (it.const_mul (exp b))
    (hrow.mono fun z hz => floorFn_le he hm b z hz)
  rw [integral_const_mul,integral_const_mul,change_variables T ht (moment_measurable V S)] at h
  have h0 := (mul_le_mul_of_nonneg_left hle (Finset.prod_nonneg fun i hi => (hm i hi).1.le)).trans h
  refine (mul_le_mul_of_nonneg_right h0 ht.le).trans_eq ?_
  rw [mul_assoc, mul_comm (‖T.det‖ ^ 2)⁻¹, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
end
end RPC.Tilt
