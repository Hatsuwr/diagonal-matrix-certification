/-
Adapted from Proof/OccupationStep.lean and Proof/OccupationBound.lean.
Copyright (c) 2026 Ezzeri Esa, Apache-2.0 as in LICENSE.
Changed the child cost, scalar optimization and induction to fourth powers.
-/
module
public import Proof.OccupationBound
@[expose] public section
namespace RPC
open Proof Matrix Real
open scoped ComplexOrder
noncomputable section
variable {n : ℕ}
lemma fourth_child {S : Finset (Fin n)} (hne : S.Nonempty)
    {M G : Matrix (Fin n) (Fin n) ℂ} (hM : (principal M S).PosDef)
    (a : Fin n → ℝ) (C : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (ha : ∀ i ∈ S, 0 < a i) (hs : ∑ i ∈ S, a i = 1)
    (he : M = ∑ i ∈ S, (a i : ℂ) • (G + C i))
    (hf : M = G + ∑ i ∈ S, (a i : ℂ) • C i) :
    ∃ i ∈ S, 3 * (trace ((principal M S)⁻¹ * principal (G + C i) S)).re +
        (∑ j ∈ S, (C i j j).re / (M j j).re) + (G i i).re / (M i i).re / a i ≤
          4 * S.card := by
  let W := (principal M S)⁻¹
  let u := fun i => (trace (W * principal (G + C i) S)).re
  let v := fun i => ∑ j ∈ S, (C i j j).re / (M j j).re
  let x := fun i => (G i i).re / (M i i).re
  have hu : ∑ i ∈ S, a i * u i = S.card := by
    have h := trace_principal_weighted S W S a (fun i => G + C i)
    rw [← he] at h
    unfold W at h
    rw [pd_inv_mul hM, trace_one, Complex.natCast_re, Fintype.card_coe] at h
    exact h.symm
  have hv : (∑ i ∈ S, a i * v i) + ∑ i ∈ S, x i = S.card := by
    unfold v
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ S, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne' : (M j j).re ≠ 0 :=
          (show 0 < (M j j).re from (Complex.lt_def.mp (hM.diag_pos (i := ⟨j,hj⟩))).1).ne'
        have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => (B j j).re) hf
        change (M j j).re = (G j j + (∑ i ∈ S, (a i : ℂ) • C i) j j).re at h
        rw [Complex.add_re, diag_weighted] at h
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div]
        unfold x
        rw [← add_div, add_comm, ← h, div_self hne']
      _ = _ := by simp
  by_contra! hbad
  have hlt : ∑ i ∈ S, a i * (4 * S.card) <
      ∑ i ∈ S, a i * (3 * u i + v i + x i / a i) :=
    Finset.sum_lt_sum_of_nonempty hne fun i hi => mul_lt_mul_of_pos_left (hbad i hi) (ha i hi)
  have hcancel : ∑ i ∈ S, a i * (x i / a i) = ∑ i ∈ S, x i :=
    Finset.sum_congr rfl fun i hi => mul_div_cancel₀ _ (ha i hi).ne'
  simp_rw [mul_add, Finset.sum_add_distrib] at hlt
  have h3 : ∑ i ∈ S, a i * (3 * u i) = 3 * S.card := by
    rw [← hu, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [← Finset.sum_mul, hs, one_mul, h3, hcancel] at hlt
  linarith


lemma fourth_scalar {a z g m d D p P C y q : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hm : 0 < m) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hp : 0 ≤ p) (hP : 0 ≤ P) (hd : g * d ≤ g / m * D * Real.exp y)
    (hdiag : p ≤ P * Real.exp q) (hcost : 3*y + q + g / m / a - 4 ≤ 0)
    (hz : z ^ 4 ≤ C * d^3 * p) :
    (g * z / a) ^ 4 ≤ 4^4 * C * D^3 * (m * P) := by
  have hd' : d ≤ D / m * Real.exp y := by
    apply le_of_mul_le_mul_left _ hg
    exact hd.trans_eq (by ring)
  let u := g / m / a
  have hu : u ^ 4 ≤ 4^4 * Real.exp (u - 4) := by
    have h : u / 4 ≤ Real.exp (u / 4 - 1) := by
      simpa using Real.add_one_le_exp (u / 4 - 1)
    have hh := pow_le_pow_left₀ (by unfold u; positivity) h 4
    rw [← Real.exp_natCast_mul,show (↑(4:ℕ):ℝ)*(u/4-1)=u-4 by push_cast; ring] at hh
    linarith
  have hk : Real.exp y ^ 3 * Real.exp q * u ^ 4 ≤ 4^4 := by
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    rw [mul_left_comm, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (by push_cast; unfold u; linarith)) (by norm_num : (0 : ℝ) ≤ 4^4)).trans_eq (mul_one _)
  have hc : d^3 ≤ (D/m*Real.exp y)^3 := by
    by_cases hh : 0 ≤ d
    · exact pow_le_pow_left₀ hh hd' _
    exact le_trans (show d^3 ≤ 0 by rw [pow_succ];exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge hh)) (by positivity)
  calc
    _ = (g / a) ^ 4 * z ^ 4 := by ring
    _ ≤ (g / a) ^ 4 * (C * (D / m * Real.exp y)^3 * (P * Real.exp q)) :=
      mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hc hC) hdiag hp (by positivity))) (by positivity)
    _ = C * D^3 * (m * P) * (Real.exp y ^ 3 * Real.exp q * u ^ 4) := by
      unfold u
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq (by ring)

lemma fourth_singleton {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef)
    {S : Finset (Fin n)} (hd : S.card = 1) (hZ : 0 < orderWeight 1 R S) :
    orderWeight 1 R S ^ 4 ≤ (4^4) ^ (1 - 1 : ℕ) * (principal (occupationMean 1 R S) S).det.re ^ 3 *
      ∏ j ∈ S, (occupationMean 1 R S j j).re := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hd
  have hm : occupationMean 1 R {i} = occupationStep R {i} := by
    rw [occupationMean_succ hZ]
    simp [occupationMean]
  let j : ↥({i} : Finset (Fin n)) := ⟨i, Finset.mem_singleton_self i⟩
  have : Subsingleton ↥({i} : Finset (Fin n)) := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    exact (Finset.mem_singleton.mp x.property).trans (Finset.mem_singleton.mp y.property).symm
  rw [hm, det_eq_elem_of_subsingleton _ j, Finset.prod_singleton]
  change _ ≤ (4^4) ^ (1 - 1 : ℕ) * (occupationStep R {i} i i).re ^ 3 * _
  rw [occupationStep_diag hR (Finset.mem_singleton_self i)]
  simp [orderWeight, pow_succ]

/-- Induction at any node, with the actual active coordinates used for determinants. -/
lemma fourth_occupation_node {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef)
    {S : Finset (Fin n)} {d : ℕ} (hd : S.card = d) (hZ : 0 < orderWeight d R S) :
    (principal R S).PosDef →
    orderWeight d R S ^ 4 ≤ (4^4) ^ (d - 1) * (principal (occupationMean d R S) S).det.re ^ 3 *
      ∏ j ∈ S, (occupationMean d R S j j).re := by
  induction d generalizing R S with
  | zero =>
    rw [Finset.card_eq_zero.mp hd]
    simp [orderWeight]
  | succ d ih =>
    intro hS
    by_cases h0 : d = 0
    · subst d; exact fourth_singleton hR hd hZ
    let a := completionStepProb d R S
    let G := occupationStep R S
    let C := fun i => occupationMean d (pivotStep R i) (S.erase i)
    let M := occupationMean (d + 1) R S
    let z := fun i => orderWeight d (pivotStep R i) (S.erase i)
    have herase : ∀ i ∈ S, (S.erase i).card = d :=
      fun i hi => by rw [Finset.card_erase_of_mem hi, hd]; rfl
    have hz : ∀ i ∈ S, 0 < z i := fun i hi =>
      orderWeight_pos (pivotStep_posSemidef hR i) (principal_child_posDef hR hS hi) (herase i hi)
    have ha : ∀ i ∈ S, 0 < a i := fun i hi =>
      div_pos (mul_pos (active_weight_pos hR hS hi) (hz i hi)) hZ
    have hM : (principal M S).PosDef := occupationMean_posDef hR hd hZ hS
    obtain ⟨i, hi, hcost⟩ := fourth_child (Finset.card_pos.mp (by omega)) hM a C ha
      (sum_completionStepProb hZ) (occupationMean.eq_2 R S d) (occupationMean_succ hZ)
    have hC : (C i).PosSemidef := occupationMean_posSemidef (pivotStep_posSemidef hR i) _ _
    have hc : ∀ j, C i i j = 0 := fun j => occupationMean_off (Finset.notMem_erase i S) j _ _
    have hG := occupationStep_posSemidef hR S
    have hg : 0 < (G i i).re := by
      rw [show G = occupationStep R S from rfl, occupationStep_diag hR hi]
      exact active_weight_pos hR hS hi
    have hm : 0 < (M i i).re := (Complex.lt_def.mp (hM.diag_pos (i := ⟨i, hi⟩))).1
    have hchildPD := principal_child_posDef hR hS hi
    have hcp : (principal (C i) (S.erase i)).PosDef :=
      occupationMean_posDef (pivotStep_posSemidef hR i) (herase i hi) (hz i hi) hchildPD
    have hdiag := child_diag_product hi hM hC (hc i)
    have hd1 := det_child_le hG hC hi hg hc hcp
    have hgi : ((G + C i) i i).re = (G i i).re := by rw [Matrix.add_apply, hc, add_zero]
    have hni : 0 < (principal (G + C i) S ⟨i, hi⟩ ⟨i, hi⟩).re := hgi.symm ▸ hg
    have hd2 := det_le_keep_diag hM ((hG.add hC).submatrix ((↑) : S → Fin n)) ⟨i, hi⟩ hni
    have hh := hd1.trans hd2
    change (G i i).re * _ ≤ ((G + C i) i i).re / (M i i).re * _ * _ at hh
    rw [hgi] at hh
    have he : (G i i).re * z i / a i = orderWeight (d + 1) R S := by
      rw [div_eq_iff (ha i hi).ne', mul_comm (orderWeight _ _ _)]
      unfold a G z completionStepProb
      rw [occupationStep_diag hR hi, div_mul_cancel₀ _ hZ.ne']
    have hdM : 0 ≤ (principal M S).det.re := (Complex.lt_def.mp hM.det_pos).1.le
    have hP : 0 ≤ ∏ j ∈ S.erase i, (M j j).re :=
      Finset.prod_nonneg fun j _ => re_diag_nonneg (occupationMean_posSemidef hR _ _) j
    have hchild := ih (pivotStep_posSemidef hR i) (herase i hi) (hz i hi) hchildPD
    have key := fourth_scalar (ha i hi) hg hm (by positivity) hdM
      (Finset.prod_nonneg fun j (_ : j ∈ S.erase i) => re_diag_nonneg hC j)
      hP hh hdiag (by
        rw [Fintype.card_coe, hd, herase i hi]; push_cast
        rw [hd] at hcost
        push_cast at hcost
        unfold principal at hcost ⊢
        unfold G
        linarith only [hcost]) hchild
    rw [he, Finset.mul_prod_erase S (fun j => (M j j).re) hi, ← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ d)] at key
    exact key

/-- The fourth-power analogue of Esa's occupation bound. -/
theorem fourth_occupation {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    {S : Finset (Fin n)} (hS : S.card = r) (hrank : r < A.rank) (hμ : 0 < pivotLaw A S) :
    pivotLaw A S ^ 4 ≤
      (4^4) ^ (r - 1) * (det (principal (rootMean A S) S)).re ^ 3 *
        ∏ j ∈ S, (rootMean A S j j).re := by
  subst r
  apply fourth_occupation_node hA rfl hμ
  exact principal_posDef_of_pivotLaw_pos hA hrank hμ

end
end RPC
