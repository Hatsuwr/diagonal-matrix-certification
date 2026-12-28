module
public import RPC.Ridge
@[expose] public section
/-! Bridge from inverse principal blocks to actual Nyström residuals. -/
namespace RPC.Lift
open Matrix Proof Finset
open scoped ComplexOrder
noncomputable section
variable {n t : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {L z : ℝ}

lemma sum_off {S : Finset (Fin n)} (f : Fin n → ℂ) (hf : ∀ i ∈ S, f i = 0) :
    (∑ i : ↥(Sᶜ), f i) = ∑ i, f i := by
  rw [Finset.sum_coe_sort,← Finset.sum_add_sum_compl S f,Finset.sum_eq_zero hf,zero_add]

theorem residual_identity (hA : A.PosDef) (S : Finset (Fin n)) :
    trace (setResidual A S) = trace (principal A⁻¹ Sᶜ)⁻¹ := by
  have hp : (principal A S).PosDef := hA.submatrix Subtype.val_injective
  let R := setResidual A S
  have hz (i j : Fin n) (hj : j ∈ S) : R i j = 0 :=
    congrFun (congrFun (terminal_columns_zero hA.1 hp) i) ⟨j,hj⟩
  let E := A.submatrix id ((↑) : S → Fin n) * (principal A S)⁻¹
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have eq : R * A⁻¹ = 1 - E * (1 : Matrix (Fin n) (Fin n) ℂ).submatrix ((↑) : S → Fin n) id := by
    change (A-E*A.submatrix ((↑) : S → Fin n) id)*A⁻¹ = _
    rw [sub_mul,Matrix.mul_nonsing_inv _ hu,Matrix.mul_assoc]
    have hrow : A.submatrix ((↑) : S → Fin n) id * A⁻¹ =
        (1 : Matrix (Fin n) (Fin n) ℂ).submatrix ((↑) : S → Fin n) id := by
      rw [← Matrix.mul_nonsing_inv A hu, submatrix_mul A A⁻¹ _ id _ Function.bijective_id,
        submatrix_id_id]
    rw [hrow]
  have he : principal R Sᶜ * principal A⁻¹ Sᶜ = 1 := by
    ext i j
    have h (a : S) : (a:Fin n) ≠ j := by
      intro h
      exact (Finset.mem_compl.mp j.property) (h ▸ a.property)
    rw [Matrix.mul_apply]
    change (∑ k : ↥(Sᶜ), R i k * A⁻¹ k j) = _
    rw [sum_off (S:=S) (fun k => R i k * A⁻¹ k j) (fun k hk => by rw [hz i k hk,zero_mul]),
      ← Matrix.mul_apply,eq]
    simp [Matrix.mul_apply,Matrix.one_apply,h]
  rw [Matrix.inv_eq_left_inv he]
  exact (sum_off (S:=S) (fun i => R i i) (fun i hi => hz i i hi)).symm

lemma transport {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hs : Strong B t L) (f : Fin n → ι) :
    Strong (B.submatrix f f) t L := by
  intro g hg
  exact hs (f ∘ g) hg

lemma principal_bound (hA : A.PosSemidef) (hs : Strong A t L) (hz : 0 < z) (hl : 0 ≤ L)
    (S : Finset (Fin n)) (hc : S.card = t) :
    L/(1+z*L) ≤ (trace (principal (ridge A z) S)⁻¹).re := by
  let f := (Fintype.equivFinOfCardEq (show Fintype.card S=t by simpa)).symm
  have h : (principal A S).det ≠ 0 → L ≤ (trace (principal A S)⁻¹).re := by
    intro hd
    have hv := hs ((↑) ∘ f) (by
      change ((principal A S).submatrix f f).det ≠ 0
      rw [Matrix.det_submatrix_equiv_self]; exact hd)
    change L ≤ (trace ((principal A S).submatrix f f)⁻¹).re at hv
    have hu : IsUnit (principal A S).det := isUnit_iff_ne_zero.mpr hd
    have hi : ((principal A S).submatrix f f)⁻¹ = ((principal A S)⁻¹).submatrix f f := by
      apply Matrix.inv_eq_left_inv
      rw [← submatrix_mul _ _ f f f f.bijective,Matrix.nonsing_inv_mul _ hu]
      ext i j
      simp [Matrix.one_apply, f.injective.eq_iff]
    rw [hi] at hv
    have ht : trace (((principal A S)⁻¹).submatrix f f) = trace (principal A S)⁻¹ :=
      Equiv.sum_comp f (fun i => (principal A S)⁻¹ i i)
    rwa [ht] at hv
  have he : principal (ridge A z) S = ridge (principal A S) z := by
    ext i j
    simp [principal,ridge,Matrix.one_apply]
  rw [he]
  exact ridge_bound (hA.submatrix _) hz hl h
end
end RPC.Lift
