module
public import RPC.Realize
@[expose] public section
/-! A dimension lift for arbitrary positive definite hard instances. -/
namespace RPC.Lift
open Proof Matrix
open scoped ComplexOrder
noncomputable section
variable {n a b r k t m e : ℕ} {L z : ℝ}

lemma strong_of_all {A : Matrix (Fin a) (Fin a) ℂ} (ha : A.PosDef)
    (hs : ∀ S : Finset (Fin a), S.card+t = a → L ≤ (trace (setResidual A S)).re) :
    Strong A⁻¹ t L := by
  intro f hf
  have fi : Function.Injective f := by
    intro i j hij
    by_contra h
    apply hf
    apply Matrix.det_zero_of_row_eq h
    funext u
    simp [hij]
  let T : Finset (Fin a) := Finset.univ.image f
  have ht : T.card = t := by simp [T,Finset.card_image_of_injective _ fi]
  let g : Fin t → T := fun i => ⟨f i,by simp [T]⟩
  have hg : Function.Bijective g := by
    constructor
    · exact fun i j h => fi (congrArg Subtype.val h)
    · intro j
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp j.property
      exact ⟨i,Subtype.ext hi⟩
  let u := Equiv.ofBijective g hg
  have hc : t ≤ a := by simpa [ht] using T.card_le_univ
  have h0 := hs Tᶜ (by rw [Finset.card_compl,Fintype.card_fin,ht]; omega)
  rw [residual_identity ha Tᶜ,compl_compl] at h0
  let C := principal A⁻¹ T
  have hi : C.PosDef := ha.inv.submatrix Subtype.val_injective
  have he : (C.submatrix u u)⁻¹ = C⁻¹.submatrix u u := by
    apply Matrix.inv_eq_left_inv
    rw [← submatrix_mul _ _ u u u u.bijective,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hi.det_pos.ne')]
    ext i j
    simp [Matrix.one_apply,u.injective.eq_iff]
  change L ≤ (trace (C.submatrix u u)⁻¹).re
  rw [he,show trace (C⁻¹.submatrix u u) = trace C⁻¹ from Equiv.sum_comp u (fun i => C⁻¹ i i)]
  exact h0

/-- Starting with any positive definite input of dimension a, amplify the
best error by m up to an arbitrarily small explicit finite loss. -/
theorem lift_pd {B : Matrix (Fin a) (Fin a) ℂ} (hb : B.PosDef)
    (hs : ∀ S : Finset (Fin a), S.card+t=a → L ≤ (trace (setResidual B S)).re)
    (hl : 0 ≤ L) (hz : 0 < z) (hm : 0 < m)
    (hn : n=m*a+e) (hr : n+b ≤ r+a) (hk : n=k+t) :
    ∃ (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef),
      tailEigenvalueSum A hA.1 r ≤ tailEigenvalueSum B hb.1 b ∧
      ∀ S : Finset (Fin n), S.card=k → (m*L)/(1+z*(m*L)) ≤ (trace (setResidual A S)).re := by
  let U := hb.1.eigenvectorUnitary
  let V := (U : Matrix (Fin a) (Fin a) ℂ)
  let d := hb.1.eigenvalues
  have hv : Vᴴ*V = 1 := U.property.1
  have hd (i) : 0 < d i := hb.eigenvalues_pos i
  have he : weighted V d = B⁻¹ := by
    have hh : inBasis U d = B := inBasis_self hb.1
    rw [← hh,inBasis_inv U d (fun i => (hd i).ne')]
    unfold weighted inBasis V
    rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose]
    simp only [Complex.ofReal_inv]
  rw [tail_eq_sum_compl]
  refine repeated_witness (H:=headIndices a b) (m:=m) (e:=e) hv hd ?_ hl hz hm ?_ ?_ hk
  · rw [he]
    exact strong_of_all hb hs
  · simpa using hn
  · have := card_headIndices_le a b
    omega
end
end RPC.Lift
