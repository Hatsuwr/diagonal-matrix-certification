module
public import RPC.Precision
@[expose] public section
/-! From a weighted row certificate to a finite positive definite matrix, without
    limits, a simple-spectrum assumption or a lower bound on selected determinants. -/
namespace RPC.Lift
open Matrix Proof
open scoped ComplexOrder
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n r h k t : ℕ} {L z : ℝ}
  {V : Matrix ι (Fin h) ℂ} {d : Fin h → ℝ}

def weighted (V : Matrix ι (Fin h) ℂ) (d : Fin h → ℝ) :=
  V * diagonal (fun i => ((d i : ℂ)⁻¹)) * Vᴴ

omit [Fintype ι] [DecidableEq ι] in
lemma weighted_psd (V : Matrix ι (Fin h) ℂ) (hd : ∀ i, 0 < d i) :
    (weighted V d).PosSemidef := by
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply posSemidef_diagonal_iff.mpr
  intro i
  rw [← Complex.ofReal_inv]
  exact Complex.zero_le_real.mpr (inv_nonneg.mpr (hd i).le)

lemma frame_complement (hv : Vᴴ*V = 1) : (1 - V*Vᴴ).PosSemidef := by
  have hc := posSemidef_self_mul_conjTranspose (1-V*Vᴴ)
  have hh : (1-V*Vᴴ)ᴴ = 1-V*Vᴴ := by simp
  have hp : V*Vᴴ*(V*Vᴴ)=V*Vᴴ := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hv,Matrix.one_mul]
  rw [hh,sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,hp,sub_self,sub_zero] at hc
  exact hc

lemma frame_rank (hv : Vᴴ*V = 1) (z : ℂ) :
    (z • (1-V*Vᴴ)).rank+h ≤ Fintype.card ι := by
  have hz : (z • (1-V*Vᴴ))*V=0 := by
    rw [Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hv,Matrix.mul_one,sub_self,smul_zero]
  have ht : h ≤ V.rank := by
    have ht := Matrix.rank_mul_le_right Vᴴ V
    rw [hv,Matrix.rank_one,Fintype.card_fin] at ht
    exact ht
  exact le_trans (Nat.add_le_add_left ht _) (rank_add_rank_le_card_of_mul_eq_zero hz)

lemma frame_inverse (hv : Vᴴ*V = 1) (hd : ∀ i, 0 < d i) (hz : 0 < z) :
    let W := diagonal (fun i => ((((d i)⁻¹+z)⁻¹:ℝ):ℂ))
    let E := V * (W) * Vᴴ
    ridge (weighted V d) z * (E + (z:ℂ)⁻¹ • (1-V*Vᴴ)) = 1 := by
  intro W E
  let D := diagonal fun i => (d i:ℂ)⁻¹
  have ht : (D+(z:ℂ) • (1 : Matrix (Fin h) (Fin h) ℂ)) * W = 1 := by
    unfold W
    have he : D+(z:ℂ) • (1 : Matrix (Fin h) (Fin h) ℂ) =
        diagonal (fun i => (((d i)⁻¹+z:ℝ):ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp [D]
      simp [D,hij]
    rw [he,diagonal_mul_diagonal]
    have hzero (i) : (((d i)⁻¹+z:ℝ):ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (add_pos (inv_pos.mpr (hd i)) hz).ne'
    ext i j
    by_cases h : i=j
    · subst j
      rw [diagonal_apply_eq,Matrix.one_apply_eq,Complex.ofReal_inv,mul_inv_cancel₀ (hzero i)]
    simp [h]
  have he : ridge (weighted V d) z * V = V * (D+(z:ℂ) • (1 : Matrix (Fin h) (Fin h) ℂ)) := by
    unfold ridge weighted D
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc _ Vᴴ,hv,Matrix.mul_one,
        Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one]
  have h1 : ridge (weighted V d) z * E = V*Vᴴ := by
    unfold E
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_assoc V,ht,Matrix.mul_one]
  have h2 : weighted V d * (1-V*Vᴴ) = 0 := by
    unfold weighted
    rw [mul_sub,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ,hv,Matrix.mul_one,sub_self]
  have hz' : (z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  rw [mul_add,h1,Matrix.mul_smul,ridge,add_mul,h2,zero_add,Matrix.smul_mul,Matrix.one_mul,
    smul_smul,inv_mul_cancel₀ hz',one_smul,add_sub_cancel]

/-- All selections of k columns are costly for a concrete positive definite input. -/
theorem realize {V : Matrix (Fin n) (Fin h) ℂ} (hv : Vᴴ*V=1) (hd : ∀ i, 0 < d i)
    (hs : Strong (weighted V d) t L) (hl : 0 ≤ L) (hz : 0 < z)
    {H : Finset (Fin h)} (hr : n+H.card ≤ r+h) (hk : n=k+t) :
    ∃ (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef),
      tailEigenvalueSum A hA.1 r ≤ ∑ i ∈ Hᶜ, d i ∧
      ∀ S : Finset (Fin n), S.card=k → L/(1+z*L) ≤ (trace (setResidual A S)).re := by
  let w := fun i => ((d i)⁻¹+z)⁻¹
  let W := diagonal (fun i => (w i:ℂ))
  let E := V*W*Vᴴ
  let A := E+(z:ℂ)⁻¹ • (1-V*Vᴴ)
  have hw : W.PosSemidef := posSemidef_diagonal_iff.mpr fun i =>
    Complex.zero_le_real.mpr (inv_nonneg.mpr (add_nonneg (inv_nonneg.mpr (hd i).le) hz.le))
  have he : E.PosSemidef := hw.mul_mul_conjTranspose_same V
  have hx : ((z:ℂ)⁻¹ • (1-V*Vᴴ)).PosSemidef := (frame_complement hv).smul
    (by rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.mpr (inv_nonneg.mpr hz.le) :
      0 ≤ (z:ℂ)⁻¹)
  have hi : ridge (weighted V d) z * A = 1 := frame_inverse hv hd hz
  have ha : A.PosDef := (he.add hx).posDef_iff_det_ne_zero.mpr
    (Matrix.det_ne_zero_of_left_inverse hi)
  refine ⟨A,ha,?_,?_⟩
  · let W₀ := diagonal fun i => if i ∈ H then 0 else (w i:ℂ)
    let E₀ := V*W₀*Vᴴ
    have hw0 : W₀.PosSemidef := by
      apply posSemidef_diagonal_iff.mpr
      intro i
      split
      · exact le_rfl
      exact Complex.zero_le_real.mpr (inv_nonneg.mpr (add_nonneg (inv_nonneg.mpr (hd i).le) hz.le))
    have hw1 : (W-W₀).PosSemidef := by
      unfold W W₀
      rw [Matrix.diagonal_sub]
      apply posSemidef_diagonal_iff.mpr
      intro i
      split
      · rw [sub_zero]
        exact Complex.zero_le_real.mpr (inv_nonneg.mpr (add_nonneg (inv_nonneg.mpr (hd i).le) hz.le))
      rw [sub_self]
    have hr1 : (W-W₀).rank ≤ H.card := by
      apply rank_le_card_of_support_subset _ H
      rw [Function.support_subset_iff']
      intro i hi
      change i ∉ H at hi
      ext j
      simp [Matrix.row,W,W₀,diagonal_apply,hi]
    have heq : A-E₀ = V*(W-W₀)*Vᴴ+(z:ℂ)⁻¹ • (1-V*Vᴴ) := by
      unfold A E E₀
      rw [Matrix.mul_sub,Matrix.sub_mul,add_sub_right_comm]
    have hrk := frame_rank hv (z:ℂ)⁻¹
    rw [Fintype.card_fin] at hrk
    have hsub (X Y : Matrix (Fin n) (Fin n) ℂ) : (X+Y).rank ≤ X.rank+Y.rank := by
      rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
        mulVecLin_add]
      exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
        (Submodule.finrank_add_le_finrank_add_finrank _ _)
    have hr2 : (V*(W-W₀)*Vᴴ).rank ≤ H.card :=
      (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hr1)
    refine (tail_le_remainder ha.posSemidef (hw0.mul_mul_conjTranspose_same V)
      ?_ ?_).trans ?_
    · rw [show V*W₀*Vᴴ=E₀ from rfl,heq]
      exact (hw1.mul_mul_conjTranspose_same V).add hx
    · rw [show V*W₀*Vᴴ=E₀ from rfl,heq]
      exact (hsub _ _).trans (by omega)
    rw [trace_mul_comm,← Matrix.mul_assoc,hv,Matrix.one_mul,Matrix.trace_diagonal, Complex.re_sum]
    rw [← Finset.sum_add_sum_compl H,Finset.sum_eq_zero (fun i hi => by simp [hi]),zero_add]
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [ite_eq_right (Finset.mem_compl.mp hi),Complex.ofReal_re]
    have hh := hd i
    unfold w
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [mul_inv_cancel₀ hh.ne',mul_pos hh hz]
  intro S hS
  rw [residual_identity ha S,Matrix.inv_eq_left_inv hi]
  apply principal_bound (weighted_psd V hd) hs hz hl
  rw [Finset.card_compl,Fintype.card_fin,hS]
  omega

theorem repeated_witness {V : Matrix ι (Fin h) ℂ} {m e : ℕ}
    (hv : Vᴴ*V=1) (hd : ∀ i, 0 < d i)
    (hs : Strong (weighted V d) t L) (hl : 0 ≤ L) (hz : 0 < z) (hm : 0 < m)
    (hn : n=m*Fintype.card ι+e) {H : Finset (Fin h)} (hr : n+H.card ≤ r+h) (hk : n=k+t) :
    ∃ (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef),
      tailEigenvalueSum A hA.1 r ≤ ∑ i ∈ Hᶜ, d i ∧
      ∀ S : Finset (Fin n), S.card=k → (m*L)/(1+z*(m*L)) ≤ (trace (setResidual A S)).re := by
  let f := Fintype.equivOfCardEq (α:=Fin n) (β:=Labels ι m e) (by simpa [Labels] using hn)
  let U := Q ι m e * V
  let Y := U.submatrix f id
  have hy : Yᴴ*Y=1 := by
    unfold Y
    rw [conjTranspose_submatrix,← submatrix_mul _ _ id f id f.bijective,submatrix_id_id]
    unfold U
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (Q ι m e)ᴴ,isometry ι e hm,
      Matrix.one_mul,hv]
  have he : weighted Y d = (embed m e (weighted V d)).submatrix f f := by
    have hu : weighted U d = embed m e (weighted V d) := by
      unfold weighted U embed
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [← hu]
    unfold weighted Y
    rw [conjTranspose_submatrix,submatrix_mul _ _ f id f Function.bijective_id,
      submatrix_mul U (diagonal (fun i => (d i:ℂ)⁻¹)) f id id Function.bijective_id,submatrix_id_id]
  refine realize hy hd ?_ (mul_nonneg (Nat.cast_nonneg _) hl) hz hr hk
  rw [he]
  exact transport (amplify hs hm e) f

end
end RPC.Lift
