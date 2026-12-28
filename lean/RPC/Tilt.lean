module
public import RPC.ChargeLaw
@[expose] public section
/-! An input tilt with a determinant credit. We add only the positive
part of the desired normalized covariance increment. -/
namespace RPC.Tilt
open Proof Proof.Gaussian Matrix Finset Real
open scoped ComplexOrder
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X K D M W : Matrix ι ι ℂ}

lemma truncate (hX : X.PosSemidef) :
    ∃ D : Matrix ι ι ℂ, D.PosSemidef ∧ (1+D-(X+X)).PosSemidef ∧
      2^Fintype.card ι * X.det.re * exp (trace D).re ≤
        (1+D).det.re * exp (2*(trace X).re-Fintype.card ι) := by
  let U := hX.1.eigenvectorUnitary
  let x := hX.1.eigenvalues
  let d := fun i => max 0 (2*x i-1)
  have hd (i) : 0 ≤ d i := le_max_left _ _
  have he : inBasis U x = X := inBasis_self hX.1
  refine ⟨inBasis U d, inBasis_psd U d hd, ?_, ?_⟩
  · have h := inBasis_psd U (fun i => 1+d i-(x i+x i)) (fun i => by
      linarith [show 2*x i - 1 ≤ d i from le_max_right _ _])
    rw [inBasis_sub _ (fun i => 1+d i) (fun i => x i+x i),inBasis_add _ x x,
      inBasis_add _ (fun _ => 1) d,inBasis_one,he] at h
    exact h
  have hh (i) : 2*x i * exp (d i) ≤ (1+d i) * exp (2*x i-1) := by
    unfold d
    rcases le_total (2*x i-1) 0 with h|h
    · rw [max_eq_left h,exp_zero]
      linarith [add_one_le_exp (2*x i-1)]
    rw [max_eq_right h]
    exact le_of_eq (by ring)
  have h := prod_le_prod₀ (s:=univ) (fun i _ =>
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hX.eigenvalues_nonneg i))
      (exp_pos (d i)).le) (fun i _ => hh i)
  simp only [prod_mul_distrib,prod_const,card_univ,← exp_sum,sum_sub_distrib,
    ← Finset.mul_sum,sum_const,nsmul_eq_mul,mul_one] at h
  have he' := inBasis_add U (fun _ => 1) d
  rw [inBasis_one] at he'
  rw [← he']
  rw [← he,trace_inBasis,trace_inBasis,det_inBasis,det_inBasis,Complex.ofReal_re,
    Complex.ofReal_re]
  exact h

lemma contract (hK : K.PosSemidef) (hD : D.PosSemidef) (hk : (D-K).PosSemidef) :
    (1+D).det.re ≤ (1+K).det.re * exp ((trace D).re-(trace K).re) := by
  let B := 1+K
  have hb : B.PosDef := PosDef.one.add_posSemidef hK
  have hu : (1-B⁻¹).PosSemidef := by
    have hp := (hK.add (posSemidef_self_mul_conjTranspose K)).mul_mul_conjTranspose_same B⁻¹
    rw [hb.inv.1.eq,hK.1.eq,show K + K*K = B*K by unfold B; rw [Matrix.add_mul,Matrix.one_mul],
      ← Matrix.mul_assoc,pd_inv_mul hb,Matrix.one_mul, show K=B-1 by unfold B; abel,
      Matrix.sub_mul,pd_mul_inv hb,Matrix.one_mul] at hp
    exact hp
  have hh := trace_mul_mono_left hk hu
  have ht : (trace (B⁻¹*(1+D))).re-Fintype.card ι ≤ (trace D).re-(trace K).re := by
    rw [Matrix.one_mul,trace_sub,Complex.sub_re] at hh
    rw [show 1+D = B + (D-K) by unfold B; abel, Matrix.mul_add, pd_inv_mul hb,
      trace_add,trace_one,Complex.add_re,Complex.natCast_re]
    linarith
  exact (det_tangent hb (PosSemidef.one.add hD)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) (Complex.lt_def.mp hb.det_pos).1.le)

variable {n : ℕ}

lemma normalize (hw : W.PosDef) (hm : M.PosDef) :
    ∃ Z X : Matrix ι ι ℂ, X.PosSemidef ∧ Zᴴ * W * Z = 1 ∧ Z * X * Zᴴ = M ∧
      (trace X).re = (trace (W*M)).re ∧ X.det.re = W.det.re*M.det.re := by
  obtain ⟨C,hC,he⟩ := psd_factor hw.posSemidef
  have hp : C.PosDef := hC.posDef_iff_det_ne_zero.mpr (by
    intro hz
    have hd := hw.det_pos.ne'
    rw [← he,det_mul,hz,zero_mul] at hd
    exact hd rfl)
  refine ⟨C⁻¹,Cᴴ*M*C,hm.posSemidef.conjTranspose_mul_mul_same C,?_,?_,?_,?_⟩
  · rw [hp.inv.1.eq,← he,← Matrix.mul_assoc,pd_inv_mul hp,Matrix.one_mul,pd_mul_inv hp]
  · rw [hp.inv.1.eq,hC.1.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,pd_inv_mul hp,Matrix.one_mul,
      Matrix.mul_assoc,pd_mul_inv hp,Matrix.mul_one]
  · rw [hC.1.eq,trace_mul_cycle,he]
  rw [hC.1.eq,det_mul,det_mul,mul_right_comm,← det_mul,he,← det_mul,det_mul_re hw.posSemidef]

theorem lift {L : Matrix ι (Fin n) ℂ} {U : Matrix (Fin n) ι ℂ}
    (hl : L*U=1) (hu : (W-Uᴴ*U).PosSemidef) (hw : W.PosDef) (hm : M.PosDef)
    (ht : (trace (W*M)).re ≤ Fintype.card ι) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.PosSemidef ∧
      (L*(1+H)*Lᴴ-(M+M)).PosSemidef ∧
      2^Fintype.card ι * (W.det.re*M.det.re) * exp (trace H).re ≤
        (1+H).det.re * exp (Fintype.card ι) := by
  obtain ⟨Z,X,hx,hz,hzm,hxt,hxd⟩ := normalize hw hm
  obtain ⟨D,hd,hdom,hcost⟩ := truncate hx
  obtain ⟨R,hr,he⟩ := psd_factor hd
  let J := U*Z
  have hj : (1-Jᴴ*J).PosSemidef := by
    have h := hu.conjTranspose_mul_mul_same Z
    rw [Matrix.mul_sub,Matrix.sub_mul,hz,← Matrix.mul_assoc Zᴴ,Matrix.mul_assoc (Zᴴ*Uᴴ),
      ← conjTranspose_mul] at h
    exact h
  let F := J*R
  let H := F*Fᴴ
  have hk : (D-Fᴴ*F).PosSemidef := by
    have h := hj.conjTranspose_mul_mul_same R
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hr.1.eq,he,← Matrix.mul_assoc R,
      Matrix.mul_assoc (R*Jᴴ)] at h
    unfold F
    rwa [conjTranspose_mul,hr.1.eq]
  have hh : H.PosSemidef := posSemidef_self_mul_conjTranspose F
  refine ⟨H,hh,?_,?_⟩
  · have hjl : L*J=Z := by unfold J; rw [← Matrix.mul_assoc,hl,Matrix.one_mul]
    have hb : (L*Lᴴ-Z*Zᴴ).PosSemidef := by
      have h := (posSemidef_self_mul_conjTranspose (L-Z*Jᴴ))
      have h2 := hj.mul_mul_conjTranspose_same Z
      have heq : (L-Z*Jᴴ)*(L-Z*Jᴴ)ᴴ + Z*(1-Jᴴ*J)*Zᴴ = L*Lᴴ-Z*Zᴴ := by
        rw [conjTranspose_sub,conjTranspose_mul Z Jᴴ,conjTranspose_conjTranspose,
          Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,← Matrix.mul_assoc L,hjl,
          Matrix.mul_assoc Z Jᴴ Lᴴ,← conjTranspose_mul,hjl,Matrix.mul_sub,Matrix.mul_one,
          Matrix.sub_mul,Matrix.mul_assoc Z Jᴴ (J*Zᴴ),← Matrix.mul_assoc Jᴴ,← Matrix.mul_assoc Z]
        abel
      rw [← heq]
      exact h.add h2
    have h3 := hdom.mul_mul_conjTranspose_same Z
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hzm] at h3
    have h4 := hb.add h3
    have h5 : L*H*Lᴴ = Z*D*Zᴴ := by
      have he' : L*F=Z*R := by unfold F; rw [← Matrix.mul_assoc,hjl]
      unfold H
      rw [← Matrix.mul_assoc L, Matrix.mul_assoc (L*F),← conjTranspose_mul,he',
        conjTranspose_mul,hr.1.eq,← Matrix.mul_assoc,Matrix.mul_assoc Z R R,he]
    rw [Matrix.mul_add,Matrix.add_mul, Matrix.mul_one,h5]
    convert h4 using 1
    abel
  have hb := contract (posSemidef_conjTranspose_mul_self F) hd hk
  rw [det_one_add_mul_comm,trace_mul_comm Fᴴ] at hb
  rw [hxd,hxt] at hcost
  apply le_of_mul_le_mul_right _ (exp_pos ((trace D).re-(trace H).re))
  rw [mul_assoc,← exp_add,show (trace H).re + ((trace D).re-(trace H).re) = (trace D).re by ring,
    mul_right_comm (1+H).det.re (exp _)]
  refine hcost.trans ((mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans ?_)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith))
    (mul_nonneg (Complex.lt_def.mp (PosDef.one.add_posSemidef hh).det_pos).1.le (exp_pos _).le)

end
end RPC.Tilt
