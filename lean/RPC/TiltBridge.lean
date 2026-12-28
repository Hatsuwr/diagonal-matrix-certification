/-
Adapted in part from Ezzeri Esa, Proof/ConditionalMean and
Proof/GaussianCovariance, Apache-2.0. The right inverse acts directly
on Gaussian input space and allows two distinct ridge scales.
-/
module
public import RPC.TiltIntegral
@[expose] public section
namespace RPC.Tilt
open Proof Proof.Gaussian Matrix Real MeasureTheory Finset
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {A V H M : Matrix (Fin n) (Fin n) ℂ} {S : Finset (Fin n)}
  {ξ t : ℝ}

def ridge (A : Matrix (Fin n) (Fin n) ℂ) (ξ : ℝ) :=
  A * (A+(ξ:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹

lemma right_inverse (hA : A.PosSemidef) (hp : (principal A S).PosDef)
    (hV : V * Vᴴ = ridge A ξ) (hξ : 0 < ξ) (ht : ξ ≤ t) :
    ∃ U : Matrix (Fin n) S ℂ, V.submatrix ((↑) : S → Fin n) id * U = 1 ∧
      (meanWeight A S t-Uᴴ*U).PosSemidef := by
  let B := ridge A ξ
  let H := A + (ξ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  let P := columns (1 : Matrix (Fin n) (Fin n) ℂ) S
  let K := (principal A S)⁻¹
  let X := extensionMatrix A S
  let Y := H * P * K
  have hB : B.PosSemidef := by
    unfold B ridge
    rw [ridge_spectral hA hξ]
    exact inBasis_psd _ _ fun i => div_nonneg (hA.eigenvalues_nonneg i)
      (add_nonneg (hA.eigenvalues_nonneg i) hξ.le)
  have hH : H.PosDef :=
    PosDef.posSemidef_add hA (PosDef.one.smul (Complex.zero_lt_real.mpr hξ))
  have hBH : B * H = A := by
    change A * H⁻¹ * H = A
    rw [Matrix.mul_assoc, pd_inv_mul hH, Matrix.mul_one]
  have hP : ∀ D : Matrix (Fin n) (Fin n) ℂ, D * P = columns D S :=
    fun D => mul_submatrix_one (Equiv.refl _) ((↑) : S → Fin n) D
  have hP' : ∀ D : Matrix (Fin n) S ℂ,
      Pᴴ * D = D.submatrix ((↑) : S → Fin n) id := by
    intro D
    unfold P
    rw [columns_adjoint isHermitian_one]
    exact one_submatrix_mul _ (Equiv.refl _) D
  have hBY : B * Y = X := by
    unfold Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBH, hP]
    rfl
  have hPX : Pᴴ * X = 1 := (hP' X).trans (extension_rows hp)
  have hy : Y = X + (ξ : ℂ) • (P * K) := by
    unfold Y H
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_mul, hP A, Matrix.smul_mul]
    rfl
  have hyy : Yᴴ * (B * Y) = meanWeight A S ξ := by
    rw [hBY, hy, conjTranspose_add, conjTranspose_smul, conjTranspose_mul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hPX, Matrix.mul_one]
    have hk : Kᴴ = K := hp.inv.1.eq
    rw [hk, Complex.star_def, Complex.conj_ofReal]
    rfl
  refine ⟨Vᴴ*Y,?_,?_⟩
  · change (V * (Vᴴ * Y)).submatrix ((↑) : S → Fin n) id = 1
    rw [← hP',← Matrix.mul_assoc V,hV]
    change Pᴴ*(B*Y) = 1
    rw [hBY,hPX]
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc V,hV,hyy,meanWeight,meanWeight,add_sub_add_left_eq_sub,← sub_smul,← Complex.ofReal_sub]
  exact hp.inv.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ht))

lemma tilt_factor (hH : H.PosSemidef) :
    ∃ (T : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℝ),
      T * Tᴴ = 1 + H ∧ 1 ≤ ‖T.det‖ ^ 2 ∧ (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = (trace H).re ∧
      ∀ z, energy (T *ᵥ z) = energy z + ∑ i, a i * ‖z i‖ ^ 2 := by
  let U := hH.1.eigenvectorUnitary
  let a := hH.1.eigenvalues
  have he : inBasis U a = H := inBasis_self hH.1
  have hp : ∀ i, 1 ≤ 1 + a i := fun i => le_add_of_nonneg_right (hH.eigenvalues_nonneg i)
  have h0 : ∀ i, 0 ≤ 1 + a i := fun i => zero_le_one.trans (hp i)
  refine ⟨factor U (fun i => 1 + a i), a, ?_, ?_, hH.eigenvalues_nonneg, ?_, ?_⟩
  · rw [factor_cov U h0, inBasis_add _ (fun _ => 1) a, inBasis_one, he]
  · rw [← jacobian, factor_cov U h0, det_inBasis, Complex.ofReal_re]
    exact Finset.one_le_prod₀ (fun i _ => hp i)
  · rw [← trace_inBasis U, he]
  · intro z
    rw [factor_energy U h0, energy, ← Finset.sum_add_distrib]
    simp only [add_mul, one_mul]


theorem local_bound (hA : A.PosSemidef) (hp : (principal A S).PosDef)
    (hV : V * Vᴴ = ridge A ξ) (hξ : 0 < ξ) (ht : ξ ≤ t)
    (hi : Integrable (moment V S)) (hs : S.card = r)
    (hm : (principal M S).PosDef)
    (htr : (trace (meanWeight A S t * principal M S)).re ≤ r) :
    4^r * ((meanWeight A S t).det.re * (principal M S).det.re) *
      (∏ i ∈ S, (M i i).re) * π^n ≤ exp (79/50*r) * ∫ z, moment V S z := by
  obtain ⟨U,hl,hu⟩ := right_inverse hA hp hV hξ ht
  obtain ⟨H,hh,hd,hc⟩ := lift hl hu (meanWeight_pd hp (hξ.trans_le ht)) hm
    (by rwa [Fintype.card_coe,hs])
  rw [Fintype.card_coe,hs] at hc
  obtain ⟨T,a,hT,hj,_,ha,he⟩ := tilt_factor hh
  let L : Matrix S (Fin n) ℂ := V.submatrix ((↑) : S → Fin n) id
  have hw (i) (hi : i ∈ S) : 0 < 2*(M i i).re ∧ 2*(M i i).re ≤ energy ((V*T) i) := by
    let j : S := ⟨i,hi⟩
    refine ⟨mul_pos (by norm_num) (Complex.lt_def.mp (hm.diag_pos (i:=j))).1,?_⟩
    change 2*(principal M S j j).re ≤ energy ((L*T) j)
    have h := (Complex.le_def.mp (hd.diag_nonneg (i:=j))).1
    rw [row_energy,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc L T Tᴴ,hT]
    rw [Matrix.sub_apply,Matrix.add_apply,Complex.sub_re,Complex.add_re] at h
    change 0 ≤ ((L*(1+H)*Lᴴ : Matrix S S ℂ) j j).re - ((principal M S j j).re + (principal M S j j).re) at h
    linarith
  have hj' : 0 < ‖T.det‖^2 := zero_lt_one.trans_le hj
  have hk := change hi hj' he hw hs (b:=(trace H).re+r*(29/50))
    (by rw [ha]; gcongr; exact gamma_bound)
  rw [prod_mul_distrib,prod_const,hs,← jacobian,hT] at hk
  have hpos : 0 < (1+H).det.re := (Complex.lt_def.mp (PosDef.one.add_posSemidef hh).det_pos).1
  have hp' : 0 ≤ ∏ i ∈ S, (M i i).re := Finset.prod_nonneg fun i hi =>
    (Complex.le_def.mp (hm.posSemidef.diag_nonneg (i:=⟨i,hi⟩))).1
  have h := mul_le_mul hc hk (by positivity)
    (mul_nonneg hpos.le (exp_pos _).le)
  apply le_of_mul_le_mul_right _ (mul_pos hpos (exp_pos (trace H).re))
  rw [show (4:ℝ)^r = 2^r*2^r by rw [← mul_pow];norm_num]
  refine le_trans (le_of_eq (by ring)) (h.trans_eq ?_)
  rw [show 79/50*(r:ℝ) = r+r*(29/50) by ring,exp_add (r:ℝ),exp_add (trace H).re]
  ring

end
end RPC.Tilt
