module
public import RPC.Amplify
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
@[expose] public section
/-! A flat isometry in every admissible dimension using the discrete Fourier matrix. -/
namespace RPC.Selection
open Matrix Proof Finset Complex
open scoped ComplexOrder ComplexConjugate
noncomputable section
variable {n h t : ℕ}

def phase (n j : ℕ) := exp (2 * Real.pi * I * j / n)

lemma phase_pow (hn : 0 < n) (j : ℕ) : phase n j ^ n = 1 := by
  unfold phase
  have h0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← exp_natCast_mul,mul_div_cancel₀ _ h0,mul_comm,exp_natCast_mul,exp_two_pi_mul_I,one_pow]

lemma phase_one (n j : ℕ) : conj (phase n j)*phase n j = 1 := by
  unfold phase
  rw [← exp_conj,← exp_add]
  have hh : conj (2:ℂ) = 2 := by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
  simp [map_div₀,hh,conj_I]
  rw [neg_div,neg_add_cancel,exp_zero]

lemma phase_sep (hn : 0 < n) {i j : ℕ} (hij : i < j) (hj : j < n) :
    phase n i ≠ phase n j := by
  intro he
  have hx : phase n (j-i)=1 := by
    unfold phase
    rw [Nat.cast_sub hij.le,mul_sub,sub_div,exp_sub]
    change phase n j/phase n i=1
    rw [he,phase,div_self (exp_ne_zero _)]
  have hd := (exp_two_pi_mul_I_mul_div_eq_one_iff hn.ne').mp hx
  have := Nat.le_of_dvd (by omega : 0 < j-i) hd
  omega

theorem flat_frame (hn : 0 < n) (hh : h ≤ n) :
    ∃ V : Matrix (Fin n) (Fin h) ℂ, Vᴴ*V=1 ∧
      ∀ i, (V*Vᴴ) i i = ((h:ℂ)/n) := by
  let z : ℂ := (Real.sqrt (n:ℝ) : ℂ)⁻¹
  have hz : conj z * z = (n:ℂ)⁻¹ := by
    unfold z
    rw [map_inv₀,conj_ofReal,← mul_inv,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    simp
  let V : Matrix (Fin n) (Fin h) ℂ := Matrix.of fun i j => z*(phase n j.val)^i.val
  have term (i : Fin n) (j k : Fin h) :
      conj (V i j) * V i k = (n:ℂ)⁻¹ * (conj (phase n j.val)*phase n k.val)^i.val := by
    rw [← hz,mul_pow]
    simp only [V,Matrix.of_apply,map_mul,map_pow]
    ring
  have diag (i : Fin n) (j : Fin h) : conj (V i j) * V i j = (n:ℂ)⁻¹ := by
    rw [term,phase_one,one_pow,mul_one]
  refine ⟨V,?_,?_⟩
  · ext j k : 1
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply,Complex.star_def]
    by_cases hj : j=k
    · subst k
      simp only [diag,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (by exact_mod_cast hn.ne')
    have he : phase n j.val ≠ phase n k.val := by
      rcases lt_or_gt_of_ne (show j.val ≠ k.val from fun a => hj (Fin.ext a)) with h1|h1
      · exact phase_sep hn h1 (k.isLt.trans_le hh)
      exact Ne.symm (phase_sep hn h1 (j.isLt.trans_le hh))
    let u := conj (phase n j.val)*phase n k.val
    have h1 : u ≠ 1 := by
      intro hh'
      exact he (mul_left_cancel₀ (show conj (phase n j.val) ≠ 0 from
        left_ne_zero_of_mul_eq_one (phase_one _ _)) ((phase_one _ _).trans hh'.symm))
    have h2 : u^n=1 := by
      unfold u
      rw [mul_pow,← map_pow,phase_pow hn,phase_pow hn,map_one,one_mul]
    simp only [term,← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => u^i),geom_sum_eq h1,h2,sub_self,zero_div,
      mul_zero,Matrix.one_apply_ne hj]
  intro i
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply,Complex.star_def]
  simp_rw [mul_comm (V i _) (conj (V i _)),diag]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv]

lemma harmonic_trace {A : Matrix (Fin t) (Fin t) ℂ} (ha : A.PosDef) {d : ℝ}
    (hd : 0 < d) (ht : (trace A).re ≤ t*d) : (t:ℝ)/d ≤ (trace A⁻¹).re := by
  let U := ha.1.eigenvectorUnitary
  let v := ha.1.eigenvalues
  have hv (i) : 0 < v i := ha.eigenvalues_pos i
  have hh : inBasis U v = A := inBasis_self ha.1
  rw [← hh,trace_inBasis] at ht
  rw [← hh,inBasis_inv _ _ (fun i => (hv i).ne'),trace_inBasis,div_le_iff₀ hd,mul_comm]
  have h := harmonic univ (fun i => (v i)⁻¹) v hd (fun i _ => (hv i).le)
    (fun i _ => (inv_mul_cancel₀ (hv i).ne').ge) (by simpa using ht)
  simpa using h

lemma flat_strong {V : Matrix (Fin n) (Fin h) ℂ}
    (hv : ∀ i, (V*Vᴴ) i i = ((h:ℂ)/n)) (hn : 0 < n) (hh : 0 < h) (t : ℕ) :
    Lift.Strong (Lift.weighted V (fun _ => 1)) t ((t:ℝ)/(h/(n:ℝ))) := by
  have hw : Lift.weighted V (fun _ => 1) = V*Vᴴ := by simp [Lift.weighted]
  rw [hw]
  intro f hdet
  have hp := ((posSemidef_self_mul_conjTranspose V).submatrix f).posDef_iff_det_ne_zero.mpr hdet
  apply harmonic_trace hp (by positivity)
  simp [Matrix.trace,Matrix.diag,hv,← Complex.ofReal_natCast,← Complex.ofReal_div]
end
end RPC.Selection
