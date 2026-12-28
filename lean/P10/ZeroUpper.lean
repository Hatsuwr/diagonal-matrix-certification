module

public import P10.ZeroModel

@[expose] public section

/-! Residual capture and reference leakage. Each column of the range
projector is restricted to the residual coordinates. A bound on all such
Rayleigh quotients gives an explicit bound proportional to leakage. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge UpperResidual
open scoped ComplexOrder
namespace P10.Zero

variable {I : Type} [Fintype I] [DecidableEq I]

def theta (Q : Matrix I I ℂ) (T : Finset I) := (Q * keepProjection T).trace.re

theorem outside_idem (T : Finset I) :
    keepProjection T * keepProjection T = keepProjection T := by
  rw [keepProjection,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i ∈ T <;> simp [keepFactor,h]

theorem theta_formula (Q : Matrix I I ℂ) (T : Finset I) :
    theta Q T = ∑ i ∈ univ \ T, (Q i i).re := by
  rw [theta,keepProjection,Matrix.trace,Complex.re_sum]
  simp only [Matrix.diag_apply,Matrix.mul_diagonal]
  rw [← show univ.filter (fun i => i ∉ T) = univ \ T by ext; simp,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ T <;> simp [keepFactor,h]

theorem Proj.total {Q : Matrix I I ℂ} {r : ℕ} (hq : Proj r Q) (T : Finset I) :
    theta Q T + (∑ i ∈ T, (Q i i).re) = Q.rank := by
  rw [theta_formula,sum_sdiff (subset_univ T),← Capture.trace_rank Q hq.idem,Matrix.trace,Complex.re_sum]
  rfl

theorem Proj.theta_bounds {Q : Matrix I I ℂ} {r : ℕ} (hq : Proj r Q) (T : Finset I) :
    0 ≤ theta Q T ∧ theta Q T ≤ (r : ℝ) := by
  have h₀ (S : Finset I) : 0 ≤ ∑ i ∈ S, (Q i i).re :=
    sum_nonneg fun i _ => (Capture.qinterval Q hq.herm hq.idem i).1
  exact ⟨by rw [theta_formula]; exact h₀ _,
    (le_add_of_nonneg_right (h₀ T)).trans ((hq.total T).le.trans (Nat.cast_le.mpr hq.rk))⟩

omit [DecidableEq I] in
theorem trace_quadratic (A V : Matrix I I ℂ) :
    (Vᴴ * A * V).trace.re =
      ∑ j, (star (fun i => V i j) ⬝ᵥ A *ᵥ (fun i => V i j)).re := by
  rw [Matrix.mul_assoc,Matrix.trace,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply,dotProduct]
  simp only [Matrix.conjTranspose_apply,Pi.star_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct]

variable {d : I → ℝ} {T : Finset I} {c : ℝ} {A Q : Matrix I I ℂ}

theorem residual_projection (hA : Input d A) (hi : Isolated A T)
    {r : ℕ} (hq : Proj r Q) (L : ℝ)
    (hl : ∀ x : I → ℂ, (∀ i ∈ T, x i = 0) →
      (star x ⬝ᵥ A *ᵥ x).re ≤ L * (star x ⬝ᵥ x).re) :
    (Q*(A-keep d T)).trace.re ≤ L * theta Q T := by
  let W := keepProjection T
  let V := W*Q
  have hW : Wᴴ = W := keepProjection_h T
  have hWW : W*W = W := outside_idem T
  have hc : A-keep d T = W*A*W := by
    rw [keep,clean_residual_compress A hA.psd.isHermitian d T hA.diag hi,keepProjection_h]
  have he (X : Matrix I I ℂ) : (Vᴴ*X*V).trace = (Q*(W*X*W)).trace := by
    calc
      _ = (Q*(W*X*W)*Q).trace := by
        simp only [V,conjTranspose_mul,hq.herm.eq,hW,Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hq.idem]
  have hh : (Vᴴ*A*V).trace.re ≤ L * (Vᴴ*1*V).trace.re := by
    rw [trace_quadratic,trace_quadratic,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [Matrix.one_mulVec]
    apply hl
    intro i h
    simp [V,W,keepProjection,keepFactor,h,Matrix.diagonal_mul]
  rwa [he,he,mul_one,hWW,← hc] at hh

theorem keep_projection (h : Top d T c) (hq : Proj T.card Q) :
    (Q*keep d T).trace.re ≤ gamma d T - c * ((T.card : ℝ)-Q.rank+theta Q T) := by
  have htr : (Q*keep d T).trace.re = ∑ i ∈ T, d i * (Q i i).re := by
    rw [show keep d T = diagR (fun i => if i ∈ T then d i else 0) by rfl,trace_diag,
      Capture.diagMass]
    simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  have hbound : ∑ i ∈ T, d i * (Q i i).re ≤ ∑ i ∈ T, (d i - c*(1-(Q i i).re)) := by
    refine sum_le_sum fun i hi => ?_
    have hw := mul_nonneg (sub_nonneg.mpr (h.inside i hi))
      (sub_nonneg.mpr (Capture.qinterval Q hq.herm hq.idem i).2)
    nlinarith
  rw [htr,← hq.total T,gamma]
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hbound
  linarith

theorem capture_leakage (h : Top d T c) (hA : Input d A) (hi : Isolated A T)
    (hq : Proj T.card Q) (L : ℝ)
    (hl : ∀ x : I → ℂ, (∀ i ∈ T, x i = 0) →
      (star x ⬝ᵥ A *ᵥ x).re ≤ L * (star x ⬝ᵥ x).re) :
    (Q*A).trace.re ≤ gamma d T - c * ((T.card : ℝ)-Q.rank) + (L-c)*theta Q T := by
  have hp := residual_projection hA hi hq L hl
  rw [mul_sub,Matrix.trace_sub,Complex.sub_re] at hp
  linarith [keep_projection h hq]

/-- If no dangerous mask can be hidden on this support, the fixed top
diagonal approximation is optimal. Ties are allowed. -/
theorem keep_success (h : Top d T c) (hA : Input d A) {H : Mask I}
    (hsub : Within A H) (hsafe : ¬ Dangerous d T c H) :
    Success T.card A (keep d T) := by
  have hi := isolated_of_no_top h hA hsub (fun ht => hsafe (.inl ht))
  rw [Success,keep_loss h hA hi,← hA.trace h,capture_test A hA.psd]
  intro Q hq
  have hl (x : I → ℂ) (hx : ∀ i ∈ T, x i = 0) :
      (star x ⬝ᵥ A *ᵥ x).re ≤ c * (star x ⬝ᵥ x).re := by
    exact le_of_not_gt fun hh => hsafe (.inr ⟨A,hA,hi,hsub,x,hx,hh⟩)
  have he := capture_leakage h hA hi hq c hl
  rw [sub_self,zero_mul,add_zero] at he
  exact he.trans (sub_le_self _ (mul_nonneg h.c_nn (sub_nonneg.mpr (Nat.cast_le.mpr hq.rk))))

end P10.Zero
#print axioms P10.Zero.capture_leakage
#print axioms P10.Zero.keep_success
