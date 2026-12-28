module

public import Proof.TailBound
public import RPC.Scalar

@[expose] public section

/-! Exponential control in a single adaptive run. Only the initial determinant
    estimate at time 2r comes from the older analysis. -/
open Matrix Real Proof
open scoped ComplexOrder
namespace RPC
noncomputable section
variable {n r : ℕ} {A R : Matrix (Fin n) (Fin n) ℂ} {τ ε t : ℝ}

lemma damped_bounds (hR : R.PosSemidef) (ht : 0 ≤ t) (i : Fin n) :
    (damped t R i i).re ≤ (R i i).re ∧
    (R i i).re - (damped t R i i).re ≤ t * ((R*R) i i).re := by
  let v := hR.1.eigenvalues
  let U := hR.1.eigenvectorUnitary
  let f := fun i => v i / (1 + t*v i)
  have hv : ∀ i, 0 ≤ v i := hR.eigenvalues_nonneg
  have h1 := inBasis_psd U (fun j => v j - f j) (fun j =>
    sub_nonneg.mpr (div_le_self (hv j) (le_add_of_nonneg_right (mul_nonneg ht (hv j)))))
  have h2 := inBasis_psd U (fun j => t*(v j*v j) - (v j - f j)) (by
    intro j
    have h := hv j
    have hp : 0 < 1 + t*v j := by positivity
    dsimp only [f]
    field_simp
    nlinarith [show 0 ≤ t^2 * v j^3 by positivity])
  have hvR : inBasis U v = R := inBasis_self hR.1
  have hf : inBasis U f = damped t R := (damped_spectral hR ht).symm
  rw [inBasis_sub, hvR, hf] at h1
  rw [inBasis_sub, inBasis_smul, inBasis_mul, inBasis_sub, hvR, hf] at h2
  have l := re_diag_nonneg h1 i
  have u := re_diag_nonneg h2 i
  simp only [Matrix.sub_apply, Complex.sub_re, Matrix.smul_apply, smul_eq_mul,
    Complex.re_ofReal_mul] at l u
  exact ⟨sub_nonneg.mp l, sub_nonneg.mp u⟩

def Z (r : ℕ) (ε τ : ℝ) (R : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  potential (r/τ) R * gate r ε τ (trace R).re

def failure (ε τ : ℝ) (R : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  if (1+ε)*τ < (trace R).re then 1 else 0

lemma Z_nonneg (hR : R.PosSemidef) (ht : 0 < τ) :
    0 ≤ Z r ε τ R :=
  mul_nonneg (potential_pos hR (by positivity)).le (gate_nonneg ..)

lemma Z_large (hR : R.PosSemidef) (hr : 1 ≤ r) (ht : 0 < τ)
    (he : 0 < ε) (he1 : ε ≤ 1) (hτ : tailEigenvalueSum R hR.1 r ≤ τ)
    (h : 9*τ ≤ 4*(trace R).re) :
    expectation (Z r ε τ) 1 R ≤ (1-ε/9) * Z r ε τ R := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
  have hT : 0 < (trace R).re := by linarith
  have h0 : R ≠ 0 := by intro h'; simp [h'] at hT
  let H := gate r ε τ (trace R).re
  have hH : 0 ≤ H := gate_nonneg ..
  have hmono : expectation (Z r ε τ) 1 R ≤ H * expectation (potential (r/τ)) 1 R := by
    rw [← expectation_scale _ _ _ hR]
    refine expectation_mono hR (fun X hX hRX => ?_) _
    have htr := re_trace_nonneg hRX
    rw [trace_sub, Complex.sub_re] at htr
    rw [Z, mul_comm]
    exact mul_le_mul_of_nonneg_right (gate_mono hr' he ht (sub_nonneg.mp htr))
      (potential_pos hX (by positivity)).le
  apply hmono.trans
  rw [expectation_potential_one hR (by positivity) h0, Z,
    ← mul_div_assoc, div_le_iff₀ hT]
  have hl : (trace (damped (r/τ) R)).re ≤ (1-ε/9)*(trace R).re := by
    have hd := trace_damped_le_two hR hr ht hτ
    nlinarith [mul_le_mul_of_nonneg_right he1 hT.le]
  have hx := mul_le_mul_of_nonneg_left hl (mul_nonneg hH
    (potential_pos hR (show 0 ≤ (r:ℝ)/τ by positivity)).le)
  dsimp only [H] at *
  linarith only [hx]

lemma Z_small (hR : R.PosSemidef) (hr : 1 ≤ r) (ht : 0 < τ)
    (he : 0 < ε) (hτ : tailEigenvalueSum R hR.1 r ≤ τ)
    (hlive : (1+ε)*τ < (trace R).re) (h : 4*(trace R).re ≤ 9*τ) :
    expectation (Z r ε τ) 1 R ≤ (1-ε/9) * Z r ε τ R := by
  let T := (trace R).re
  let x := T-τ
  let a := ε*τ/x
  let b := 2*(r:ℝ)/x
  let P := potential (r/τ) R
  let H := gate r ε τ T
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
  have hT : 0 < T := by dsimp only [T]; nlinarith
  have hx : 0 < x := by dsimp only [x,T]; nlinarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hP : 0 ≤ P := (potential_pos hR (by positivity)).le
  have hH : 0 ≤ H := gate_nonneg ..
  have h0 : R ≠ 0 := by intro h'; simp [T,h'] at hT
  have hterm (i : Fin n) :
      (R i i).re * Z r ε τ (pivotStep R i) ≤
        P*H*((R i i).re - a*((R i i).re - (damped b R i i).re)/2) := by
    have hd := re_diag_nonneg hR i
    have hp := (damped_bounds hR (show 0 ≤ (r:ℝ)/τ by positivity) i).1
    have hq := re_diag_nonneg (damped_psd hR hb.le) i
    have hu := trace_pivotStep_re_le hR i
    have hw := weighted_trace_pivot hR i
    have hdrop : (R i i).re - (damped b R i i).re ≤
        b * ((R i i).re * (T - (trace (pivotStep R i)).re)) := by
      rw [mul_sub, hw]
      exact (damped_bounds hR hb.le i).2.trans_eq (by dsimp [T]; ring)
    have hg := gate_step hr' he ht hlive hu hd hq hdrop
    rw [Z, ← mul_assoc, diag_mul_potential_pivot hR (by positivity)]
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hp (gate_nonneg ..)).trans hg) hP
  have htr : (trace (damped b R)).re ≤ x/2+τ := by
    refine (trace_damped_le_tail hR hb r).trans (add_le_add ?_ hτ)
    dsimp only [b]
    exact le_of_eq (by field_simp)
  have hsum : T - a * (T - (trace (damped b R)).re)/2 ≤ (1-ε/9)*T := by
    have hh := mul_le_mul_of_nonneg_left
      (show x/2 ≤ T - (trace (damped b R)).re from by dsimp only [x] at *; linarith) ha
    have heq : a*(x/2) = ε*τ/2 := by unfold a; field_simp
    have h4 : 4*T ≤ 9*τ := h
    nlinarith [mul_le_mul_of_nonneg_left h4 he.le]
  rw [expectation.eq_2, ite_eq_right h0]
  simp only [expectation.eq_1, div_mul_eq_mul_div, ← Finset.sum_div]
  refine (div_le_iff₀ hT).mpr ?_
  refine (Finset.sum_le_sum (fun i _ => hterm i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← re_trace_eq_sum_diag, ← re_trace_eq_sum_diag]
  refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg hP hH)).trans_eq ?_
  change P*H*((1-ε/9)*T) = (1-ε/9)*(P*H)*T
  ring

lemma Z_step (hR : R.PosSemidef) (hr : 1 ≤ r) (ht : 0 < τ)
    (he : 0 < ε) (he1 : ε ≤ 1) (hτ : tailEigenvalueSum R hR.1 r ≤ τ) :
    expectation (Z r ε τ) 1 R ≤ (1-ε/9) * Z r ε τ R := by
  by_cases hs : (1+ε)*τ < (trace R).re
  · rcases le_total (9*τ) (4*(trace R).re) with h | h
    · exact Z_large hR hr ht he he1 hτ h
    exact Z_small hR hr ht he hτ hs h
  have hw : ∀ X : Matrix (Fin n) (Fin n) ℂ, (R-X).PosSemidef → Z r ε τ X = 0 := by
    intro X hRX
    have htr := re_trace_nonneg hRX
    rw [trace_sub, Complex.sub_re] at htr
    rw [Z, gate, ite_eq_right (by linarith), mul_zero]
  rw [hw R (by simpa using PosSemidef.zero), mul_zero]
  suffices expectation (Z r ε τ) 1 R ≤ expectation (fun _ => 0) 1 R by
    simpa [expectation] using this
  exact expectation_mono hR (fun X _ hRX => (hw X hRX).le) 1

end
end RPC
