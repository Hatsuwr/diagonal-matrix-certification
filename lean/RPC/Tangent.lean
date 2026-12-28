module
public import RPC.Profile
@[expose] public section
/-! An exact finite block of r steps, with freely chosen tangent height. -/
namespace RPC.Block
open Proof Matrix Real Finset
open scoped ComplexOrder
noncomputable section
variable {n r k : ℕ} {A R : Matrix (Fin n) (Fin n) ℂ} {τ e v a c : ℝ} {f g : ℝ → ℝ}

lemma tangent_step (hA : A.PosSemidef) (hr : 1 ≤ r)
    (ht : 0 < τ) (heq : tailEigenvalueSum A hA.1 r = τ)
    (he : 1 < e) (ha : a = 2*e/(e+1)*τ) (hc : 1 ≤ c)
    (hc' : c^2 * (1-(1-1/e^2)/r) ≤ 1) : Step A a c := by
  intro R hR hAR j
  let p : ℝ := 1-(1-1/e^2)/r
  have hp : 0 < e := by linarith
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  have hstep : expectedResidualTrace (j+1) R ≤ a-p*a+p*expectedResidualTrace j R := by
    have h1 : expectedResidualTrace (j+1) R = expectation (fun X => expectedResidualTrace 1 X) j R := by
      rw [expectedResidualTrace_eq_expectation, expectation_succ_eq]
      congr 1
      funext X
      exact (expectedResidualTrace_eq_expectation 1 X).symm
    rw [h1,← expectation_affine_trace _ _ _ R hR]
    refine expectation_mono hR (fun X hX hRX => ?_) _
    have hAX : (A-X).PosSemidef := by rw [show A-X=(A-R)+(R-X) by abel]; exact hAR.add hRX
    have hu := expectedResidualTrace_one_le hA hX hAX hr
    rw [heq] at hu
    refine hu.trans ((drift_tangent ht (show τ < e*τ by nlinarith) hr').trans_eq ?_)
    unfold p
    rw [ha]
    field_simp
    ring
  have hmono := expectedResidualTrace_antitone hR (show j ≤ j+1 by omega)
  unfold line
  rcases le_total (expectedResidualTrace j R) a with hlow|hhigh
  · have h0 : 1 ≤ c^2 := one_le_pow₀ hc
    linarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr (hmono.trans hlow))]
  have hcp : c^2*p ≤ 1 := hc'
  linarith only [mul_le_mul_of_nonneg_left hstep (sq_nonneg c),
    mul_le_mul_of_nonneg_right hcp (sub_nonneg.mpr hhigh)]

theorem Lower.stage (h : Lower A k f g) (hA : A.PosSemidef) (hr : 1 ≤ r)
    (ht : 0 < τ) (heq : tailEigenvalueSum A hA.1 r = τ)
    (he : 1 < e) (ha : a = 2*e/(e+1)*τ) (hv : 1 ≤ v)
    (hsmall : v ≤ exp ((1-1/e^2)/2)) :
    Lower A (r+k) (fun x => line a (v^2) (f x)) (group a v r f g) := by
  let c := exp (log v / (r:ℝ))
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  have hv' : 0 < v := by linarith
  have hc : 1 ≤ c := one_le_exp_iff.mpr (div_nonneg (log_nonneg hv) hr'.le)
  have hcv : c^r = v := by
    unfold c
    rw [← exp_natCast_mul,mul_div_cancel₀ _ hr'.ne',exp_log hv']
  have hco : c^2*(1-(1-1/e^2)/r) ≤ 1 := by
    have hh : 1-(1-1/e^2)/r ≤ exp (-(log v/r+log v/r)) := by
      refine le_trans ?_ (add_one_le_exp _)
      have hx := (log_le_iff_le_exp hv').mpr hsmall
      have hu := div_le_div_of_nonneg_right (show log v + log v ≤ 1-1/e^2 by linarith) hr'.le
      rw [add_div] at hu
      linarith only [hu]
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg c)).trans_eq ?_
    unfold c
    rw [sq,← exp_add,← exp_add,add_neg_cancel,exp_zero]
  have hp : 0 < e := by linarith
  have H := h.extend (show 0 ≤ a by rw [ha]; positivity) hc
    (tangent_step hA hr ht heq he ha hc hco) r
  rwa [hcv] at H

end
end RPC.Block
