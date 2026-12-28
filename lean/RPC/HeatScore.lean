module
public import RPC.Laplace
@[expose] public section
/-! A deterministic exponential progress function for a prescribed trace threshold. -/
namespace RPC
open Proof Matrix Real
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
variable {τ ε c M : ℝ} {F : ℝ → ℝ}

structure HeatRate (r : ℕ) (ε c : ℝ) (F : ℝ → ℝ) : Prop where
  mono : ∀ {x y}, ε ≤ x → x ≤ y → F x ≤ F y
  slope : ∀ {x : ℝ}, ε < x → ∃ b : ℝ, 0 ≤ b ∧
    b*(x/r) ≤ 1 ∧ 1+x*exp (-(b*(x/r))) ≤ exp (-c)*(1+x) ∧
    ∀ y, ε < y → y ≤ x → F y ≤ F x-b*(x-y)

lemma heat_score (hc : HeatRate r ε c F) (hr : 1 ≤ r) (ht : 0 < τ) (he : 0 < ε)
    (hR : R.PosSemidef) (htail : tailEigenvalueSum R hR.1 r ≤ τ) :
    expectation (score F ε τ) 1 R ≤ exp (-c) * score F ε τ R := by
  let T := (trace R).re
  let x := (T-τ)/τ
  by_cases h : (1+ε)*τ < T
  case neg =>
    have hzero : ∀ X : Matrix (Fin n) (Fin n) ℂ, (R-X).PosSemidef → score F ε τ X = 0 := by
      intro X hX
      have hh := re_trace_nonneg hX
      rw [trace_sub,Complex.sub_re] at hh
      unfold T at h
      rw [score,ite_eq_right (by linarith)]
    rw [hzero R (by simpa using PosSemidef.zero),mul_zero]
    suffices expectation (score F ε τ) 1 R ≤ expectation (fun _ => 0) 1 R by
      simpa [expectation] using this
    exact expectation_mono hR (fun X _ hX => (hzero X hX).le) 1
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  have hx : ε < x := (lt_div_iff₀ ht).mpr (by linarith)
  have hx0 := he.trans hx
  obtain ⟨b,hb,hcap,hg,hb'⟩ := hc.slope hx
  have hT : 0 < T := by nlinarith
  have hne : R ≠ 0 := by intro h'; simp [T,h'] at hT
  have ht' := div_nonneg hb ht.le
  have hS : 0 ≤ score F ε τ R := by rw [score,ite_eq_left h]; positivity
  have hterm (i : Fin n) :
      (R i i).re * score F ε τ (pivotStep R i) ≤ score F ε τ R * (heat hR (b/τ) i i).re := by
    let U := (trace (pivotStep R i)).re
    by_cases hl : (1+ε)*τ < U
    case neg =>
      rw [score,ite_eq_right hl,mul_zero]
      exact mul_nonneg hS (re_diag_nonneg (heat_psd hR (b/τ)) i)
    have hu : U ≤ T := trace_pivotStep_re_le hR i
    have hy : ε < (U-τ)/τ := (lt_div_iff₀ ht).mpr (by linarith)
    have hyx : (U-τ)/τ ≤ x := div_le_div_of_nonneg_right (by linarith) ht.le
    have hdiff : b*(x-(U-τ)/τ) = b/τ*(T-U) := by unfold x; ring
    have hsc : score F ε τ (pivotStep R i) ≤ score F ε τ R * exp (-(b/τ*(T-U))) := by
      rw [score,ite_eq_left hl,score,ite_eq_left h,← exp_add,exp_le_exp]
      change F ((U-τ)/τ)-F ε ≤ F x-F ε + -(b/τ*(T-U))
      linarith only [hb' _ hy hyx, hdiff]
    refine (mul_le_mul_of_nonneg_left hsc (re_diag_nonneg hR i)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (laplace_diagonal hR (b/τ) i) hS
  have hd : (trace (heat hR (b/τ))).re ≤ exp (-c)*T := by
    have hu : T = τ+τ*x := by unfold x; field_simp; ring
    have hscale : b/τ*(τ*x/r)=b*(x/r) := by field_simp
    have hq := heat_trace hR ht' hr (mul_nonneg ht.le hx0.le) htail hu (by rw [hscale]; exact hcap)
    refine hq.trans ?_
    rw [hscale,hu]
    calc
      _ = τ * (1+x*exp (-(b*(x/r)))) := by ring
      _ ≤ τ * (exp (-c)*(1+x)) := mul_le_mul_of_nonneg_left hg ht.le
      _ = _ := by ring
  rw [expectation.eq_2,ite_eq_right hne]
  simp only [expectation.eq_1, div_mul_eq_mul_div, ← Finset.sum_div]
  refine (div_le_iff₀ hT).mpr ?_
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [← Finset.mul_sum,← re_trace_eq_sum_diag]
  exact (mul_le_mul_of_nonneg_left hd hS).trans_eq (by unfold T; ring)

theorem heat_local (hc : HeatRate r ε c F) (hr : 1 ≤ r) (ht : 0 < τ) (he : 0 < ε)
    (hR : R.PosSemidef) (htail : tailEigenvalueSum R hR.1 r ≤ τ)
    (hT : (trace R).re ≤ (1+M)*τ) (m : ℕ) :
    expectation (failure ε τ) m R ≤ exp (F M-F ε-m*c) := by
  have hf : ∀ X : Matrix (Fin n) (Fin n) ℂ, failure ε τ X ≤ score F ε τ X := by
    intro X
    rw [failure,score]
    split
    next h =>
      have h' : ε < ((trace X).re-τ)/τ := (lt_div_iff₀ ht).mpr (by linarith)
      exact one_le_exp_iff.mpr (sub_nonneg.mpr (hc.mono le_rfl h'.le))
    exact le_rfl
  have hs : score F ε τ R ≤ exp (F M-F ε) := by
    rw [score]
    split
    next h =>
      have h' : ε < ((trace R).re-τ)/τ := (lt_div_iff₀ ht).mpr (by linarith)
      exact exp_le_exp.mpr (sub_le_sub (hc.mono h'.le
        ((div_le_iff₀ ht).mpr (by linarith))) le_rfl)
    exact (exp_pos _).le
  refine (expectation_mono hR (fun X _ _ => hf X) m).trans ?_
  refine (geometric_block (score F ε τ) hR (fun X hX hRX =>
    heat_score hc hr ht he hX ((tailEigenvalueSum_mono hR hX hRX r).trans htail)) m).trans ?_
  exact (mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans_eq (by rw [← exp_add]; congr 1; ring)

lemma heat_split {G : ℝ → ℝ} (hc : HeatRate r ε c G) (hr : 1 ≤ r) (ht : 0 < τ) (he : 0 < ε)
    (hR : R.PosSemidef) (htail : tailEigenvalueSum R hR.1 r ≤ τ)
    (M : ℝ) (k m : ℕ) :
    expectation (failure ε τ) (k+m) R ≤
      exp (G M-G ε-m*c) + expectation (failure M τ) k R := by
  rw [expectation_add]
  let L := exp (G M-G ε-m*c)
  have h' := expectation_affine (failure M τ) L 1 k hR
  rw [one_mul] at h'
  rw [← h']
  refine expectation_mono hR (fun X hX hRX => ?_) _
  rw [one_mul,failure]
  split
  · exact (risk_range hX ε τ m).2.trans (le_add_of_nonneg_left (exp_pos _).le)
  next h =>
    rw [add_zero]
    exact heat_local hc hr ht he hX ((tailEigenvalueSum_mono hR hX hRX r).trans htail)
      (not_lt.mp h) m

end
end RPC
