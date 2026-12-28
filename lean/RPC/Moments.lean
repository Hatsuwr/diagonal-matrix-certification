module
public import RPC.Best
public import RPC.Staged
public import Mathlib.Analysis.MeanInequalitiesPow
@[expose] public section
namespace RPC
open Proof Matrix Real Finset
open scoped ComplexOrder
noncomputable section
variable {n r m : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
variable {τ M W : ℝ}

lemma terminal_bound (hR : R.PosSemidef) (m : ℕ) :
    expectation (fun X => (trace X).re ^ m) m R ≤ pathCost (fun _ => 1) m R := by
  induction m generalizing R with
  | zero => simp [expectation,pathCost]
  | succ m ih =>
    have hmono : expectation (fun X => (trace X).re ^ (m+1)) (m+1) R ≤
        expectation (fun X => (trace R).re * (trace X).re^m) (m+1) R := by
      refine expectation_mono hR (fun X hX hRX => ?_) _
      have h := re_trace_nonneg hRX
      rw [trace_sub,Complex.sub_re] at h
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (sub_nonneg.mp h) (pow_nonneg (re_trace_nonneg hX) _)
    refine hmono.trans ?_
    rw [expectation_scale (fun X => (trace X).re^m) _ _ hR,expectation.eq_2,pathCost]
    split
    next h => simp [h]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (re_trace_nonneg hR)
    exact mul_le_mul_of_nonneg_left (ih (pivotStep_posSemidef hR i))
      (div_nonneg (re_diag_nonneg hR i) (re_trace_nonneg hR))

lemma trace_moment (hR : R.PosSemidef) (m k : ℕ) :
    0 ≤ expectedResidualTrace k R ∧
    expectedResidualTrace k R ^ m ≤ expectation (fun X => (trace X).re ^ m) k R := by
  induction k generalizing R with
  | zero => exact ⟨re_trace_nonneg hR,le_rfl⟩
  | succ k ih =>
    rw [expectedResidualTrace.eq_2,expectation.eq_2]
    split
    next h => simp
    next h =>
      let w := fun i => (R i i).re/(trace R).re
      let z := fun i => expectedResidualTrace k (pivotStep R i)
      have hw : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ w i :=
        fun i _ => div_nonneg (re_diag_nonneg hR i) (re_trace_nonneg hR)
      have hz : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ z i :=
        fun i _ => (ih (pivotStep_posSemidef hR i)).1
      refine ⟨sum_nonneg fun i hi => mul_nonneg (hw i hi) (hz i hi),?_⟩
      exact (Real.pow_arith_mean_le_arith_mean_pow univ w z hw (sum_weight_eq_one hR h) hz m).trans
        (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ih (pivotStep_posSemidef hR i)).2
          (hw i hi))

lemma affine_moment (hR : R.PosSemidef) (hm : 2 ≤ m) (hW : 0 < W)
    (hp : 0 < 1-3*(m:ℝ)/4+(3*(m:ℝ)/4/W)*expectedResidualTrace m R) :
    (1-3*(m:ℝ)/4+(3*(m:ℝ)/4/W)*expectedResidualTrace m R)^4 ≤
      (pathCost (fun _ => 1) m R / W^m)^3 := by
  let x := expectedResidualTrace m R / W
  let a := 3*(m:ℝ)/4
  have hx : 0 ≤ x := div_nonneg (trace_moment hR m m).1 hW.le
  have ha : 1 ≤ a := by unfold a; linarith [show (2:ℝ) ≤ m by exact_mod_cast hm]
  have h := one_add_mul_self_le_rpow_one_add (show -1 ≤ x-1 by linarith) ha
  rw [show 1+(x-1)=x by ring] at h
  have hb : 1-3*(m:ℝ)/4+(3*(m:ℝ)/4/W)*expectedResidualTrace m R = 1+a*(x-1) := by
    unfold x a
    ring
  refine (pow_le_pow_left₀ hp.le (hb.le.trans h) 4).trans ?_
  rw [← Real.rpow_mul_natCast hx,show a*(↑(4:ℕ):ℝ) = ↑(m*3:ℕ) by unfold a; push_cast; ring,
    Real.rpow_natCast,pow_mul]
  apply pow_le_pow_left₀ (pow_nonneg hx _) _ 3
  unfold x
  rw [div_pow]
  exact div_le_div_of_nonneg_right ((trace_moment hR m m).2.trans (terminal_bound hR m))
    (by positivity)

lemma prob_moment (hR : R.PosSemidef) (hW : 0 < (1+M)*τ) (m : ℕ) :
    expectation (failure M τ) m R ^ 4 ≤
      (pathCost (fun _ => 1) m R / ((1+M)*τ)^m)^3 := by
  obtain ⟨h0,h1⟩ := risk_range hR M τ m
  have hle : expectation (failure M τ) m R ≤ pathCost (fun _ => 1) m R / ((1+M)*τ)^m := by
    rw [le_div_iff₀ (by positivity),mul_comm,← expectation_scale _ _ _ hR]
    refine le_trans ?_ (terminal_bound hR m)
    refine expectation_mono hR (fun X hX _ => ?_) _
    rw [failure]
    split
    next h =>
      rw [mul_one]
      exact pow_le_pow_left₀ hW.le h.le _
    rw [mul_zero]
    exact pow_nonneg (re_trace_nonneg hX) _
  exact (pow_le_pow_of_le_one h0 h1 (by decide : 3 ≤ 4)).trans (pow_le_pow_left₀ h0 hle 3)

end
end RPC
