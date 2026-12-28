module
public import RPC.Moments
@[expose] public section
/-! An affine lower support for the geometric mean of all earlier traces. -/
namespace RPC
open Proof Matrix Real Finset
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {A R : Matrix (Fin n) (Fin n) ℂ} {a b c τ : ℝ}

lemma power_interpolate (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) (k : ℕ) :
    (a+c*b)^(k+1) ≤ (a+c^(k+1)*b)*(a+b)^k := by
  have hc' : 0 < c := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : (a+c^(k+1)*b)*(a+c*b) ≤ (a+c^(k+1+1)*b)*(a+b) := by
      rw [pow_succ c (k+1)]
      have h := mul_nonneg (mul_nonneg ha hb) (mul_nonneg (sub_nonneg.mpr hc)
        (sub_nonneg.mpr (one_le_pow₀ hc (n:=k+1))))
      linarith only [h]
    calc
      _ = (a+c*b)^(k+1)*(a+c*b) := pow_succ _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ a+c*b)).trans
        (by rw [pow_succ (a+b) k]; linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (a+b)^k by positivity)])

lemma trace_back (hA : A.PosSemidef) (hR : R.PosSemidef) (hAR : (A-R).PosSemidef)
    (hr : 1 ≤ r) (ht : 0 < τ) (he : tailEigenvalueSum A hA.1 r = τ) (k : ℕ)
    (hk : 3*τ/2 ≤ expectedResidualTrace k R) :
    3*τ/2 + exp (4/(9*(r:ℝ)))^(2*k)*(expectedResidualTrace k R-3*τ/2) ≤ (trace R).re := by
  let a := 3*τ/2
  let p := 1 - 8/(9*(r:ℝ))
  let c := exp (4/(9*(r:ℝ)))
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  have hc : 0 < c := exp_pos _
  have hpc : c^2*p ≤ 1 := by
    have hh : p ≤ exp (-(4/(9*(r:ℝ))+4/(9*(r:ℝ)))) := by
      refine le_trans ?_ (add_one_le_exp _)
      unfold p
      exact le_of_eq (by ring)
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg c)).trans_eq ?_
    unfold c
    rw [sq,← exp_add,← exp_add,add_neg_cancel,exp_zero]
  have hstep (j : ℕ) :
      expectedResidualTrace (j+1) R ≤ a-p*a + p*expectedResidualTrace j R := by
    have h1 : expectedResidualTrace (j+1) R = expectation (fun X => expectedResidualTrace 1 X) j R := by
      rw [expectedResidualTrace_eq_expectation, expectation_succ_eq]
      congr 1
      funext X
      exact (expectedResidualTrace_eq_expectation 1 X).symm
    rw [h1,← expectation_affine_trace _ _ _ R hR]
    refine expectation_mono hR (fun X hX hRX => ?_) _
    have hAX : (A-X).PosSemidef := by rw [show A-X=(A-R)+(R-X) by abel]; exact hAR.add hRX
    have hu := expectedResidualTrace_one_le hA hX hAX hr
    rw [he] at hu
    refine hu.trans ((drift_tangent ht (show τ < 3*τ by linarith) hr').trans_eq ?_)
    unfold p a
    field_simp
    ring
  induction k with
  | zero => simp [expectedResidualTrace]
  | succ k ih =>
    have hx : a ≤ expectedResidualTrace k R := hk.trans (expectedResidualTrace_antitone hR (by omega))
    refine le_trans ?_ (ih hx)
    rw [Nat.mul_succ,pow_add,mul_assoc]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc.le _))
    calc
      _ ≤ c^2 * (p*(expectedResidualTrace k R-a)) :=
        mul_le_mul_of_nonneg_left (by change _ - a ≤ _; linarith [hstep k]) (sq_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_of_le_one_left (sub_nonneg.mpr hx) hpc

def support (a c : ℝ) (j : ℕ) (x : ℝ) := max 0 (a+c^j*(x-a))

theorem back_product (hA : A.PosSemidef) (hR : R.PosSemidef) (hAR : (A-R).PosSemidef)
    (hr : 1 ≤ r) (ht : 0 < τ) (he : tailEigenvalueSum A hA.1 r = τ) (k : ℕ) :
    (support (3*τ/2) (exp (4/(9*(r:ℝ)))) k (expectedResidualTrace k R))^k ≤
      pathCost (fun _ => 1) k R := by
  let a := 3*τ/2
  let c := exp (4/(9*(r:ℝ)))
  have ha : 0 < a := by unfold a; positivity
  have hc : 1 ≤ c := one_le_exp_iff.mpr (by positivity)
  have hc' : 0 < c := exp_pos _
  induction k generalizing R with
  | zero => simp [pathCost]
  | succ k ih =>
    let X := expectedResidualTrace (k+1) R
    by_cases hx : X ≤ a
    · have hh := trace_moment hR (k+1) (k+1)
      have hs : support a c (k+1) X ≤ X := by
        refine max_le hh.1 ?_
        have hn := mul_le_mul_of_nonneg_right (one_le_pow₀ hc (n:=k+1)) (sub_nonneg.mpr hx)
        linarith
      exact (pow_le_pow_left₀ (le_max_left 0 _) hs (k+1)).trans
        (hh.2.trans (terminal_bound hR _))
    have hz := sub_pos.mpr (lt_of_not_ge hx)
    have hT : a + c^(2*(k+1))*(X-a) ≤ (trace R).re :=
      trace_back hA hR hAR hr ht he _ (lt_of_not_ge hx).le
    have hne : R ≠ 0 := by
      have hh : 0 < (trace R).re := lt_of_lt_of_le (by positivity) hT
      intro h; simp [h] at hh
    let w := fun i => (R i i).re/(trace R).re
    let z := fun i => expectedResidualTrace k (pivotStep R i)
    let y := fun i => support a c k (z i)
    have hw : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ w i :=
      fun i _ => div_nonneg (re_diag_nonneg hR i) (re_trace_nonneg hR)
    have hw' : ∑ i, w i = 1 := sum_weight_eq_one hR hne
    have hy : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ y i := fun i _ => le_max_left _ _
    have hX : X = ∑ i, w i*z i := by unfold X; rw [expectedResidualTrace.eq_2,ite_eq_right hne]
    have hsum : a+c^k*(X-a) ≤ ∑ i, w i*y i := by
      calc
        _ = ∑ i, w i*(a+c^k*(z i-a)) := by
          rw [hX,show a+c^k*(∑ i, w i*z i-a) = (∑ i, w i)*a+c^k*((∑ i, w i*z i)-(∑ i, w i)*a) by rw [hw',one_mul], Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_max_right _ _) (hw i hi)
    have hchild : (a+c^k*(X-a))^k ≤ ∑ i, w i * pathCost (fun _ => 1) k (pivotStep R i) := by
      refine (pow_le_pow_left₀ (by positivity) hsum k).trans
        ((Real.pow_arith_mean_le_arith_mean_pow univ w y hw hw' hy k).trans ?_)
      refine sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (ih (pivotStep_posSemidef hR i) ?_) (hw i hi))
      rw [show A-pivotStep R i=(A-R)+(R-pivotStep R i) by abel]
      exact hAR.add (sub_pivotStep_posSemidef hR i)
    change support a c (k+1) X ^ (k+1) ≤ _
    rw [support,max_eq_right (by positivity),pathCost]
    have hpow : a+c^(k+1)*(c^k*(X-a)) ≤ (trace R).re := by
      rw [← mul_assoc,← pow_add]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc
        (by omega : k+1+k ≤ 2*(k+1))) hz.le)).trans hT
    rw [pow_succ' c k,mul_assoc]
    exact (power_interpolate ha.le (by positivity : 0 ≤ c^k*(X-a)) hc k).trans
      (mul_le_mul hpow hchild (by positivity) (re_trace_nonneg hR))

end
end RPC
