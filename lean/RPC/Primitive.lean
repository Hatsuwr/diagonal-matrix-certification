module
public import RPC.Integrated
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
/-! An explicit rational primitive majorizing the loss-clock integral. -/
namespace RPC.FiniteRun
open Real MeasureTheory Finset
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 1200000

def a : ℝ := 19/481
def p : ℝ := 19/500
def c : ℝ := -log (1-p)
def F (x : ℝ) :=
  (∑ i ∈ range 8, (a/x)^(i+1)/((i:ℝ)+1)^2) + (5/27)*(a/x)^9
def Φ (x : ℝ) := 100*(c*log x-F x)
def B (x : ℝ) :=
  100*(c+((∑ i ∈ range 8, (a/x)^(i+1)/((i:ℝ)+1)) + (5/3)*(a/x)^9))/x

lemma coeff (i : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u => (a/u)^(i+1)/((i:ℝ)+1)^2)
      (-((a/x)^(i+1)/((i:ℝ)+1))/x) x := by
  have ht := ((hasDerivAt_const x a).div (hasDerivAt_id' x) hx.ne').fun_pow (i+1)
  convert ht.div_const (((i:ℝ)+1)^2) using 1
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Pi.div_apply]
  rw [pow_succ]
  field_simp
  ring

lemma primitive {x : ℝ} (hx : 0 < x) : HasDerivAt Φ (B x) x := by
  have ht : HasDerivAt (fun u => (5/27)*(a/u)^9) (-((5/3)*(a/x)^9)/x) x := by
    convert (((hasDerivAt_const x a).div (hasDerivAt_id' x) hx.ne').fun_pow 9).const_mul (5/27) using 1
    norm_num
    field_simp
    ring
  have hs : HasDerivAt (fun u => ∑ i ∈ range 8, (a/u)^(i+1)/((i:ℝ)+1)^2)
      (∑ i ∈ range 8, -((a/x)^(i+1)/((i:ℝ)+1))/x) x :=
    HasDerivAt.fun_sum fun i _ => coeff i hx
  have H := (((Real.hasDerivAt_log hx.ne').const_mul c).sub (hs.add ht)).const_mul 100
  convert H using 1
  · rfl
  unfold B
  rw [← Finset.sum_div,Finset.sum_neg_distrib]
  ring

lemma condition : exp (-1) ≤ reserve p (1/10) := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  unfold reserve p
  linarith [exp_one_gt_d9]

lemma majorant {x : ℝ} (hx : 1/10 ≤ x) :
    lossSlope 100 p x ≤ B x := by
  have hx0 : 0 < x := by linarith
  have ha : 0 ≤ a/x := by unfold a; positivity
  have hu : a/x ≤ 2/5 := by rw [div_le_iff₀ hx0]; unfold a; linarith
  have ge : 0 < 1-a/x := by linarith
  have hb := Real.abs_log_sub_add_sum_range_le
    (show |a/x| < 1 by rw [abs_of_nonneg ha]; linarith) 8
  rw [abs_of_nonneg ha] at hb
  have hv : (a/x)^9/(1-a/x) ≤ (5/3)*(a/x)^9 := by
    rw [div_le_iff₀ ge]
    linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg ha 9)]
  have hres : reserve p x = (1-p)*(1-a/x) := by
    unfold reserve a p
    field_simp
    ring
  unfold lossSlope B c
  rw [hres,log_mul (by norm_num [p]) ge.ne',Nat.cast_ofNat]
  refine div_le_div_of_nonneg_right ?_ hx0.le
  linarith only [(abs_le.mp hb).1,hv]

lemma integrated_bound :
    lossClock 100 p (1/10) (2387/250) ≤ Φ (2387/250)-Φ (1/10) := by
  have he : (1:ℝ)/10 ≤ 2387/250 := by norm_num
  have hint : IntervalIntegrable B volume (1/10) (2387/250) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le he]
    unfold B
    fun_prop (disch := intro x hx; first | positivity | exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10) hx.1))
  have hf : ∀ x ∈ Set.uIcc ((1:ℝ)/10) (2387/250), HasDerivAt Φ (B x) x := by
    rw [Set.uIcc_of_le he]
    exact fun x hx => primitive (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10) hx.1)
  unfold lossClock
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hf hint]
  exact intervalIntegral.integral_mono_on he
    (slope_int 100 (by norm_num [p]) (by norm_num) condition le_rfl he) hint
    (fun x hx => majorant hx.1)

lemma change_bound : F (1/10)-F (2387/250) ≤ 0.43883 := by
  norm_num [F,a,Finset.sum_range_succ]

end
end RPC.FiniteRun
