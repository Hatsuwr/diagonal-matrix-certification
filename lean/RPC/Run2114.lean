module
public import RPC.ClockNumbers
public import RPC.Primitive
@[expose] public section
/-! Fully instantiated numerical bound. No external interval calculations. -/
namespace RPC
open Proof Matrix Real FiniteRun
open scoped ComplexOrder
noncomputable section
namespace FiniteRun

lemma budget :
    lossClock 100 p (1/10) (2387/250) - log (1/1000-1/50000) ≤
      ((1768:ℕ):ℝ)*(-log (1-p)) := by
  have hr : 0.03874 ≤ c := rate
  have hc : 0 ≤ c := by linarith
  have hs := span
  rw [Real.log_div (by norm_num) (by norm_num)] at hs
  have hb := integrated_bound
  unfold Φ at hb
  change _ ≤ ((1768:ℕ):ℝ)*c
  rw [Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hs hc,hb,change_bound,hr,finish]
end FiniteRun

/-- One exact sequential run at target rank 100 and tolerance 0.1.
The entire numerical comparison, including the factorial, is proved here. -/
theorem run_2114 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    expectation (failure (1/10) (tailEigenvalueSum A hA.1 100)) (min n 2114) A ≤ 1/1000 :=
  integrated_run (r:=100) (j:=246) (m:=1768) (p:=FiniteRun.p) (M:=2387/250)
    (ρ:=1/50000) hA (by norm_num) (by norm_num [FiniteRun.p])
    (by norm_num) FiniteRun.condition (by norm_num) (by norm_num) (by norm_num)
    FiniteRun.start FiniteRun.budget

end
end RPC
