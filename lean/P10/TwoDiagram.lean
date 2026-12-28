module

public import P10.TwoClipGame
public import P10.TwoWide

@[expose] public section

/-! Complete two-unread minimax for correct reference issuance,
including zero tolerance, the intermediate clipped orbit, and the
zero-risk transition. The proof even allows r=n−1 and k=n−2. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two
open MeasureTheory UpperUnreadMatrix P10.Global
open scoped ENNReal
set_option maxHeartbeats 550000

def bestWeight (E ε : ℝ) := min (limit E ε) (Real.sqrt (4-E^2))

def branchRisk (E ε : ℝ) (realOnly : Prop) : ℝ≥0∞ :=
  if 1 ≤ E then 0
  else if 2*E+ε < 1 then 1
  else if realOnly then (2 : ℝ≥0∞)⁻¹
  else 1-arcFraction E (bestWeight E ε)

theorem unconstrained_fraction {E : ℝ} (h₀ : 0 ≤ E) (h₁ : E < 1) :
    arcFraction E (Real.sqrt (4-E^2)) = Arc.portion E := by
  have hp : 0 < 4-E^2 := by nlinarith
  have hq := Real.sqrt_pos_of_pos hp
  have ht := Real.sq_sqrt hp.le
  have he : cutoff E (Real.sqrt (4-E^2)) = Real.sqrt (4-E^2)/2 := by
    apply (mul_left_cancel₀ (show 4 * Real.sqrt (4-E^2) ≠ 0 by positivity))
    rw [cutoff_eq hq]
    linarith
  have hm : Real.sqrt (4-E^2)/2 ≤ 1 := by nlinarith
  rw [arcFraction,he,←Arc.dot_arccos (by positivity) hm (z := 1) norm_one]
  exact Arc.dot_mass h₀ norm_one

variable {I : Type} [Fintype I] [DecidableEq I] {r q : ℕ} {ε : ℝ} {ρ : ℝ≥0∞}

theorem complex_correct (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (hρ : ρ ≤ 1) (hE : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε) (total : Prop) :
    IsLeast (bounds I r ε True False total ρ)
      (ρ * pairRate I * (1-arcFraction (ε*q) (bestWeight (ε*q) ε))) := by
  rw [bestWeight]
  rcases le_total (limit (ε*q) ε) (Real.sqrt (4-(ε*q)^2)) with hc|hc
  · rw [min_eq_left hc]
    exact clipped_exact hr hn hε hρ hE hmin hc total
  · rw [min_eq_right hc,unconstrained_fraction (by positivity) hE]
    exact complex_exact hr hn hε hρ hE hc True total

/-- Exact risk in both fields for every nonnegative tolerance.
Here n = r+q+1, k = n−2, e = 0, and rank cap = target rank = r.
The Boolean choice is represented as a proposition. Set realOnly to
True for real symmetric inputs and False for complex Hermitian inputs.
Arbitrary complex outputs are allowed in both cases. -/
theorem correct_reference (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (hρ : ρ ≤ 1) (realOnly total : Prop) :
    IsLeast (bounds I r ε True realOnly total ρ)
      (ρ * pairRate I * branchRisk (ε*q) ε realOnly) := by
  unfold branchRisk
  rcases le_or_gt 1 (ε*q) with hwide|hE
  · rw [ite_eq_left hwide,mul_zero]
    exact verified_exact hr hn hε hρ hwide True realOnly total
  rw [ite_eq_right hE.not_ge]
  rcases lt_or_ge (2*(ε*q)+ε) 1 with hsmall|hmin
  · rw [ite_eq_left hsmall,mul_one]
    exact small_exact hr hn hε hρ hsmall realOnly total
  rw [ite_eq_right hmin.not_gt]
  by_cases h : realOnly
  · rw [ite_eq_left h,eq_true h]
    exact real_exact hr hn hε hρ hE hmin True total
  · rw [ite_eq_right h,eq_false h]
    exact complex_correct hr hn hε hρ hE hmin total

end P10.Two
#print axioms P10.Two.unconstrained_fraction
#print axioms P10.Two.correct_reference
