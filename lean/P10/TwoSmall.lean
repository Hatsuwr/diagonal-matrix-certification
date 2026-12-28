module

public import P10.TwoExact
public import P10.TwoDiskContract

@[expose] public section

/-! Below the first tolerance threshold, reference correctness precludes
success on every hidden unit phase, including a single fixed real sign. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two
open MeasureTheory UpperUnreadMatrix P10.Global
open scoped ENNReal
set_option maxHeartbeats 550000

variable {I : Type} [Fintype I] [DecidableEq I] {r q : ℕ} {ε : ℝ}
    {ρ : ℝ≥0∞}

theorem baseline_upper (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (correct realOnly : Prop) :
    Game.value (game I r ε correct realOnly) ≤ pairRate I := by
  obtain ⟨x⟩ := play_exists hr hn hε True
  have hw := x.2.property.2 trivial
  let output : ↥(Game.feasible (diagR (uniform I)) r r ε correct) :=
    ⟨x.2.val,x.2.property.1,fun _ => hw⟩
  rw [← mul_one (pairRate I)]
  apply mixture_bound (by omega)
  intro E
  let a : Plays I r ε correct := (⟨mask E⟩,output)
  refine ⟨Measure.dirac a,inferInstance,?_⟩
  intro A _
  refine ⟨prob_le_one,fun h => ?_⟩
  have ha : a ∉ Game.bad A := by
    intro hh
    rcases h with rfl|hm
    · exact hh.2 hw
    · exact hm hh.1
  rw [Measure.dirac_apply' _ (Game.bad_open A).measurableSet,Set.indicator_of_notMem ha]

theorem small_lower (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hs : 2*(ε*q)+ε < 1) (realOnly : Prop) :
    pairRate I ≤ Game.value (game I r ε True realOnly) := by
  apply le_iInf
  intro μ
  rw [←mul_one (pairRate I)]
  refine spread (show 2 ≤ Fintype.card I by omega) (μ : Measure (Plays I r ε True)) ?_
  intro E
  rw [mul_one]
  refine le_trans (measure_mono ?_) (pair_cost_le (realOnly := realOnly) μ E
    (z:=1) (by simp) (by simp))
  intro x hx
  exact ⟨miss_hidden hx _,no_phase (edge_ne E) hr hn hs x.2.property.1.1
    (x.2.property.2 trivial) norm_one⟩

theorem small_exact (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hε : 0 ≤ ε) (hρ : ρ ≤ 1) (hs : 2*(ε*q)+ε < 1) (realOnly total : Prop) :
    IsLeast (bounds I r ε True realOnly total ρ) (ρ * pairRate I) := by
  rw [←le_antisymm (baseline_upper hr hn hε True realOnly) (small_lower hr hn hs realOnly)]
  exact least hr hn hε hρ True realOnly total

end P10.Two
#print axioms P10.Two.baseline_upper
#print axioms P10.Two.small_exact
