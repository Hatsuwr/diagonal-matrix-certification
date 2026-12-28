module

public import P10.GameImplement
public import P10.GameThin

@[expose] public section

/-! For each actual oracle input, all query-history events and all
issue-with-history events are measurable in the implementing policy. -/
noncomputable section
open Matrix Finset MeasureTheory
open Capture Capture.TraceNormBridge UpperUnreadMatrix P10.Zero P10.Global
open AdaptiveTranscript AdaptiveCapture AdaptiveBudget AdaptiveController
open scoped ENNReal ComplexOrder Classical
namespace P10.Game
set_option maxHeartbeats 500000
variable {I Ω : Type} [Fintype I] [DecidableEq I] {d : I → ℝ} {k e l r : ℕ}
    {ε : ℝ} {correct : Prop}

def HistoryEvents [MeasurableSpace Ω] (step : Controller Ω I) : Prop :=
  ∀ (A : Matrix I I ℂ) (R : Trace I → Prop) (issued : Prop),
    MeasurableSet {ω | ∃ ts o, Valid (step ω) (oracle A) ts [] o ∧ R ts ∧ (issued → o ≠ none)}

theorem observations (d : I → ℝ) (k e l r : ℕ) (ε : ℝ) (correct : Prop) :
    HistoryEvents (implement d k e l r ε correct) := by
  intro A R issued
  apply measurableSet_sum_iff.mpr
  constructor
  · let U : Set (Pattern I k e) := {p | R (record A (schedule p.plan)) ∧
      (issued → agrees d A (schedule p.plan))}
    have hfst : Continuous (fun p : Play d k e l r ε correct => p.1) := continuous_fst
    convert ((isOpen_discrete U).preimage hfst).measurableSet using 1
    ext p
    have hv := run d A p.2.val (schedule p.1.plan)
    constructor
    · rintro ⟨ts,o,ht,hR,hi⟩
      obtain ⟨rfl,rfl⟩ := valid_unique _ _ ht hv
      refine ⟨hR,fun h => ?_⟩
      by_contra hn
      exact hi h (by rw [result,ite_eq_right hn])
    · rintro ⟨hR,hi⟩
      exact ⟨_,_,hv,hR,fun h => by rw [result,ite_eq_left (hi h)]; simp⟩
  · exact MeasurableSet.of_discrete

theorem implement_contract (μ : ProbabilityMeasure (Play d k e l r ε correct)) (ρ : ℝ≥0∞) :
    MeasurableSet (issues d (implement d k e l r ε correct) r ε correct) ∧
      thinLaw μ ρ (issues d (implement d k e l r ε correct) r ε correct) = ρ := by
  rw [reference_set,thin_apply μ ρ MeasurableSet.univ,measure_univ,mul_one]
  exact ⟨inl_measurable MeasurableSet.univ,rfl⟩

theorem implement_failure (μ : ProbabilityMeasure (Play d k e l r ε correct)) (ρ : ℝ≥0∞)
    {A : Matrix I I ℂ} (ha : Input d A) :
    MeasurableSet (fails (implement d k e l r ε correct) r ε A) ∧
      thinLaw μ ρ (fails (implement d k e l r ε correct) r ε A) =
        ρ * (μ : Measure (Play d k e l r ε correct)) (bad A) := by
  have hm : MeasurableSet (bad A : Set (Play d k e l r ε correct)) :=
    (bad_open A).measurableSet
  rw [failure_set ha,thin_apply μ ρ hm]
  exact ⟨inl_measurable hm,rfl⟩

#print axioms observations
#print axioms implement_contract
#print axioms implement_failure
end P10.Game
