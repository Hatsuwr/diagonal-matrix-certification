module

public import P10.GameObserve

@[expose] public section

/-! Exact unrestricted minimax with known diagonal for arbitrary tolerance,
output cap and action budgets. Both ends cover the *same* eventwise class.
Even if every procedure must terminate, the value and attainment remain
unchanged. -/
noncomputable section
open Matrix Finset MeasureTheory
open Capture Capture.TraceNormBridge UpperUnreadMatrix P10.Zero P10.Global
open AdaptiveTranscript AdaptiveCapture AdaptiveBudget AdaptiveController
open scoped ENNReal ComplexOrder Classical
namespace P10.Game
set_option maxHeartbeats 700000
variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℝ} {k e l r : ℕ}
    {ε : ℝ} {correct total : Prop} {S : Set (Matrix I I ℂ)} {ρ : ℝ≥0∞}

def bounds (d : I → ℝ) (k e l r : ℕ) (ε : ℝ) (correct total : Prop)
    (S : Set (Matrix I I ℂ)) (ρ : ℝ≥0∞) : Set ℝ≥0∞ :=
  {b | ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ μ : Measure Ω, ∃ step : Controller Ω I,
    IsProbabilityMeasure μ ∧ RefBound d step k e l ∧
    (total → Terminates step ∧ Sound d step k e l ∧ HistoryEvents step) ∧
    MeasurableSet (issues d step r ε correct) ∧
    ρ ≤ μ (issues d step r ε correct) ∧
    (∀ A, Input d A → MeasurableSet (fails step r ε A)) ∧
    ∀ A ∈ S, μ (fails step r ε A) ≤ b}

/-- Any distribution of bounded matrix outputs and plans can be run
as an actual full-budget-compliant experiment. This direction even works
for noncompact adversary families. -/
theorem implement_bound (hd : Simplex d) (hρ : ρ ≤ 1) (hS : ∀ A ∈ S, Input d A)
    (ν : ProbabilityMeasure (Play d k e l r ε correct)) :
    ρ * (⨆ a, cost (scenarios d k e l r ε correct S) ν a) ∈
      bounds d k e l r ε correct total S ρ := by
  obtain ⟨hmeas,heq⟩ := implement_contract ν ρ
  have hs := sound d k e l r ε correct
  refine ⟨Tape d k e l r ε correct,inferInstance,thinLaw ν ρ,implement d k e l r ε correct,
    thin_prob ν hρ,sound_ref hd hs,fun _ => ⟨terminates _ _ _ _ _ _ _,hs,
    observations _ _ _ _ _ _ _⟩,hmeas,heq.ge,fun A hA => (implement_failure ν ρ hA).1,?_⟩
  intro A hA
  rw [(implement_failure ν ρ (hS A hA)).2]
  exact mul_le_mul' le_rfl (le_iSup (cost (scenarios d k e l r ε correct S) ν) ⟨A,hA⟩)

theorem minimax (hd : Simplex d) (he : 0 ≤ ε) (hρ : ρ ≤ 1)
    (hS : ∀ A ∈ S, Input d A) [Nonempty (Play d k e l r ε correct)] :
    IsLeast (bounds d k e l r ε correct total S ρ)
      (ρ * value (scenarios d k e l r ε correct S)) := by
  constructor
  · obtain ⟨ν,hν⟩ := has_optimal (d:=d) (k:=k) (e:=e) (l:=l) (r:=r) (ε:=ε)
      (correct:=correct) S
    rw [← hν]
    exact implement_bound hd hρ hS ν
  · rintro b ⟨Ω,inst,μ,step,hμ,hs,_,_,hc,_,hb⟩
    exact (lower μ hd he hs hS hc).trans (iSup_le fun a => hb a.val a.property)

theorem feasible_iff (hd : Simplex d) (he : 0 ≤ ε) (hρ : ρ ≤ 1) (hp : 0 < ρ)
    (hS : ∀ A ∈ S, Input d A) :
    (bounds d k e l r ε correct total S ρ).Nonempty ↔
    ∃ B : Matrix I I ℂ, B.rank ≤ l ∧ (correct → B ∈ win (diagR d) r ε) := by
  constructor
  · rintro ⟨b,Ω,inst,μ,step,hμ,hs,_,_,hc,_⟩
    obtain ⟨ω,hω⟩ := nonempty_of_measure_ne_zero (hp.trans_le hc).ne'
    exact ⟨_,(hs ω _ _ (reference_valid d step ω hω.1)).2.2,hω.2⟩
  · intro hh
    have : Nonempty (Play d k e l r ε correct) := available hd he hh
    exact ⟨_,(minimax hd he hρ hS).1⟩

theorem minimax_I (hd : Simplex d) (he : 0 ≤ ε) (hρ : ρ ≤ 1)
    (hS : ∀ A ∈ S, Input d A) :
    IsLeast (bounds d k e l r ε False total S ρ)
      (ρ * value (scenarios d k e l r ε False S)) := by
  have : Nonempty (Play d k e l r ε False) := available_issue he
  exact minimax hd he hρ hS

#print axioms minimax
#print axioms feasible_iff
#print axioms minimax_I
end P10.Game
