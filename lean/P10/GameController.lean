module

public import P10.GameMatrix

@[expose] public section

/-! Reduction for arbitrary deterministic adaptive transcripts indexed by a
probability space of tapes. It suffices that a tape which issues on D
respects both query budgets there and the output rank cap. -/
noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open Capture Capture.TraceNormBridge UpperUnreadMatrix P10.Zero P10.Global
open AdaptiveTranscript AdaptiveCapture AdaptiveBudget AdaptiveController
open scoped ENNReal ComplexOrder Classical
namespace P10.Game
set_option maxHeartbeats 600000
variable {I Ω : Type} [Fintype I] [DecidableEq I] {d : I → ℝ} {k e l r : ℕ}
    {ε : ℝ} {correct : Prop} {S : Set (Matrix I I ℂ)}

structure Simplex (d : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ d i
  total : ∑ i, d i = 1

theorem Simplex.ref (hd : Simplex d) : Input d (diagR d) := by
  refine ⟨Matrix.PosSemidef.diagonal ?_,fun _ => Matrix.diagonal_apply_eq _ _⟩
  intro i
  exact Complex.zero_le_real.mpr (hd.nn i)

theorem Simplex.norm {A : Matrix I I ℂ} (hd : Simplex d) (hA : Input d A) :
    traceNorm A = 1 := by
  rw [norm_psd _ hA.psd]
  simpa [Matrix.trace,Matrix.diag_apply,Complex.re_sum,hA.diag] using hd.total

def issues (d : I → ℝ) (step : Controller Ω I) (r : ℕ) (ε : ℝ) (correct : Prop) : Set Ω :=
  {ω | referenceIssue d step ω ∧
      (correct → referenceOutput d step ω ∈ win (diagR d) r ε)}

def fails (step : Controller Ω I) (r : ℕ) (ε : ℝ) (A : Matrix I I ℂ) : Set Ω :=
  {ω | ∃ (ts : Trace I) (B : Matrix I I ℂ), Valid (step ω) (oracle A) ts [] (some B) ∧
    B ∉ win A r ε}

variable {step : Controller Ω I}

theorem action_for_tape (hd : Simplex d) (he : 0 ≤ ε) (hs : RefBound d step k e l)
    (ω : Ω) (hi : ω ∈ issues d step r ε correct) :
    ∃ p : Play d k e l r ε correct, ∀ A, Input d A → p ∈ bad A → ω ∈ fails step r ε A := by
  obtain ⟨hk,hb,hr⟩ := hs ω _ _ (reference_valid d step ω hi.1)
  obtain ⟨B,hB,hg⟩ := bound_replacement (hd.norm hd.ref).le he hr hi.2
  refine ⟨(⟨refPlan d step k e ω⟩,⟨B,hB⟩),?_⟩
  rintro A hA ⟨hm,hfail⟩
  exact ⟨_,_,identical_replay hA (within_support A) step ω hi.1 ⟨hk,hb⟩ hm,
    fun hw => hfail (hg A (hd.norm hA).le hw)⟩

theorem sound_ref (hd : Simplex d) (hs : Sound d step k e l) : RefBound d step k e l := by
  intro ω ts B hv
  rw [← ref_eq d] at hv
  obtain ⟨hk,he,hb⟩ := hs ω (diagR d) hd.ref ts _ hv
  exact ⟨hk,he,hb B rfl⟩

theorem available (hd : Simplex d) (he : 0 ≤ ε)
    (ha : ∃ B : Matrix I I ℂ, B.rank ≤ l ∧ (correct → B ∈ win (diagR d) r ε)) :
    Nonempty (Play d k e l r ε correct) := by
  obtain ⟨B,hr,hb⟩ := ha
  obtain ⟨X,hX,_⟩ := bound_replacement (hd.norm hd.ref).le he hr hb
  exact ⟨⟨⟨emptyPlan I k e⟩,⟨X,hX⟩⟩⟩

theorem available_issue (he : 0 ≤ ε) :
    Nonempty (Play d k e l r ε False) := by
  exact ⟨⟨⟨emptyPlan I k e⟩,⟨0,⟨by simp,by rw [trace_zero]; linarith⟩,False.elim⟩⟩⟩

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem pointwise_domination (hd : Simplex d) (he : 0 ≤ ε) (hs : RefBound d step k e l)
    [Nonempty (Play d k e l r ε correct)] :
    ∃ ν : ProbabilityMeasure (Play d k e l r ε correct), ∀ A, Input d A →
      μ (issues d step r ε correct) * (ν : Measure (Play d k e l r ε correct)) (bad A) ≤
        μ (fails step r ε A) := by
  let U := {A | Input d A}
  obtain ⟨ν,hν⟩ := dominate (scenarios d k e l r ε correct U) (fun a => bad_open a.val) μ
    (issues d step r ε correct) (fun a => fails step r ε a.val) (by
      intro ω hi
      obtain ⟨p,hp⟩ := action_for_tape hd he hs ω hi
      exact ⟨p,fun a => hp a.val a.property⟩)
  exact ⟨ν,fun A hA => hν ⟨A,hA⟩⟩

theorem lower (hd : Simplex d) (he : 0 ≤ ε) (hs : RefBound d step k e l)
    (hS : ∀ A ∈ S, Input d A) {ρ : ℝ≥0∞} (hρ : ρ ≤ μ (issues d step r ε correct)) :
    ρ * value (scenarios d k e l r ε correct S) ≤ ⨆ a : ↥S, μ (fails step r ε a.val) := by
  by_cases hc : μ (issues d step r ε correct) = 0
  · simp [nonpos_iff_eq_zero.mp (hρ.trans_eq hc)]
  obtain ⟨ω,hω⟩ := nonempty_of_measure_ne_zero hc
  obtain ⟨p,_⟩ := action_for_tape hd he hs ω hω
  have : Nonempty (Play d k e l r ε correct) := ⟨p⟩
  refine dominate_lower (scenarios d k e l r ε correct S) (fun a => bad_open a.val) μ
    (issues d step r ε correct) (fun a => fails step r ε a.val) ?_ hρ
  intro y hy
  obtain ⟨p,hp⟩ := action_for_tape hd he hs y hy
  exact ⟨p,fun a => hp a.val (hS a.val a.property)⟩

#print axioms action_for_tape
#print axioms pointwise_domination
#print axioms lower
end P10.Game
