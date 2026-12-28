module

public import P10.TwoGame

@[expose] public section

/-! Uniform randomization of single-pair policies. Every nonreference
input is missed by at most one component, so the worst risk is divided
by the number of unordered pairs. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two
open MeasureTheory UpperUnreadMatrix P10.Global
open scoped ENNReal
set_option maxHeartbeats 550000

variable {I : Type} [Fintype I] [DecidableEq I] {r q : ℕ} {ε : ℝ}
    {correct realOnly : Prop} {p : ℝ≥0∞}

def Component (E : Edge I) (realOnly : Prop) (p : ℝ≥0∞)
    (ν : Measure (Plays I r ε correct)) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ A ∈ inputs I realOnly, ν (Game.bad A) ≤ p ∧
    (A = diagR (uniform I) ∨ ¬ Miss (mask E) (unorderedHits A) → ν (Game.bad A) = 0)

theorem mixture (hn : 2 ≤ Fintype.card I)
    (h : ∀ E : Edge I, ∃ ν : Measure (Plays I r ε correct), Component E realOnly p ν) :
    ∃ μ : ProbabilityMeasure (Plays I r ε correct),
      ∀ A ∈ inputs I realOnly, (μ : Measure (Plays I r ε correct)) (Game.bad A) ≤ pairRate I * p := by
  choose ν hν using h
  let η := pairRate I • Measure.sum ν
  have hη : IsProbabilityMeasure η := by
    rw [isProbabilityMeasure_iff]
    have he (E : Edge I) : ν E Set.univ = 1 := isProbabilityMeasure_iff.mp (hν E).1
    unfold η
    rw [smul_apply,smul_eq_mul,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact pairRate_cancel hn
  refine ⟨⟨η,hη⟩,?_⟩
  intro A hA
  change η (Game.bad A) ≤ _
  unfold η
  rw [smul_apply,smul_eq_mul,Measure.sum_apply _ (Game.bad_open A).measurableSet,tsum_fintype]
  apply mul_le_mul' le_rfl
  rcases unique_or_reference hA.1 with href | ⟨E,hE⟩
  · rw [sum_eq_zero fun F _ => ((hν F).2 A hA).2 (Or.inl href)]
    exact bot_le
  · rw [sum_eq_single E]
    · exact ((hν E).2 A hA).1
    · intro F _ hne
      exact ((hν F).2 A hA).2 (Or.inr fun hm => hne (hE F hm))
    · simp

theorem mixture_bound (hn : 2 ≤ Fintype.card I)
    (h : ∀ E : Edge I, ∃ ν : Measure (Plays I r ε correct), Component E realOnly p ν) :
    Game.value (game I r ε correct realOnly) ≤ pairRate I * p := by
  obtain ⟨μ,hμ⟩ := mixture hn h
  exact iInf_le_of_le μ (iSup_le fun A => hμ A.val A.property)

theorem swing_cont : Continuous swing := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp only [swing,Matrix.of_apply] <;> fun_prop

theorem answer_cont (i j : I) (T : Finset I) (s : ℝ) :
    Continuous (answer i j T s) := by
  have hs := swing_cont
  unfold answer guess combine ray
  fun_prop

end P10.Two
#print axioms P10.Two.mixture_bound
#print axioms P10.Two.answer_cont
