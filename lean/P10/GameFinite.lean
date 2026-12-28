module

public import P10.GameRational

@[expose] public section

/-! Every finite open-game value is rational, even for transcendental
descriptions of its pure actions. The proof only uses the finite Boolean
matrix of attained action signatures. -/
noncomputable section
open MeasureTheory Finset
open scoped ENNReal Classical
namespace P10.Game
variable {A X : Type} [MeasurableSpace X] [Nonempty X]

theorem value_le_one (B : A → Set X) : value B ≤ 1 := by
  let ν : ProbabilityMeasure X := ⟨Measure.dirac (Classical.arbitrary X),by infer_instance⟩
  refine (value_le B ν).trans (iSup_le ?_)
  intro a
  exact (measure_mono (μ:=(ν : Measure X)) (Set.subset_univ (B a))).trans_eq measure_univ

variable [TopologicalSpace X] [T2Space X] [BorelSpace X] [CompactSpace X]
    [HasOuterApproxClosed X] [Fintype A]

open LP P10.Rational
theorem real_least (B : A → Set X) (ho : ∀ a, IsOpen (B a)) :
    IsLeast {q : ℝ | 0 ≤ q ∧ (region (row B) q).Nonempty} (value B).toReal := by
  have hf : value B ≠ ⊤ := (value_le_one B).trans_lt ENNReal.one_lt_top |>.ne
  have he (q : ℝ) :
      (0 ≤ q ∧ (region (row B) q).Nonempty) ↔ 0 ≤ q ∧ value B ≤ ENNReal.ofReal q := by
    rw [← attainable_iff B ho,← bound_iff B (fun a => (ho a).measurableSet)]
    rfl
  constructor
  · exact (he _).mpr ⟨ENNReal.toReal_nonneg,(ENNReal.ofReal_toReal hf).ge⟩
  · intro q hq
    obtain ⟨h₀,h⟩ := (he _).mp hq
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal h₀)

theorem rational_law (B : A → Set X) (ho : ∀ a, IsOpen (B a)) :
    (∃ q : ℚ, value B = ENNReal.ofReal (q:ℝ)) ∧
    ∃ w : Column B → ℚ, (fun c => (w c : ℝ)) ∈ region (row B) (value B).toReal := by
  obtain ⟨⟨q,hq⟩,hw⟩ := rational_optimum _ _ (real_least B ho)
  refine ⟨⟨q,?_⟩,hw⟩
  rw [hq,ENNReal.ofReal_toReal ((value_le_one B).trans_lt ENNReal.one_lt_top).ne]

#print axioms rational_law
end P10.Game
