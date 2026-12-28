module

public import P10.TwoMixture

@[expose] public section

/-! Push an actual measurable phase law to the compact action space.
The deterministic orbit outputs are rank-capped and reference-correct
for all phases, not only almost surely. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two
open MeasureTheory UpperUnreadMatrix P10.Global
open scoped ENNReal
set_option maxHeartbeats 550000

variable {I : Type} [Fintype I] [DecidableEq I] {T : Finset I} {r q : ℕ} {s ε : ℝ}
    {correct realOnly : Prop} {p : ℝ≥0∞}
    {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem phase_component (E : Edge I) (hi : left E ∉ T) (hj : right E ∉ T)
    (hr : T.card+1=r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (hs : Size (ε*q) ε s) (f : Ω → ℂ) (hf : Continuous f) (hu : ∀ ω, ‖f ω‖ = 1)
    (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → (realOnly → z.im = 0) →
      μ {ω | answer (left E) (right E) T s (f ω) ∉ Game.win (pair (left E) (right E) z) r ε} ≤ p)
    (correct : Prop) :
    ∃ ν : Measure (Plays I r ε correct), Component E realOnly p ν := by
  let g := fun ω => answer (left E) (right E) T s (f ω)
  have hg (ω : Ω) := answer_feasible (edge_ne E) hi hj hr hn hε hs (hu ω) correct
  let a : Ω → Plays I r ε correct := fun ω => (⟨mask E⟩,⟨g ω,hg ω⟩)
  have hc : Continuous a :=
    continuous_const.prodMk (((answer_cont _ _ _ _).comp hf).subtype_mk hg)
  have hm : IsProbabilityMeasure (μ.map a) := by
    constructor
    rw [Measure.map_apply hc.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]
  refine ⟨μ.map a,hm,?_⟩
  intro A hA
  rw [Measure.map_apply hc.measurable (Game.bad_open A).measurableSet]
  have hmiss : ¬Miss (mask E) (unorderedHits A) → μ (a ⁻¹' Game.bad A) = 0 := by
    intro hn
    have he : a ⁻¹' Game.bad A = ∅ := Set.eq_empty_of_forall_notMem fun ω hw => hn hw.1
    rw [he,measure_empty]
  constructor
  · by_cases h : Miss (mask E) (unorderedHits A)
    · obtain ⟨z,hz,hrz,he⟩ := completion hA.1 h
      subst A
      refine le_trans (measure_mono ?_) (hp z hz (fun h => hrz (hA.2 h)))
      intro ω hw
      exact hw.2
    · rw [hmiss h]
      exact bot_le
  · rintro (he|hn')
    · subst A
      have he : a ⁻¹' Game.bad (diagR (uniform I)) = ∅ := by
        exact Set.eq_empty_of_forall_notMem fun ω hw =>
          hw.2 (reference_win (edge_ne E) hi hj hr hn hs (hu ω))
      rw [he,measure_empty]
    · exact hmiss hn'

end P10.Two
#print axioms P10.Two.phase_component
