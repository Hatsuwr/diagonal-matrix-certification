module

public import P10.TwoMap

@[expose] public section

/-! The constructions in P10.TwoMixture and P10.TwoMap with an explicit
finite set carrying the pushforward measure and its finite mixture. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two
open MeasureTheory UpperUnreadMatrix P10.Global
open scoped ENNReal
set_option maxHeartbeats 450000

def FiniteLaw {X : Type} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∃ S : Set X, S.Finite ∧ μ Sᶜ = 0

variable {I : Type} [Fintype I] [DecidableEq I] {T : Finset I} {r q : ℕ} {s ε : ℝ}
    {correct realOnly : Prop} {p : ℝ≥0∞}

theorem finite_mixture (hn : 2 ≤ Fintype.card I)
    (h : ∀ E : Edge I, ∃ ν : Measure (Plays I r ε correct), Component E realOnly p ν ∧ FiniteLaw ν) :
    ∃ μ : ProbabilityMeasure (Plays I r ε correct),
      FiniteLaw (μ : Measure (Plays I r ε correct)) ∧
      ∀ A ∈ inputs I realOnly, (μ : Measure (Plays I r ε correct)) (Game.bad A) ≤ pairRate I * p := by
  choose ν hν hS using h
  unfold FiniteLaw at hS
  choose S hs hz using hS
  let η := pairRate I • Measure.sum ν
  have hη : IsProbabilityMeasure η := by
    rw [isProbabilityMeasure_iff]
    have he (E : Edge I) : ν E Set.univ = 1 := isProbabilityMeasure_iff.mp (hν E).1
    unfold η
    rw [smul_apply,smul_eq_mul,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact pairRate_cancel hn
  refine ⟨⟨η,hη⟩,?_,?_⟩
  · have hfin : (⋃ E, S E).Finite := Set.finite_iUnion hs
    refine ⟨⋃ E, S E,hfin,?_⟩
    change η (⋃ E, S E)ᶜ = 0
    have hz' (E) : ν E (⋃ F, S F)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (Set.subset_iUnion S E)) (hz E)
    rw [show η = pairRate I • Measure.sum ν from rfl,smul_apply,smul_eq_mul,
      Measure.sum_apply _ hfin.measurableSet.compl,tsum_fintype,
      sum_eq_zero (fun E _ => hz' E),mul_zero]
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

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [Finite Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem finite_component (E : Edge I) (hi : left E ∉ T) (hj : right E ∉ T)
    (hr : T.card+1=r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (hs : Size (ε*q) ε s) (f : Ω → ℂ) (hf : Continuous f) (hu : ∀ ω, ‖f ω‖ = 1)
    (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → (realOnly → z.im = 0) →
      μ {ω | answer (left E) (right E) T s (f ω) ∉ Game.win (pair (left E) (right E) z) r ε} ≤ p)
    (correct : Prop) :
    ∃ ν : Measure (Plays I r ε correct), Component E realOnly p ν ∧ FiniteLaw ν := by
  let g := fun ω => answer (left E) (right E) T s (f ω)
  have hg (ω : Ω) := answer_feasible (edge_ne E) hi hj hr hn hε hs (hu ω) correct
  let a : Ω → Plays I r ε correct := fun ω => (⟨mask E⟩,⟨g ω,hg ω⟩)
  have hc : Continuous a :=
    continuous_const.prodMk (((answer_cont _ _ _ _).comp hf).subtype_mk hg)
  have hm : IsProbabilityMeasure (μ.map a) := by
    constructor
    rw [Measure.map_apply hc.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]
  refine ⟨μ.map a,?_,?_⟩
  swap
  ·
    refine ⟨Set.range a,Set.finite_range a,?_⟩
    rw [Measure.map_apply hc.measurable (Set.finite_range a).measurableSet.compl,
      Set.preimage_compl,Set.preimage_range,Set.compl_univ,measure_empty]
  refine ⟨hm,?_⟩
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

#print axioms P10.Two.finite_mixture
#print axioms P10.Two.finite_component
