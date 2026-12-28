module

public import P10.GameExhaustion

@[expose] public section

/-! Dominating arbitrary tape policies using only finite signatures.

The argument takes measurable envelopes of the actual failure sets on a
finite collection of inputs. It never pushes forward an unmeasurable
matrix output. Even the inequalities for general sets use the ordinary
outer values of a measure. They specialize to probabilities for events. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace P10.Game

variable {Ω A X : Type} [MeasurableSpace Ω] [MeasurableSpace X]

theorem select_finite [Finite A] [Nonempty X] (B : A → Set X)
    (μ : Measure Ω) (C : Set Ω) (F : A → Set Ω)
    (h : ∀ ω ∈ C, ∃ x, ∀ a, x ∈ B a → ω ∈ F a) :
    ∃ g : Ω → X, Measurable g ∧ (Set.range g).Finite ∧
      ∀ a, g ⁻¹' B a ∩ C ⊆ toMeasurable μ (F a) := by
  let code (ω : Ω) (a : A) : Bool := if ω ∈ toMeasurable μ (F a) then true else false
  have hc : Measurable code := Measurable.of_eval (fun a =>
    Measurable.ite (measurableSet_toMeasurable μ (F a)) measurable_const measurable_const)
  have hm (ω : Ω) (a : A) : code ω a = true ↔ ω ∈ toMeasurable μ (F a) := by
    simp [code]
  have hex (b : A → Bool) :
      ∃ x : X, ∀ ω ∈ C, code ω = b → ∀ a, x ∈ B a → ω ∈ toMeasurable μ (F a) := by
    by_cases hb : ∃ y ∈ C, code y = b
    · obtain ⟨y,hy,rfl⟩ := hb
      obtain ⟨x,hx⟩ := h y hy
      refine ⟨x,fun ω _ he a ha => ?_⟩
      rw [← hm,he,hm]
      exact subset_toMeasurable _ _ (hx a ha)
    · exact ⟨Classical.arbitrary X,fun ω hω he => (hb ⟨ω,hω,he⟩).elim⟩
  choose φ hφ using hex
  refine ⟨φ ∘ code,(measurable_of_finite φ).comp hc,?_,?_⟩
  · exact (finite_range φ).subset (range_comp_subset_range _ _)
  · rintro a ω ⟨h₁,h₂⟩
    exact hφ (code ω) ω h₂ rfl a h₁

theorem normalize_image (μ : Measure Ω) [IsFiniteMeasure μ]
    (C : Set Ω) (hc : μ C ≠ 0) (g : Ω → X) (hg : Measurable g) :
    ∃ ν : ProbabilityMeasure X, ∀ U, MeasurableSet U →
      μ C * (ν : Measure X) U = μ (g ⁻¹' U ∩ C) := by
  let m := (μ C)⁻¹ • (μ.restrict C).map g
  have he (U : Set X) (hU : MeasurableSet U) :
      m U = (μ C)⁻¹ * μ (g ⁻¹' U ∩ C) := by
    unfold m
    rw [smul_apply,Measure.map_apply hg hU,
      Measure.restrict_apply (hg hU),smul_eq_mul]
  have hm : IsProbabilityMeasure m := by
    constructor
    rw [he _ MeasurableSet.univ,preimage_univ,univ_inter,ENNReal.inv_mul_cancel hc (measure_ne_top μ C)]
  refine ⟨⟨m,hm⟩,fun U hU => ?_⟩
  change μ C * m U = _
  rw [he U hU,← mul_assoc,ENNReal.mul_inv_cancel hc (measure_ne_top μ C),one_mul]

theorem push_finite [Finite A] [Nonempty X] (B : A → Set X)
    (ho : ∀ a, MeasurableSet (B a))
    (μ : Measure Ω) [IsFiniteMeasure μ] (C : Set Ω) (hc : μ C ≠ 0) (F : A → Set Ω)
    (h : ∀ ω ∈ C, ∃ x, ∀ a, x ∈ B a → ω ∈ F a) :
    ∃ ν : ProbabilityMeasure X, ∀ a, μ C * cost B ν a ≤ μ (F a) := by
  obtain ⟨g,hg,_,hsub⟩ := select_finite B μ C F h
  obtain ⟨ν,hν⟩ := normalize_image μ C hc g hg
  refine ⟨ν,fun a => ?_⟩
  rw [cost,hν _ (ho a)]
  exact (measure_mono (hsub a)).trans_eq (measure_toMeasurable _)

variable [TopologicalSpace X] [BorelSpace X] [T2Space X] [CompactSpace X]
  [HasOuterApproxClosed X] [Nonempty X]

/-- A single law dominates arbitrary policies pointwise. -/
theorem dominate (B : A → Set X) (ho : ∀ a, IsOpen (B a))
    (μ : Measure Ω) [IsFiniteMeasure μ] (C : Set Ω) (F : A → Set Ω)
    (h : ∀ ω ∈ C, ∃ x, ∀ a, x ∈ B a → ω ∈ F a) :
    ∃ ν : ProbabilityMeasure X, ∀ a, μ C * cost B ν a ≤ μ (F a) := by
  by_cases hc : μ C = 0
  · exact ⟨⟨Measure.dirac (Classical.arbitrary X), by infer_instance⟩,fun _ => by simp [hc]⟩
  let T (a : A) := level B (μ (F a) / μ C) a
  have he (a : A) (ν : ProbabilityMeasure X) : ν ∈ T a ↔ μ C * cost B ν a ≤ μ (F a) := by
    change cost B ν a ≤ _ / _ ↔ _
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl (measure_ne_top μ C)),mul_comm]
  have hn (s : Finset A) :
      ((univ : Set (ProbabilityMeasure X)) ∩ ⋂ a ∈ s, T a).Nonempty := by
    have hf (ω : Ω) (hω : ω ∈ C) : ∃ x, ∀ a : ↥s, x ∈ B a → ω ∈ F a := by
      obtain ⟨x,hx⟩ := h ω hω
      exact ⟨x,fun a => hx a⟩
    obtain ⟨ν,hν⟩ := push_finite (finiteGame B s) (fun a => (ho a).measurableSet)
      μ C hc (fun a => F a) hf
    exact ⟨ν,mem_univ _,mem_iInter₂.mpr fun a ha => (he a ν).mpr (hν ⟨a,ha⟩)⟩
  obtain ⟨ν,_,hν⟩ := isCompact_univ.inter_iInter_nonempty T
    (fun a => closed_level B _ _ (ho a)) hn
  exact ⟨ν, fun a => (he a ν).mp (mem_iInter.mp hν a)⟩

theorem dominate_lower (B : A → Set X) (ho : ∀ a, IsOpen (B a))
    (μ : Measure Ω) [IsFiniteMeasure μ] (C : Set Ω) (F : A → Set Ω)
    (h : ∀ ω ∈ C, ∃ x, ∀ a, x ∈ B a → ω ∈ F a) {ρ : ℝ≥0∞} (hρ : ρ ≤ μ C) :
    ρ * value B ≤ ⨆ a, μ (F a) := by
  obtain ⟨ν,hν⟩ := dominate B ho μ C F h
  refine (mul_le_mul' hρ (value_le B ν)).trans ?_
  rw [ENNReal.mul_iSup]
  exact iSup_mono hν

#print axioms select_finite
#print axioms dominate
#print axioms dominate_lower
end P10.Game
