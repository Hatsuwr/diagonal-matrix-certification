module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

/-! Attained minimax and finite tests for open losses. All claims use
probability measures, including nonatomic ones. No topology is imposed
on the index set of adversaries. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace P10.Game
variable {X A : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X] [HasOuterApproxClosed X]

def cost (B : A → Set X) (μ : ProbabilityMeasure X) (a : A) : ℝ≥0∞ :=
  (μ : Measure X) (B a)

def level (B : A → Set X) (q : ℝ≥0∞) (a : A) : Set (ProbabilityMeasure X) :=
  {μ | cost B μ a ≤ q}

def attainable (B : A → Set X) (q : ℝ≥0∞) :=
  ∃ μ : ProbabilityMeasure X, ∀ a, cost B μ a ≤ q

def value (B : A → Set X) : ℝ≥0∞ := ⨅ μ : ProbabilityMeasure X, ⨆ a, cost B μ a

def finiteGame (B : A → Set X) (s : Finset A) : (↥s → Set X) := fun a => B a

omit [T2Space X] [CompactSpace X] in
theorem closed_level (B : A → Set X) (q : ℝ≥0∞) (a : A) (ho : IsOpen (B a)) :
    IsClosed (level B q a) := by
  rw [isClosed_iff_forall_filter]
  intro μ F hn hs ht
  have ht' : Tendsto id F (𝓝 μ) := ht
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht' ho).trans ?_
  refine liminf_le_of_le (h:=?_)
  intro b hb
  obtain ⟨ν,hbν,hqν⟩ := (hb.and (le_principal_iff.mp hs)).exists
  exact hbν.trans hqν

omit [T2Space X] [CompactSpace X] [HasOuterApproxClosed X] [BorelSpace X] [TopologicalSpace X] in
theorem value_le (B : A → Set X) (μ : ProbabilityMeasure X) :
    value B ≤ ⨆ a, cost B μ a :=
  iInf_le _ μ

theorem finite_iff (B : A → Set X) (ho : ∀ a, IsOpen (B a)) (q : ℝ≥0∞) :
    attainable B q ↔ ∀ s : Finset A, attainable (finiteGame B s) q := by
  constructor
  · rintro ⟨μ,h⟩ s
    exact ⟨μ,fun a => h a⟩
  intro h
  have hn (s : Finset A) :
      ((univ : Set (ProbabilityMeasure X)) ∩ ⋂ a ∈ s, level B q a).Nonempty := by
    obtain ⟨μ,hμ⟩ := h s
    exact ⟨μ,mem_univ _,mem_iInter₂.mpr (fun a ha => hμ ⟨a,ha⟩)⟩
  obtain ⟨μ,_,hμ⟩ := isCompact_univ.inter_iInter_nonempty (level B q)
    (fun a => closed_level B q a (ho a)) hn
  exact ⟨μ,mem_iInter.mp hμ⟩

variable [Nonempty X]

theorem optimal (B : A → Set X) (ho : ∀ a, IsOpen (B a)) :
    ∃ μ : ProbabilityMeasure X, (⨆ a, cost B μ a) = value B := by
  let x := Classical.arbitrary X
  let ν : ProbabilityMeasure X := ⟨Measure.dirac x, by infer_instance⟩
  have hc : LowerSemicontinuous (fun μ => ⨆ a, cost B μ a) := by
    refine lowerSemicontinuous_iSup (f:=fun a μ => cost B μ a) (fun a => ?_)
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    exact fun q => closed_level B q a (ho a)
  obtain ⟨μ, _, hm⟩ := (hc.lowerSemicontinuousOn univ).exists_isMinOn
    (s:=univ) ⟨ν,mem_univ _⟩ isCompact_univ
  exact ⟨μ,le_antisymm (le_iInf fun _ => hm (mem_univ _)) (value_le _ _)⟩

theorem attainable_iff (B : A → Set X) (ho : ∀ a, IsOpen (B a)) (q : ℝ≥0∞) :
    attainable B q ↔ value B ≤ q := by
  constructor
  · rintro ⟨μ,h⟩
    exact (value_le B μ).trans (iSup_le h)
  · intro h
    obtain ⟨μ,hμ⟩ := optimal B ho
    exact ⟨μ,fun a => (le_iSup (cost B μ) a).trans (hμ.le.trans h)⟩

theorem finite_value (B : A → Set X) (ho : ∀ a, IsOpen (B a)) :
    value B = ⨆ s : Finset A, value (finiteGame B s) := by
  refine le_antisymm ?_ ?_
  · rw [← attainable_iff B ho, finite_iff B ho]
    intro s
    exact (attainable_iff (finiteGame B s) (fun a => ho a) _).mpr
      (le_iSup (fun t => value (finiteGame B t)) s)
  · apply iSup_le
    intro s
    exact (attainable_iff (finiteGame B s) (fun a => ho a) _).mp
      ((finite_iff B ho _).mp ((attainable_iff B ho _).mpr le_rfl) s)

#print axioms optimal
#print axioms finite_value
end P10.Game
