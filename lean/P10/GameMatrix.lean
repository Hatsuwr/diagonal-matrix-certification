module

public import P10.GameGrid
public import P10.GameDomination
public import P10.GameCompact
public import P10.GlobalPolicy

@[expose] public section

/-! Actual compact matrix game. The label of a plan is discrete, regardless
of any topology that may be available on the matrix index type. -/
noncomputable section
open Matrix Finset MeasureTheory Filter Topology
open Capture Capture.TraceNormBridge UpperUnreadMatrix P10.Zero P10.Global
open scoped ENNReal
namespace P10.Game
set_option maxHeartbeats 550000

structure Pattern (I : Type) (k e : ℕ) where
  plan : Plan I k e

variable {I : Type} {k e l r : ℕ} {ε : ℝ} {correct : Prop}

instance : TopologicalSpace (Pattern I k e) := ⊥
instance : DiscreteTopology (Pattern I k e) := ⟨rfl⟩
instance : MeasurableSpace (Pattern I k e) := borel _
instance : BorelSpace (Pattern I k e) := ⟨rfl⟩
instance : Nonempty (Pattern I k e) := ⟨⟨emptyPlan I k e⟩⟩

variable [Fintype I] [DecidableEq I] {d : I → ℝ}

instance : Finite (Pattern I k e) :=
  Finite.of_injective Pattern.plan (by rintro ⟨_⟩ ⟨_⟩ h; cases h; rfl)

instance feasibleCompact (D : Matrix I I ℂ) :
    CompactSpace (↥(feasible D l r ε correct)) :=
  isCompact_iff_compactSpace.mp (feasible_compact D l r ε correct)

abbrev Play (d : I → ℝ) (k e l r : ℕ) (ε : ℝ) (correct : Prop) :=
  Pattern I k e × ↥(feasible (diagR d) l r ε correct)

instance playMeasurable : MeasurableSpace (Play d k e l r ε correct) := borel _
instance playBorel : BorelSpace (Play d k e l r ε correct) := ⟨rfl⟩

instance : SecondCountableTopology (Matrix I I ℂ) :=
  inferInstanceAs (SecondCountableTopology (I → I → ℂ))

instance : TopologicalSpace.MetrizableSpace (Matrix I I ℂ) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (I → I → ℂ))

def bad (A : Matrix I I ℂ) : Set (Play d k e l r ε correct) :=
  {p | Miss p.1.plan (unorderedHits A) ∧ p.2.val ∉ win A r ε}

theorem bad_open (A : Matrix I I ℂ) :
    IsOpen (bad A : Set (Play d k e l r ε correct)) := by
  have h : IsOpen {p : Pattern I k e | Miss p.plan (unorderedHits A)} :=
    isOpen_discrete _
  exact (h.preimage continuous_fst).inter
    ((win_closed A r ε).isOpen_compl.preimage (continuous_subtypeVal.comp continuous_snd))

def scenarios (d : I → ℝ) (k e l r : ℕ) (ε : ℝ) (correct : Prop)
    (S : Set (Matrix I I ℂ)) : ↥S → Set (Play d k e l r ε correct) :=
  fun a => bad a.val

theorem has_optimal (S : Set (Matrix I I ℂ)) [Nonempty (Play d k e l r ε correct)] :
    ∃ μ : ProbabilityMeasure (Play d k e l r ε correct),
      (⨆ a : ↥S, cost (scenarios d k e l r ε correct S) μ a) =
        value (scenarios d k e l r ε correct S) :=
  optimal (scenarios d k e l r ε correct S) (fun a => bad_open a.val)

theorem strata_tests {S : Set (Matrix I I ℂ)} {g : ℕ → ↥S}
    (hg : Stratified (fun x : ↥S => unorderedHits x.val) g) :
    Tests (scenarios d k e l r ε correct S) g := by
  intro x
  obtain ⟨f,ht,hh⟩ := hg x
  refine ⟨f,?_⟩
  rintro p ⟨hm,hb⟩
  have he : IsOpen {A : Matrix I I ℂ | p.2.val ∉ win A r ε} := by
    have h₁ : Continuous (fun A : Matrix I I ℂ => traceNorm (A - p.2.val)) :=
      trace_cont.comp (continuous_id.sub continuous_const)
    have h₂ : Continuous (fun A : Matrix I I ℂ => (1+ε) * conventionalRankTail r A) :=
      continuous_const.mul (tail_cont r)
    exact (isClosed_le h₁ h₂).isOpen_compl
  have ha : ∀ᶠ n in atTop, (g (f n)).val ∈ {A | p.2.val ∉ win A r ε} :=
    (tendsto_subtype_rng.mp ht).eventually (he.eventually_mem hb)
  filter_upwards [ha] with n hn
  refine ⟨?_,hn⟩
  rw [show unorderedHits (g (f n)).val = unorderedHits x.val from hh n]
  exact hm

/-- Arbitrary restrictions on the input family, including the real slice.
The countable grid here is existential. Any explicitly supplied stratified
grid is likewise sufficient. -/
theorem grid_minimax (S : Set (Matrix I I ℂ)) [Nonempty (↥S)]
    [Nonempty (Play d k e l r ε correct)] :
    ∃ g : ℕ → ↥S,
      Stratified (fun x : ↥S => unorderedHits x.val) g ∧
      Tendsto (fun n => value (finiteGame (scenarios d k e l r ε correct S ∘ g)
        (Finset.range n))) atTop (𝓝 (value (scenarios d k e l r ε correct S))) := by
  obtain ⟨g,hg⟩ := grid_exists (fun x : ↥S => unorderedHits x.val)
  refine ⟨g,hg,?_⟩
  have ht : Tests (scenarios d k e l r ε correct S) g :=
    strata_tests (d:=d) (k:=k) (e:=e) (l:=l) (r:=r) (ε:=ε) (correct:=correct) hg
  exact test_limit (scenarios d k e l r ε correct S) (fun a => bad_open a.val) g ht

#print axioms has_optimal
#print axioms grid_minimax
end P10.Game
