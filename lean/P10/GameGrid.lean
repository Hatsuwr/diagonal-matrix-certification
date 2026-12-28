module

public import P10.GameExhaustion

@[expose] public section

/-! Support-sensitive exhaustions. We only require the sequence to preserve
bad actions eventually. This condition applies to arbitrary families of inputs. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace P10.Game

section Grid
variable {A S : Type} [TopologicalSpace A] [SecondCountableTopology A]
  [Countable S] [Nonempty A]

def Stratified (t : A → S) (g : ℕ → A) :=
  ∀ a : A, ∃ f : ℕ → ℕ, Tendsto (g ∘ f) atTop (𝓝 a) ∧ ∀ n, t (g (f n)) = t a

theorem grid_exists (t : A → S) : ∃ g : ℕ → A, Stratified t g := by
  let L (b : S) := {a : A | t a = b}
  choose u hu du using fun b => TopologicalSpace.exists_countable_dense (↥(L b))
  let s : Set A := ⋃ b, (Subtype.val '' u b)
  have hc : s.Countable := countable_iUnion (fun b => (hu b).image _)
  let a₀ := Classical.arbitrary A
  obtain ⟨g,hg⟩ := (hc.insert a₀).exists_eq_range (insert_nonempty _ _)
  refine ⟨g, fun a => ?_⟩
  let x : ↥(L (t a)) := ⟨a,rfl⟩
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (du (t a) x)
  have hm (n : ℕ) : (v n).val ∈ Set.range g := by
    rw [← hg]
    exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨t a,v n,hv n,rfl⟩)
  choose f hf using hm
  refine ⟨f,?_,?_⟩
  · have he : g ∘ f = fun n => (v n).val := funext hf
    rw [he]
    exact tendsto_subtype_rng.mp ht
  · intro n
    rw [hf n]
    exact (v n).property
end Grid

section Suffices
variable {A X : Type} [MeasurableSpace X]

def Tests (B : A → Set X) (g : ℕ → A) :=
  ∀ a : A, ∃ f : ℕ → ℕ, ∀ x ∈ B a, ∀ᶠ n in atTop, x ∈ B (g (f n))

theorem tests_eq (B : A → Set X) (g : ℕ → A) (hg : Tests B g)
    (μ : ProbabilityMeasure X) :
    (⨆ a, cost B μ a) = ⨆ n, cost (B ∘ g) μ n := by
  refine le_antisymm (iSup_le fun a => ?_) (iSup_le fun n => le_iSup (cost B μ) (g n))
  obtain ⟨f,hf⟩ := hg a
  let E (n : ℕ) : Set X := {x | ∀ m ≥ n, x ∈ B (g (f m))}
  have hm : Monotone E := fun _ _ h _ hx m hm => hx m (h.trans hm)
  have hs : B a ⊆ ⋃ n, E n := by
    intro x hx
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hf x hx)
    exact mem_iUnion.mpr ⟨n,hn⟩
  refine (measure_mono (μ:=(μ : Measure X)) hs).trans ?_
  rw [hm.measure_iUnion]
  apply iSup_le
  intro n
  exact le_trans (measure_mono (show E n ⊆ B (g (f n)) from fun _ h => h n le_rfl))
    (le_iSup (cost (B ∘ g) μ) (f n))

theorem tests_value (B : A → Set X) (g : ℕ → A) (hg : Tests B g) :
    value B = value (B ∘ g) := by
  unfold value
  exact iInf_congr (tests_eq B g hg)

theorem reindex_le {C : Type} (B : A → Set X) (f : C → A) :
    value (B ∘ f) ≤ value B := by
  apply iInf_mono
  intro μ
  exact iSup_le (fun c => le_iSup (cost B μ) (f c))

theorem finiteGame_mono (B : A → Set X) {s t : Finset A} (h : s ⊆ t) :
    value (finiteGame B s) ≤ value (finiteGame B t) :=
  reindex_le (finiteGame B t) (fun x : ↥s => ⟨x.val,h x.property⟩)

end Suffices

variable {A X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X] [HasOuterApproxClosed X] [Nonempty X]

theorem test_limit (B : A → Set X) (ho : ∀ a, IsOpen (B a)) (g : ℕ → A)
    (hg : Tests B g) :
    Tendsto (fun n => value (finiteGame (B ∘ g) (Finset.range n)))
      atTop (𝓝 (value B)) := by
  have hm : Monotone (fun n => value (finiteGame (B ∘ g) (Finset.range n))) :=
    fun _ _ h => finiteGame_mono _ (Finset.range_mono h)
  have he : value B = ⨆ n, value (finiteGame (B ∘ g) (Finset.range n)) := by
    rw [tests_value B g hg,finite_value (B ∘ g) (fun n => ho (g n))]
    refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun n =>
      le_iSup (fun t => value (finiteGame (B ∘ g) t)) (Finset.range n))
    obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range s
    exact (finiteGame_mono (B ∘ g) hn).trans
      (le_iSup (fun m => value (finiteGame (B ∘ g) (Finset.range m))) n)
  rw [he]
  exact tendsto_atTop_iSup hm

#print axioms grid_exists
#print axioms test_limit
end P10.Game
