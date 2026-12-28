module

public import P10.TwoOrbit
public import P10.GlobalPlan

@[expose] public section

/-! Unordered pairs, their chosen orientations, and the deterministic
column schedules that leave them unread. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two
open P10.Global UpperUnreadMatrix

abbrev Edge (I : Type) [Fintype I] := ↥((univ : Finset I).powersetCard 2)

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}

omit [DecidableEq I] in
theorem edge_count (I : Type) [Fintype I] :
    Fintype.card (Edge I) = (Fintype.card I).choose 2 := by
  rw [Fintype.card_coe,card_powersetCard,card_univ]

omit [DecidableEq I] in
theorem edge_size (E : Edge I) : E.val.card = 2 := (mem_powersetCard.mp E.property).2

theorem edge_vertices (E : Edge I) : ∃ i j, i ≠ j ∧ E.val = {i,j} :=
  card_eq_two.mp (edge_size E)

def left (E : Edge I) := (edge_vertices E).choose
def right (E : Edge I) := (edge_vertices E).choose_spec.choose

theorem edge_ne (E : Edge I) : left E ≠ right E :=
  (edge_vertices E).choose_spec.choose_spec.1

theorem edge_eq (E : Edge I) : E.val = {left E,right E} :=
  (edge_vertices E).choose_spec.choose_spec.2

omit [DecidableEq I] in
theorem edge_nonempty (h : 2 ≤ Fintype.card I) : Nonempty (Edge I) := by
  have hp := Nat.choose_pos h
  rw [←edge_count] at hp
  exact Fintype.card_pos_iff.mp hp

def mask (E : Edge I) : Plan I (Fintype.card I-2) 0 :=
  ⟨(E.valᶜ,∅),by simp [card_compl,edge_size]⟩

def omitted (p : Plan I (Fintype.card I-2) 0) (E : Edge I) : Prop :=
  Disjoint E.val p.val.1

theorem some_omitted (hn : 2 ≤ Fintype.card I) (p : Plan I (Fintype.card I-2) 0) :
    ∃ E : Edge I, omitted p E := by
  have hk := p.property.1
  have hc : 2 ≤ p.val.1ᶜ.card := by rw [card_compl]; omega
  obtain ⟨s,hs,he⟩ := exists_subset_card_eq hc
  exact ⟨⟨s,mem_powersetCard.mpr ⟨subset_univ _,he⟩⟩,
    disjoint_left.mpr fun _ hi => mem_compl.mp (hs hi)⟩

theorem pair_within (E : Edge I) (z : ℂ) :
    Within (pair (left E) (right E) z) {E.val} := by
  intro a b hab hn
  rw [pair,Matrix.smul_apply,plane_raw (edge_ne E),ite_eq_right hab] at hn
  split at hn
  · obtain ⟨rfl,rfl⟩ := ‹a = left E ∧ b = right E›
    exact mem_singleton.mpr (edge_eq E).symm
  split at hn
  · obtain ⟨rfl,rfl⟩ := ‹a = right E ∧ b = left E›
    exact mem_singleton.mpr (by rw [edge_eq E,pair_comm])
  · simp at hn

theorem miss_hidden {p : Plan I (Fintype.card I-2) 0} {E : Edge I}
    (hm : omitted p E) (z : ℂ) :
    Miss p (unorderedHits (pair (left E) (right E) z)) := by
  intro a b _ hhit
  obtain ⟨⟨x,y⟩,hxy,hE⟩ := mem_image.mp hhit
  have he := (hit_mem_iff _ _).mp hxy
  have he' := mem_singleton.mp (pair_within E z x y he.1 he.2)
  change ({x,y} : Finset I) = {a,b} at hE
  rw [hE] at he'
  have h₀ := card_eq_zero.mp (Nat.eq_zero_of_le_zero p.property.2)
  exact ⟨disjoint_left.mp hm (by rw [←he']; simp),by simp [h₀]⟩

theorem only_omitted {A : Matrix I I ℂ} {E : Edge I} (hm : Miss (mask E) (unorderedHits A))
    (hij : i ≠ j) (hne : A i j ≠ 0) : ({i,j} : Finset I) = E.val := by
  have h₁ := within_support A i j hij hne
  have h₂ : ({j,i} : Finset I) ∈ unorderedHits A := by rwa [pair_comm]
  have hi := not_not.mp (fun hn => (hm j i hij.symm h₂).1 (mem_compl.mpr hn))
  have hj := not_not.mp (fun hn => (hm i j hij h₁).1 (mem_compl.mpr hn))
  exact eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
    (by rw [edge_size,card_pair hij])

end P10.Two
#print axioms P10.Two.some_omitted
#print axioms P10.Two.miss_hidden
#print axioms P10.Two.only_omitted
