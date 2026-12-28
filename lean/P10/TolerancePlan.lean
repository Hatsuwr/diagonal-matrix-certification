module

public import P10.MixedRisk

@[expose] public section

/-! Optimal symmetric observation plans. Start with a deterministic
plan leaving the fewest pairs unread. Relabeling it uniformly over vertex
permutations makes every unordered pair have the same miss probability. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder ENNReal
namespace P10.Window
open MeasureTheory UpperUnreadMatrix P10.Global P10.Two
open P10.Mixed (unread missCount)

set_option maxHeartbeats 750000
variable {I : Type} [Fintype I] [DecidableEq I] {k e : ℕ}

/-- A legal plan attaining the minimum unread count, even when the
entry budget exceeds the number of pairs outside the columns. -/
theorem optimal_plan (I : Type) [Fintype I] [DecidableEq I] (k e : ℕ) :
    ∃ p : Plan I k e, (unread p).card = missCount I k e := by
  obtain ⟨C,_,hC⟩ := exists_subset_card_eq (s := (univ : Finset I))
    (show min k (Fintype.card I) ≤ univ.card by rw [card_univ]; exact min_le_right _ _)
  let D := Cᶜ.powersetCard 2
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (min_le_right e D.card)
  have hpair (E : ↥S) : ∃ z : I × I, ({z.1,z.2} : Finset I) = E.val := by
    obtain ⟨i,j,_,he⟩ := card_eq_two.mp (mem_powersetCard.mp (hS E.property)).2
    exact ⟨(i,j),he.symm⟩
  choose f hf using hpair
  let p : Plan I k e := ⟨(C,S.attach.image f),hC.le.trans (min_le_left _ _),
    card_image_le.trans (by rw [card_attach,hs]; exact min_le_left _ _)⟩
  refine ⟨p,le_antisymm ?_ (Mixed.count_unread p)⟩
  have hu : unread p ⊆ D \ S := by
    intro E hE
    obtain ⟨hd,hmiss⟩ := mem_sdiff.mp hE
    refine mem_sdiff.mpr ⟨hd,fun he => hmiss ?_⟩
    let v : ↥S := ⟨E,he⟩
    exact mem_image.mpr ⟨f v,mem_image.mpr ⟨v,mem_attach _ _,rfl⟩,hf v⟩
  refine (card_le_card hu).trans ?_
  rw [card_sdiff_of_subset hS,hs]
  unfold D missCount
  rw [card_powersetCard,card_compl,hC]
  omega

def relabel (p : Plan I k e) (σ : Equiv.Perm I) : Plan I k e :=
  ⟨(p.val.1.image σ.symm,p.val.2.image fun a => (σ.symm a.1,σ.symm a.2)),
    card_image_le.trans p.property.1,card_image_le.trans p.property.2⟩

theorem missed_relabel (p : Plan I k e) (σ : Equiv.Perm I)
    {A : Matrix I I ℂ} {i j : I} (hij : i ≠ j) (hne : A i j ≠ 0)
    (hm : Miss (relabel p σ) (unorderedHits A)) :
    ({σ i,σ j} : Finset I) ∈ unread p := by
  have ht := within_support A i j hij hne
  have ht' : ({j,i} : Finset I) ∈ unorderedHits A := by rwa [pair_comm]
  obtain ⟨hj,hij'⟩ := hm i j hij ht
  obtain ⟨hi,hji'⟩ := hm j i hij.symm ht'
  have hi' : σ i ∉ p.val.1 := fun h => hi (mem_image.mpr ⟨σ i,h,σ.symm_apply_apply i⟩)
  have hj' : σ j ∉ p.val.1 := fun h => hj (mem_image.mpr ⟨σ j,h,σ.symm_apply_apply j⟩)
  have hne' := σ.injective.ne hij
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr
    ⟨insert_subset (mem_compl.mpr hi') (singleton_subset_iff.mpr (mem_compl.mpr hj')),
     card_pair hne'⟩,?_⟩
  intro h
  obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp h
  change ({a,b} : Finset I) = {σ i,σ j} at he
  have ha : a=σ i ∨ a=σ j := by simpa using (show a ∈ ({σ i,σ j} : Finset I) by rw [←he]; simp)
  have hb : b=σ i ∨ b=σ j := by simpa using (show b ∈ ({σ i,σ j} : Finset I) by rw [←he]; simp)
  have hn : a ≠ b := by
    have hc := (congrArg Finset.card he).trans (card_pair hne')
    rintro rfl
    simp at hc
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact hn rfl
  · exact hij' (mem_image.mpr ⟨_,hab,by simp⟩)
  · exact hji' (mem_image.mpr ⟨_,hab,by simp⟩)
  · exact hn rfl

theorem transitive_edges (E F : Edge I) :
    ∃ τ : Equiv.Perm I, F.val.image τ = E.val := by
  obtain ⟨i,j,hij,he⟩ := edge_vertices E
  obtain ⟨a,b,hab,hf⟩ := edge_vertices F
  let f := Equiv.swap a i
  have hfa : f a = i := Equiv.swap_apply_left a i
  have hn : i ≠ f b := hfa ▸ f.injective.ne hab
  let τ := Equiv.swap (f b) j * f
  have hτa : τ a = i := by
    rw [show τ a = Equiv.swap (f b) j (f a) from rfl,hfa,Equiv.swap_apply_of_ne_of_ne hn hij]
  have hτb : τ b = j := Equiv.swap_apply_left (f b) j
  exact ⟨τ,by rw [he,hf,image_insert,image_singleton,hτa,hτb]⟩

def marker (U : Finset (Finset I)) (E : Edge I) (σ : Equiv.Perm I) : ℝ≥0∞ :=
  if E.val.image σ ∈ U then 1 else 0

theorem symmetric_sum (U : Finset (Finset I)) (E F : Edge I) :
    ∑ σ, marker U E σ = ∑ σ, marker U F σ := by
  obtain ⟨τ,hτ⟩ := transitive_edges E F
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro σ
  unfold marker
  rw [←hτ,image_image]
  rfl

theorem symmetric_bound (hn : 2 ≤ Fintype.card I) (U : Finset (Finset I)) (E : Edge I) :
    ∑ σ, marker U E σ ≤ pairRate I *
      ((Fintype.card (Equiv.Perm I) : ℝ≥0∞) * U.card) := by
  have each (σ : Equiv.Perm I) : ∑ F : Edge I, marker U F σ ≤ (U.card : ℝ≥0∞) := by
    unfold marker
    rw [sum_boole]
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (fun F : Edge I => F.val.image σ)
      (fun F hF => (mem_filter.mp hF).2) ?_
    intro F _ G _ he
    apply Subtype.ext
    apply map_injective σ.toEmbedding
    simpa only [map_eq_image,Equiv.coe_toEmbedding] using he
  calc
    _ = pairRate I * (∑ _ : Edge I, ∑ σ, marker U E σ) := by
      rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,pairRate_cancel hn,one_mul]
    _ = pairRate I * (∑ F : Edge I, ∑ σ, marker U F σ) :=
      congrArg _ (sum_congr rfl fun F _ => symmetric_sum U E F)
    _ ≤ pairRate I * (∑ _ : Equiv.Perm I, (U.card : ℝ≥0∞)) := by
      rw [sum_comm]
      exact mul_le_mul' le_rfl (sum_le_sum fun σ _ => each σ)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

end P10.Window
