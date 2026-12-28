module

public import P10.TolerancePlan

@[expose] public section

/-! Among minimum-miss plans there is always one leaving any given
pair E unread. Under partial observation the plan can also be chosen
to read any other prescribed pair F. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder ENNReal
namespace P10.Window
open MeasureTheory UpperUnreadMatrix P10.Global P10.Two
open P10.Mixed (unread missCount)

set_option maxHeartbeats 750000
variable {I : Type} [Fintype I] [DecidableEq I] {k e : ℕ}

theorem prescribed_columns (E F : Edge I) (hk : k ≤ E.valᶜ.card) :
    ∃ C : Finset I, C ⊆ E.valᶜ ∧ C.card = k ∧
      (0 < k → F ≠ E → ¬ F.val ⊆ Cᶜ) := by
  by_cases h : 0 < k ∧ F ≠ E
  · have hn : ¬F.val ⊆ E.val := fun hs => h.2 (Subtype.ext
      (eq_of_subset_of_card_le hs (by rw [edge_size,edge_size])))
    obtain ⟨a,ha,he⟩ := Finset.not_subset.mp hn
    obtain ⟨C,hC,hC',hc⟩ := exists_subsuperset_card_eq
      (singleton_subset_iff.mpr (mem_compl.mpr he))
      (by rw [card_singleton]; exact h.1) hk
    exact ⟨C,hC',hc,fun _ _ hf => mem_compl.mp (hf ha) (singleton_subset_iff.mp hC)⟩
  obtain ⟨C,hC,hc⟩ := exists_subset_card_eq hk
  exact ⟨C,hC,hc,fun hp hn => (h ⟨hp,hn⟩).elim⟩

theorem prescribed_entries (D : Finset (Finset I)) (E F : Edge I)
    (hE : E.val ∈ D) (he : e < D.card) :
    ∃ S : Finset (Finset I), S ⊆ D ∧ S.card = e ∧ E.val ∉ S ∧
      (0 < e → F ≠ E → F.val ∈ D → F.val ∈ S) := by
  have hbound : e ≤ (D.erase E.val).card := by rw [card_erase_of_mem hE]; omega
  by_cases h : 0 < e ∧ F ≠ E ∧ F.val ∈ D
  · have hm : F.val ∈ D.erase E.val :=
      mem_erase.mpr ⟨fun heq => h.2.1 (Subtype.ext heq),h.2.2⟩
    obtain ⟨S,hF,hS,hs⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hm)
      (by rw [card_singleton]; exact h.1) hbound
    exact ⟨S,hS.trans (erase_subset _ _),hs,fun ha => notMem_erase _ _ (hS ha),
      fun _ _ _ => singleton_subset_iff.mp hF⟩
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hbound
  exact ⟨S,hS.trans (erase_subset _ _),hs,fun ha => notMem_erase _ _ (hS ha),
    fun hp hn ht => (h ⟨hp,hn,ht⟩).elim⟩

/-- Separation on partial budgets, including pure entry and pure
column budgets. Equal E and F require only missing E. -/
theorem separating_plan (hpos : 0 < missCount I k e)
    (hpart : missCount I k e < (Fintype.card I).choose 2) (E F : Edge I) :
    ∃ p : Plan I k e, (unread p).card = missCount I k e ∧ E.val ∈ unread p ∧
      (F ≠ E → F.val ∉ unread p) := by
  let K := min k (Fintype.card I)
  have hden : e < (Fintype.card I - K).choose 2 := by
    unfold missCount at hpos; unfold K; omega
  have hk : K ≤ E.valᶜ.card := by
    have hh : 2 ≤ Fintype.card I - K := Nat.le_of_not_lt (fun h =>
      by rw [Nat.choose_eq_zero_of_lt h] at hden; omega)
    rw [card_compl,edge_size]
    omega
  have hke : 0 < K ∨ 0 < e := by
    change (Fintype.card I - K).choose 2 - e < _ at hpart
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h.1,Nat.eq_zero_of_le_zero h.2] at hpart
  obtain ⟨C,hC,hc,hF⟩ := prescribed_columns E F hk
  let D := Cᶜ.powersetCard 2
  have hd : D.card = (Fintype.card I - K).choose 2 := by
    unfold D; rw [card_powersetCard,card_compl,hc]
  have hE : E.val ∈ D := mem_powersetCard.mpr
    ⟨fun x hx => mem_compl.mpr fun hh => mem_compl.mp (hC hh) hx,edge_size E⟩
  obtain ⟨S,hS,hs,he,hf⟩ := prescribed_entries D E F hE (hden.trans_eq hd.symm)
  have hpair (T : ↥S) : ∃ z : I × I, ({z.1,z.2} : Finset I) = T.val := by
    obtain ⟨i,j,_,ht⟩ := card_eq_two.mp (mem_powersetCard.mp (hS T.property)).2
    exact ⟨(i,j),ht.symm⟩
  choose f hf' using hpair
  let p : Plan I k e := ⟨(C,S.attach.image f),hc.le.trans (min_le_left _ _),
    card_image_le.trans (by rw [card_attach,hs])⟩
  have hread : p.val.2.image (fun a => ({a.1,a.2} : Finset I)) = S := by
    ext T
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨v,_,rfl⟩ := mem_image.mp ha
      rw [hf' v]
      exact v.property
    · intro h
      let v : ↥S := ⟨T,h⟩
      exact mem_image.mpr ⟨f v,mem_image.mpr ⟨v,mem_attach _ _,rfl⟩,hf' v⟩
  have hu : unread p = D \ S := by unfold unread; rw [hread]
  refine ⟨p,?_⟩
  rw [hu,card_sdiff_of_subset hS,hd,hs]
  refine ⟨rfl,mem_sdiff.mpr ⟨hE,he⟩,?_⟩
  intro hne hu'
  obtain ⟨ht,hs'⟩ := mem_sdiff.mp hu'
  rcases hke with hk'|he'
  · exact hF hk' hne (mem_powersetCard.mp ht).1
  · exact hs' (hf he' hne ht)

end P10.Window
