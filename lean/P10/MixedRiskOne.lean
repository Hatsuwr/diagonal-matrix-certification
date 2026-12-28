module

public import P10.MixedRisk

@[expose] public section

/-! Budgets leaving exactly one unordered pair unread. We compare the
actual compact action games in both directions by replacing only their
discrete plans. The comparison preserves output distributions, tolerances
and the adversary family. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Mixed
open MeasureTheory UpperUnreadMatrix P10.Global P10.Two
open scoped ENNReal
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {k e k' e' r q : ℕ} {ε : ℝ}
    {correct realOnly total : Prop} {ρ : ℝ≥0∞}

/-- Symmetric masks match a plan precisely when every edge of the mask
is among its unordered omissions. This also accounts for reversed reads. -/
theorem miss_iff (u : Plan I k e) (H : Mask I) :
    Miss u H ↔ ∀ E : Edge I, E.val ∈ H → omitted u E := by
  constructor
  · intro hm E he
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨?_,edge_size E⟩,?_⟩
    · rw [edge_eq E] at he ⊢
      refine insert_subset (mem_compl.mpr ?_) (singleton_subset_iff.mpr (mem_compl.mpr ?_))
      · exact (hm _ _ (edge_ne E).symm (by rwa [pair_comm])).1
      · exact (hm _ _ (edge_ne E) he).1
    · intro hi
      obtain ⟨⟨a,b⟩,hab,heq⟩ := mem_image.mp hi
      change ({a,b} : Finset I) = E.val at heq
      have hne : a ≠ b := by
        intro h
        have hc := edge_size E
        rw [←heq,h] at hc
        simp at hc
      exact (hm a b hne (heq.symm ▸ he)).2 hab
  · intro h i j hij hh
    let E : Edge I := ⟨{i,j},mem_powersetCard.mpr ⟨subset_univ _,card_pair hij⟩⟩
    obtain ⟨hc,he⟩ := mem_sdiff.mp (h E hh)
    refine ⟨mem_compl.mp ((mem_powersetCard.mp hc).1 (show j ∈ ({i,j} : Finset I) by simp)),?_⟩
    exact fun hp => he (mem_image.mpr ⟨(i,j),hp,rfl⟩)

theorem mask_omitted (E F : Edge I) : omitted (mask E) F ↔ F = E := by
  have h : omitted (mask E) F ↔ F.val ⊆ E.val := by
    simp [omitted,unread,mask,mem_powersetCard,edge_size]
  rw [h]
  exact ⟨fun hh => Subtype.ext (eq_of_subset_of_card_le hh (by rw [edge_size,edge_size])),
    by rintro rfl; exact Subset.rfl⟩

theorem plan_omits_one (h : 1 ≤ missCount I k e) (u : Plan I k e) :
    ∃ E : Edge I, ∀ H : Mask I, Miss (mask E) H → Miss u H := by
  obtain ⟨E,hE⟩ := card_pos.mp (h.trans (count_omitted u))
  refine ⟨E,fun H hm => (miss_iff u H).mpr ?_⟩
  intro F hf
  have he := (mask_omitted E F).mp ((miss_iff _ H).mp hm F hf)
  exact he.symm ▸ (mem_filter.mp hE).2

/-- Use the column budget outside the desired edge. On the remaining
vertices, read one orientation of every other edge. -/
theorem target_one (h : missCount I k e = 1) (E : Edge I) :
    ∃ u : Plan I k e, ∀ H : Mask I, Miss u H → Miss (mask E) H := by
  unfold missCount at h
  have hn : 2 ≤ Fintype.card I - min k (Fintype.card I) := by
    by_contra! hlt
    rw [Nat.choose_eq_zero_of_lt hlt] at h
    omega
  have hc : min k (Fintype.card I) ≤ E.valᶜ.card := by
    rw [card_compl,edge_size]
    omega
  obtain ⟨C,hC,hsize⟩ := exists_subset_card_eq hc
  have he : E.val ∈ Cᶜ.powersetCard 2 := by
    exact mem_powersetCard.mpr ⟨fun x hx => mem_compl.mpr fun hy =>
      mem_compl.mp (hC hy) hx,edge_size E⟩
  let U := (Cᶜ.powersetCard 2).erase E.val
  have hu : U.card ≤ e := by
    unfold U
    rw [card_erase_of_mem he,card_powersetCard,card_compl,hsize]
    omega
  have orient (F : Finset I) : ∃ a : I × I, F.card = 2 → ({a.1,a.2} : Finset I) = F := by
    by_cases hf : F.card = 2
    · obtain ⟨i,j,_,hij⟩ := card_eq_two.mp hf
      exact ⟨(i,j),fun _ => hij.symm⟩
    · exact ⟨(left E,right E),fun hh => (hf hh).elim⟩
  choose f hf using orient
  let u : Plan I k e := ⟨(C,U.image f),hsize.le.trans (min_le_left _ _),card_image_le.trans hu⟩
  refine ⟨u,fun H hm => (miss_iff _ H).mpr ?_⟩
  intro F hF
  obtain ⟨hs,hg⟩ := mem_sdiff.mp ((miss_iff u H).mp hm F hF)
  refine (mask_omitted E F).mpr (Subtype.ext ?_)
  by_contra hne
  exact hg (mem_image.mpr ⟨f F.val,mem_image.mpr ⟨F.val,mem_erase.mpr ⟨hne,hs⟩,rfl⟩,
    hf F.val (edge_size F)⟩)

theorem simulate (h : ∀ u : Plan I k e, ∃ v : Plan I k' e',
    ∀ H : Mask I, Miss v H → Miss u H) (r : ℕ) (ε : ℝ) (correct realOnly : Prop) :
    Game.value (game I k' e' r ε correct realOnly) ≤
      Game.value (game I k e r ε correct realOnly) := by
  choose f hf using h
  let fit (x : Game.Pattern I k e) : Game.Pattern I k' e' := ⟨f x.plan⟩
  let g : Plays I k e r ε correct → Plays I k' e' r ε correct :=
    fun x => (fit x.1,x.2)
  have hc : Continuous g :=
    ((continuous_of_discreteTopology (f := fit)).comp continuous_fst).prodMk continuous_snd
  apply le_iInf
  intro μ
  let ν : Measure (Plays I k e r ε correct) := μ
  have hν : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (μ : Measure (Plays I k e r ε correct)))
  have hp : IsProbabilityMeasure (ν.map g) := by
    constructor
    rw [Measure.map_apply hc.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]
  refine iInf_le_of_le ⟨ν.map g,hp⟩ (iSup_le ?_)
  intro A
  refine le_trans ?_ (le_iSup (Game.cost (game I k e r ε correct realOnly) μ) A)
  change (ν.map g) (Game.bad A.val) ≤ ν (Game.bad A.val)
  rw [Measure.map_apply hc.measurable (Game.bad_open A.val).measurableSet]
  apply measure_mono
  intro x hx
  exact ⟨hf x.1.plan _ hx.1,hx.2⟩

theorem value_one (h : missCount I k e = 1) (r : ℕ) (ε : ℝ) (correct realOnly : Prop) :
    Game.value (game I k e r ε correct realOnly) =
      Game.value (Two.game I r ε correct realOnly) := by
  have hs : 2 ≤ Fintype.card I := by
    unfold missCount at h
    by_contra! hlt
    rw [Nat.choose_eq_zero_of_lt (show Fintype.card I - min k (Fintype.card I) < 2 by omega)] at h
    omega
  have htwo : 1 ≤ missCount I (Fintype.card I - 2) 0 := by
    unfold missCount
    rw [show Fintype.card I - min (Fintype.card I - 2) (Fintype.card I) = 2 by omega]
    decide
  refine le_antisymm (simulate ?_ r ε correct realOnly) (simulate ?_ r ε correct realOnly)
  · intro u
    obtain ⟨E,hE⟩ := plan_omits_one htwo u
    obtain ⟨v,hv⟩ := target_one h E
    exact ⟨v,fun H hm => hE H (hv H hm)⟩
  · intro u
    obtain ⟨E,hE⟩ := plan_omits_one h.ge u
    exact ⟨mask E,hE⟩

theorem least_one (h : missCount I k e = 1) (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hε : 0 ≤ ε) (hρ : ρ ≤ 1) (correct realOnly total : Prop) :
    IsLeast (bounds I k e r ε correct realOnly total ρ)
      (ρ * Game.value (Two.game I r ε correct realOnly)) := by
  rw [←value_one h]
  exact least k e hr hn hε hρ correct realOnly total

end P10.Mixed
