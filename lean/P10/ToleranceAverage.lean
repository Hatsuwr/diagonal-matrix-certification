module

public import P10.ToleranceSeparation

@[expose] public section

/-! A finite mixture lemma. If every input improves at least one
component by a fixed amount, the supremum also decreases strictly.
No continuity of the support of an input is needed. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder ENNReal
namespace P10.Window
open MeasureTheory UpperUnreadMatrix P10.Global P10.Two
open P10.Mixed (unread missCount)

set_option maxHeartbeats 750000

theorem saved_term {J : Type} [Fintype J] {p : ℝ≥0∞} (hp : p < 1)
    {f g : J → ℝ≥0∞} (h : ∀ i, f i ≤ g i) (a : J) (hf : f a ≤ p) (hg : g a = 1) :
    (∑ i, f i) + (1-p) ≤ ∑ i, g i := by
  have ht : (∑ i : J, if i=a then 1-p else 0) = 1-p := by simp
  rw [←ht,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i=a
  · subst i
    rw [ite_eq_left rfl,hg]
    exact (add_le_add_left hf _).trans_eq (add_tsub_cancel_of_le hp.le)
  rw [ite_eq_right hi,add_zero]
  exact h i

theorem strict_average {J X W : Type} [Fintype J] [Nonempty J] [MeasurableSpace X]
    [Nonempty W] (bad : W → Set X) (hm : ∀ w, MeasurableSet (bad w))
    (ν : J → Measure X) (hν : ∀ j, IsProbabilityMeasure (ν j))
    {p b : ℝ≥0∞} (hp : p < 1) (hb : b ≠ ∞)
    (h : ∀ w, ∃ g : J → ℝ≥0∞, (∑ j, g j) ≤ Fintype.card J * b ∧
      (∀ j, ν j (bad w) ≤ g j) ∧ ∃ j, ν j (bad w) ≤ p ∧ g j = 1) :
    Game.value bad < b := by
  let v := (Fintype.card J : ℝ≥0∞)⁻¹
  have hv : v * Fintype.card J = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_pos.ne') (by finiteness)
  let μ := v • Measure.sum ν
  have hμ : IsProbabilityMeasure μ := by
    rw [isProbabilityMeasure_iff]
    unfold μ
    rw [smul_apply,smul_eq_mul,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    have he (j : J) : ν j Set.univ = 1 := isProbabilityMeasure_iff.mp (hν j)
    simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact hv
  let t : ProbabilityMeasure X := ⟨μ,hμ⟩
  let δ := v * (1-p)
  have hd : 0 < δ := ENNReal.mul_pos
    (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne' (tsub_pos_of_lt hp).ne'
  have hu : (⨆ w, Game.cost bad t w) + δ ≤ b := by
    rw [ENNReal.iSup_add]
    apply iSup_le
    intro w
    obtain ⟨g,hg,hc,j,hj,he⟩ := h w
    have ht := (saved_term hp (f:=fun i => ν i (bad w)) hc j hj he).trans hg
    change μ (bad w) + v * (1-p) ≤ b
    unfold μ
    rw [smul_apply,smul_eq_mul,Measure.sum_apply _ (hm w),tsum_fintype,←mul_add]
    exact (mul_le_mul' le_rfl ht).trans_eq (by rw [←mul_assoc,hv,one_mul])
  have hfin := ne_top_of_le_ne_top hb ((le_add_right le_rfl).trans hu)
  refine lt_of_le_of_lt (iInf_le _ t) (lt_of_lt_of_le ?_ hu)
  simpa only [add_zero] using ENNReal.add_lt_add_left hfin hd

variable {I : Type} [Fintype I] [DecidableEq I] {k e : ℕ}

abbrev Slot (I : Type) [Fintype I] := (Edge I × Edge I) × Equiv.Perm I

def envelope (P : Edge I → Edge I → Plan I k e) (E : Edge I) (j : Slot I) :=
  marker (unread (P j.1.1 j.1.2)) E j.2

theorem envelope_bound (hn : 2 ≤ Fintype.card I) (P : Edge I → Edge I → Plan I k e)
    (hP : ∀ E F, (unread (P E F)).card = missCount I k e) (E : Edge I) :
    (∑ j, envelope P E j) ≤ Fintype.card (Slot I) * (pairRate I * missCount I k e) := by
  rw [Fintype.sum_prod_type]
  have h (a : Edge I × Edge I) :
      (∑ σ : Equiv.Perm I, envelope P E (a,σ)) ≤
        (Fintype.card (Equiv.Perm I) : ℝ≥0∞) * (pairRate I * missCount I k e) := by
    refine (symmetric_bound hn (unread (P a.1 a.2)) E).trans_eq ?_
    rw [hP,mul_left_comm]
  refine (sum_le_sum fun a _ => h a).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,Fintype.card_prod (Edge I × Edge I) (Equiv.Perm I),Nat.cast_mul]

theorem support_or_zero (hn : 2 ≤ Fintype.card I)
    {A : Matrix I I ℂ} (hA : Input (uniform I) A) :
    ∃ E : Edge I, A = diagR (uniform I) ∨
      ∃ i j, i ≠ j ∧ A i j ≠ 0 ∧ E.val = {i,j} := by
  by_cases ho : ∀ i j, i ≠ j → A i j = 0
  · obtain ⟨E⟩ := edge_nonempty hn
    refine ⟨E,Or.inl ?_⟩
    ext i j
    by_cases hij : i=j
    · subst j
      simp [diagR,hA.diag]
    · simp [diagR,ho i j hij,hij]
  push Not at ho
  obtain ⟨i,j,hij,hne⟩ := ho
  exact ⟨⟨{i,j},mem_powersetCard.mpr ⟨subset_univ _,card_pair hij⟩⟩,
    Or.inr ⟨i,j,hij,hne,rfl⟩⟩

theorem other_pair {A : Matrix I I ℂ} (hA : Input (uniform I) A) (E : Edge I)
    (hm : ¬ Miss (mask E) (unorderedHits A)) :
    ∃ F : Edge I, F ≠ E ∧ ∃ i j, i ≠ j ∧ A i j ≠ 0 ∧ F.val = {i,j} := by
  unfold Miss at hm
  push Not at hm
  obtain ⟨i,j,hij,hh,hbad⟩ := hm
  refine ⟨⟨{i,j},mem_powersetCard.mpr ⟨subset_univ _,card_pair hij⟩⟩,?_,
    i,j,hij,fun hz => ((pair_not_hit_iff_zero A hA.psd.isHermitian (i,j) hij).mpr hz) hh,rfl⟩
  intro he
  have ht : E.val = {i,j} := (congrArg Subtype.val he).symm
  simp [mask,ht] at hbad

end P10.Window
