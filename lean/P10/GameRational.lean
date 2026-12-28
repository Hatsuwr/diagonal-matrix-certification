module

public import P10.GameRigid

@[expose] public section

/-! A finite zero-one game has a rational optimal distribution. -/
noncomputable section
open Finset
open scoped Classical
namespace P10.Rational
variable {A C : Type} [Fintype A] [Fintype C]

def region (R : A → Finset C) (q : ℝ) : Set (C → ℝ) :=
  {w | (∀ c, 0 ≤ w c) ∧ (∑ c, w c = 1) ∧ ∀ a, ∑ c ∈ R a, w c ≤ q}

omit [Fintype A] in
theorem region_compact (R : A → Finset C) (q : ℝ) : IsCompact (region R q) := by
  have hc : IsClosed (region R q) := by
    simp only [region,Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun c => isClosed_le continuous_const (continuous_apply c))
      (IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_iInter fun a => isClosed_le ?_ continuous_const))
    all_goals fun_prop
  have hs : region R q ⊆ Set.Icc 0 1 := by
    rintro w ⟨hw,he,_⟩
    exact ⟨hw,fun i => (single_le_sum (f:=w) (fun j _ => hw j) (mem_univ i)).trans_eq he⟩
  exact isCompact_Icc.of_isClosed_subset hc hs

def shift (φ : ℝ →+ ℝ) (u x : ℝ) := x + u * φ x

theorem perturb (R : A → Finset C) (q : ℝ) {w : C → ℝ} (hw : w ∈ region R q)
    (hq : 0 ≤ q) (φ : ℝ →+ ℝ) (ho : φ 1 = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ u : ℝ, |u| ≤ t →
      0 ≤ shift φ u q ∧ (fun c => shift φ u (w c)) ∈ region R (shift φ u q) := by
  let s a := q - ∑ c ∈ R a, w c
  obtain ⟨t,ht,h⟩ := small φ (insert q (univ.image w ∪ univ.image s))
  refine ⟨t,ht,fun u hu => ⟨h u hu q (mem_insert_self ..) hq,?_,?_,?_⟩⟩
  · intro c
    exact h u hu (w c) (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem w (mem_univ c)))) (hw.1 c)
  · simp only [shift,Finset.sum_add_distrib,← Finset.mul_sum,← map_sum,hw.2.1,ho,mul_zero,add_zero]
  · intro a
    have hh := h u hu (s a) (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem s (mem_univ a))))
      (sub_nonneg.mpr (hw.2.2 a))
    simp only [s,map_sub,map_sum] at hh
    simp only [shift,Finset.sum_add_distrib,← Finset.mul_sum]
    linarith

def mass2 (w : C → ℝ) := ∑ c, (w c)^2

theorem symmetric (w : C → ℝ) (φ : ℝ →+ ℝ) (t : ℝ) :
    mass2 (fun c => shift φ t (w c)) + mass2 (fun c => shift φ (-t) (w c)) =
      2 * mass2 w + 2 * (∑ c, (t * φ (w c)) ^ 2) := by
  simp only [mass2,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro c _
  unfold shift
  ring

theorem rational_optimum (R : A → Finset C) (q : ℝ)
    (hq : IsLeast {b : ℝ | 0 ≤ b ∧ (region R b).Nonempty} q) :
    (∃ t : ℚ, (t:ℝ) = q) ∧ ∃ w : C → ℚ, (fun c => (w c : ℝ)) ∈ region R q := by
  obtain ⟨w,hw,hm⟩ := (region_compact R q).exists_isMaxOn
    (f:=mass2) hq.1.2 (by unfold mass2; fun_prop)
  have hrigid (φ : ℝ →+ ℝ) (ho : φ 1 = 0) : φ q = 0 ∧ ∀ i, φ (w i) = 0 := by
    obtain ⟨t,ht,h⟩ := perturb R q hw hq.1.1 φ ho
    obtain ⟨hp,h₁⟩ := h t (abs_of_pos ht).le
    obtain ⟨hn,h₂⟩ := h (-t) (by rw [abs_neg,abs_of_pos ht])
    have h₃ := hq.2 (show shift φ t q ∈ _ from ⟨hp,_,h₁⟩)
    have h₄ := hq.2 (show shift φ (-t) q ∈ _ from ⟨hn,_,h₂⟩)
    have hq₀ : φ q = 0 := by
      unfold shift at h₃ h₄
      exact (mul_eq_zero.mp (show t * φ q = 0 by linarith)).resolve_left ht.ne'
    refine ⟨hq₀,fun i => ?_⟩
    have he : ∀ u, shift φ u q = q := by simp [shift,hq₀]
    rw [he] at h₁ h₂
    have hb : (t * φ (w i))^2 ≤ ∑ c, (t * φ (w c))^2 :=
      single_le_sum (f:=fun c => (t * φ (w c))^2) (fun c _ => sq_nonneg _) (mem_univ i)
    have hz : (t * φ (w i))^2 = 0 := by
      have ht₁ : mass2 (fun c => shift φ t (w c)) ≤ mass2 w := hm h₁
      have ht₂ : mass2 (fun c => shift φ (-t) (w c)) ≤ mass2 w := hm h₂
      have hsum := add_le_add ht₁ ht₂
      rw [symmetric] at hsum
      linarith only [hsum,hb,sq_nonneg (t * φ (w i))]
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hz)).resolve_left ht.ne'
  refine ⟨rat_of_rigid q (fun φ ho => (hrigid φ ho).1),?_⟩
  choose f hf using fun i => rat_of_rigid (w i) (fun φ ho => (hrigid φ ho).2 i)
  exact ⟨f,by simpa only [hf] using hw⟩

#print axioms rational_optimum
end P10.Rational
