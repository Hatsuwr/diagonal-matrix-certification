module

public import RPC.UpperPairEnergy

@[expose] public section

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace UpperResidual

variable {I : Type} [Fintype I] [DecidableEq I]

def centered (A : Matrix I I ℂ) (d : I → ℝ) : Matrix I I ℂ :=
  A - Matrix.diagonal (fun i => (d i : ℂ))

theorem rank_centered_le_active (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (d : I → ℝ) (hd : ∀ i, A i i = (d i : ℂ)) :
    (centered A d).rank ≤ (UpperSampling.activeColumns A).card := by
  classical
  apply Matrix.rank_le_card_of_support_subset
  intro i hi
  change (centered A d).row i ≠ 0 at hi
  by_contra hnot
  apply hi
  funext j
  change (A - Matrix.diagonal (fun i => (d i : ℂ))) i j = 0
  rw [Matrix.sub_apply]
  by_cases hij : i=j
  · subst j
    simp [hd]
  · have hcol : A j i = 0 := by
      by_contra hz
      apply hnot
      change i ∈ UpperSampling.activeColumns A
      simp only [UpperSampling.activeColumns, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j,(fun hji => hij hji.symm),hz⟩
    have hrow : A i j = 0 := by
      rw [← hA.apply i j, hcol, star_zero]
    simp [Matrix.diagonal_apply_ne _ hij, hrow]

/-- Zero-sum centered spectrum, values bounded below by -d:
    every positive captured sum is bounded by (number of nonzeros-1)*d.
    If there is strict excess there is at least one positive eigenvalue. -/
theorem excess_le_support_minus_one (x : I → ℝ) (S : Finset I) {d : ℝ}
    (hd : 0 ≤ d) (hl : ∀ i, -d ≤ x i) (hzero : ∑ i,x i = 0)
    (hpos : 0 < ∑ i ∈ S,x i) :
    ∑ i ∈ S,x i ≤ ((Finset.univ.filter fun i => x i ≠ 0).card - 1 : ℕ) * d := by
  classical
  let N := Finset.univ.filter (fun i => x i < 0)
  let Z := Finset.univ.filter (fun i => x i ≠ 0)
  obtain ⟨a,ha,hxa⟩ : ∃ a ∈ S, 0 < x a := by
    by_contra hn
    push Not at hn
    exact (not_le_of_gt hpos) (Finset.sum_nonpos hn)
  have haN : a ∉ N := by simp [N, not_lt_of_ge hxa.le]
  have hsub : insert a N ⊆ Z := by
    intro i hi
    rcases Finset.mem_insert.mp hi with e | h
    · subst i
      simp [Z, ne_of_gt hxa]
    · have hn : x i < 0 := (Finset.mem_filter.mp h).2
      simp [Z, ne_of_lt hn]
  have hcard : N.card + 1 ≤ Z.card := by
    simpa [Finset.card_insert_of_notMem haN] using Finset.card_le_card hsub
  have hnc : N.card ≤ Z.card - 1 := by omega
  have hdecomp (i : I) : x i = max (x i) 0 - max (-x i) 0 := by
    by_cases h : 0 ≤ x i
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · have hh : x i ≤ 0 := le_of_not_ge h
      rw [max_eq_right hh, max_eq_left (neg_nonneg.mpr hh), zero_sub, neg_neg]
  have heq : (∑ i,max (x i) 0) = ∑ i,max (-x i) 0 := by
    have h : (∑ i,x i) = ∑ i, (max (x i) 0 - max (-x i) 0) :=
      Finset.sum_congr rfl fun i _ => hdecomp i
    rw [hzero, Finset.sum_sub_distrib] at h
    linarith
  have hneg (i : I) : max (-x i) 0 = if x i < 0 then -x i else 0 := by
    by_cases h : x i < 0
    · simp [h, max_eq_left (neg_nonneg.mpr h.le)]
    · simp [h, max_eq_right (neg_nonpos.mpr (le_of_not_gt h))]
  calc
    _ ≤ ∑ i ∈ S,max (x i) 0 := Finset.sum_le_sum fun i _ => le_max_left _ _
    _ ≤ ∑ i,max (x i) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => le_max_right _ _)
    _ = ∑ i ∈ N,-x i := by
      rw [heq]
      simp_rw [hneg]
      exact (Finset.sum_filter _ _).symm
    _ ≤ (N.card : ℝ)*d := by
      calc
        _ ≤ ∑ _i ∈ N,d := Finset.sum_le_sum fun i _ => by linarith [hl i]
        _ = _ := by simp
    _ ≤ ((Z.card - 1 : ℕ) : ℝ)*d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hnc) hd

end UpperResidual
