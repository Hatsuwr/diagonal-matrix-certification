module

public import RPC.UpperSampling
public import Mathlib.Data.Finset.Sigma

@[expose] public section

noncomputable section
open Finset UpperSampling
open scoped Classical BigOperators
namespace UpperUnreadPairs
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Unordered pairs represented canonically as two-element finite sets. -/
def unreadPairs (C : Finset I) : Finset (Finset I) :=
  ((Finset.univ : Finset I) \ C).powersetCard 2

/-- Reuse the exact disjoint-subset counting argument of
    UpperSampling.matchedColumns_eq with arbitrary finite universe. -/
theorem disjointChoices_eq {J : Type} [DecidableEq J]
    (U H : Finset J) (e' : ℕ) :
    (U.powersetCard e').filter (fun E => Disjoint E H) =
      (U \ H).powersetCard e' := by
  ext E
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub,hcard⟩,hdis⟩
    refine ⟨?_,hcard⟩
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hsub hx, fun h =>
      Finset.disjoint_left.mp hdis hx h⟩
  · rintro ⟨hsub,hcard⟩
    refine ⟨⟨?_,hcard⟩, Finset.disjoint_left.mpr ?_⟩
    · intro x hx
      exact (Finset.mem_sdiff.mp (hsub hx)).1
    · intro x hx hh
      exact (Finset.mem_sdiff.mp (hsub hx)).2 hh

theorem disjointChoices_card {J : Type} [DecidableEq J]
    (U H : Finset J) (hH : H ⊆ U) (e' : ℕ) :
    ((U.powersetCard e').filter (fun E => Disjoint E H)).card =
      (U.card-H.card).choose e' := by
  rw [disjointChoices_eq, Finset.card_powersetCard]
  have hc : (U \ H).card = U.card-H.card := by
    simpa using Finset.card_sdiff_of_subset hH
  rw [hc]

theorem unreadPairs_card (C : Finset I) {k : ℕ} (hC : C ∈ columns k) :
    (unreadPairs C).card = (Fintype.card I-k).choose 2 := by
  have hcard : C.card = k := (Finset.mem_powersetCard.mp hC).2
  have hc : ((Finset.univ : Finset I) \ C).card = Fintype.card I-C.card := by
    simpa using Finset.card_sdiff_of_subset (Finset.subset_univ C)
  rw [unreadPairs, Finset.card_powersetCard, hc, hcard]

/-- Abstract detector edge set H is on active vertices.  The actual
    matrix adapter still has to define H and prove this property. -/
theorem hits_subset_unread (active C : Finset I) (H : Finset (Finset I))
    (hdis : Disjoint C active)
    (hH : ∀ E ∈ H, E.card = 2 ∧ E ⊆ active) :
    H ⊆ unreadPairs C := by
  intro E hE
  refine Finset.mem_powersetCard.mpr ⟨?_,(hH E hE).1⟩
  intro j hj
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hC =>
    Finset.disjoint_left.mp hdis hC ((hH E hE).2 hj)⟩

/-- Scalar stage after any matching column set.  This factors through
    the fixed edge count, without assuming scalar draws are independent of C. -/
theorem matchedPairs_card (active : Finset I) (H : Finset (Finset I))
    (C : Finset I) (k e' : ℕ) (hC : C ∈ matchedColumns active k)
    (hH : ∀ E ∈ H, E.card = 2 ∧ E ⊆ active) :
    (((unreadPairs C).powersetCard e').filter (fun E => Disjoint E H)).card =
      (((Fintype.card I-k).choose 2)-H.card).choose e' := by
  have hc : C ∈ columns k ∧ Disjoint C active := Finset.mem_filter.mp hC
  rw [disjointChoices_card (unreadPairs C) H
    (hits_subset_unread active C H hc.2 hH) e', unreadPairs_card C hc.1]

abbrev UnreadTape (I : Type) := Σ _C : Finset I, Finset (Finset I)

def allUnreadTapes (k e' : ℕ) : Finset (UnreadTape I) :=
  (columns (I := I) k).sigma (fun C => (unreadPairs C).powersetCard e')

def matchingUnreadTapes (active : Finset I) (H : Finset (Finset I))
    (k e' : ℕ) : Finset (UnreadTape I) :=
  (matchedColumns active k).sigma
    (fun C => ((unreadPairs C).powersetCard e').filter (fun E => Disjoint E H))

theorem allUnreadTapes_card (k e' : ℕ) :
    (allUnreadTapes (I := I) k e').card =
      (Fintype.card I).choose k * ((Fintype.card I-k).choose 2).choose e' := by
  classical
  unfold allUnreadTapes
  rw [Finset.card_sigma]
  calc
    ∑ C ∈ columns (I := I) k, ((unreadPairs C).powersetCard e').card =
        ∑ _C ∈ columns (I := I) k, ((Fintype.card I-k).choose 2).choose e' := by
      apply Finset.sum_congr rfl
      intro C hC
      rw [Finset.card_powersetCard, unreadPairs_card C hC]
    _ = _ := by
      simp [UpperSampling.columns_card]

theorem matchingUnreadTapes_card (active : Finset I) (H : Finset (Finset I))
    (k e' : ℕ) (hH : ∀ E ∈ H, E.card = 2 ∧ E ⊆ active) :
    (matchingUnreadTapes active H k e').card =
      (Fintype.card I-active.card).choose k *
        (((Fintype.card I-k).choose 2)-H.card).choose e' := by
  classical
  unfold matchingUnreadTapes
  rw [Finset.card_sigma]
  calc
    ∑ C ∈ matchedColumns active k,
        (((unreadPairs C).powersetCard e').filter (fun E => Disjoint E H)).card =
      ∑ _C ∈ matchedColumns active k,
        (((Fintype.card I-k).choose 2)-H.card).choose e' := by
      apply Finset.sum_congr rfl
      intro C hC
      exact matchedPairs_card active H C k e' hC hH
    _ = _ := by
      simp [UpperSampling.matchedColumns_card]

def unreadMatchProb (active : Finset I) (H : Finset (Finset I)) (k e' : ℕ) : ℝ :=
  ((matchingUnreadTapes active H k e').card : ℝ) /
    (allUnreadTapes (I := I) k e').card

theorem unreadMatchProb_eq (active : Finset I) (H : Finset (Finset I))
    (k e' : ℕ) (hH : ∀ E ∈ H, E.card = 2 ∧ E ⊆ active) :
    unreadMatchProb active H k e' =
      (((Fintype.card I-active.card).choose k : ℝ)/(Fintype.card I).choose k) *
      (((((Fintype.card I-k).choose 2)-H.card).choose e' : ℝ) /
        ((Fintype.card I-k).choose 2).choose e') := by
  unfold unreadMatchProb
  rw [matchingUnreadTapes_card active H k e' hH, allUnreadTapes_card]
  push_cast
  rw [div_mul_div_comm]

/- The caller must restrict k≤n and e'≤N, so the denominator is nonzero
   in the actual sampling law.  The algebraic match identity above is
   expressed in Lean's totalized division; proving this feasibility and
   the matrix-specific unordered hit bridge is the next compile batch. -/
end UpperUnreadPairs

