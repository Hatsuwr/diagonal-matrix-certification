module

public import RPC.UpperUnreadPairs
public import RPC.UpperClean

@[expose] public section

noncomputable section
open Matrix Finset UpperSampling UpperUnreadPairs
open scoped Classical ComplexOrder BigOperators
namespace UpperUnreadMatrix

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "n" => Fintype.card I

def pairSet (z : I × I) : Finset I := {z.1,z.2}

def unorderedHits (A : Matrix I I ℂ) : Finset (Finset I) :=
  (UpperSampling.hitPairs A).image pairSet

theorem hit_mem_iff (A : Matrix I I ℂ) (z : I × I) :
    z ∈ UpperSampling.hitPairs A ↔ z.1 ≠ z.2 ∧ A z.1 z.2 ≠ 0 := by
  simp [UpperSampling.hitPairs]

theorem active_mem_iff (A : Matrix I I ℂ) (j : I) :
    j ∈ UpperSampling.activeColumns A ↔ ∃ i, i ≠ j ∧ A i j ≠ 0 := by
  simp [UpperSampling.activeColumns]

omit [Fintype I] in
theorem pairSet_swap (z : I × I) :
    pairSet (z.2,z.1) = pairSet z := by
  ext i
  simp [pairSet, or_comm]

omit [Fintype I] in
theorem pairSet_card (z : I × I) (hz : z.1 ≠ z.2) :
    (pairSet z).card = 2 := by
  exact Finset.card_pair hz

omit [Fintype I] in
/-- Two distinct ordered endpoints give the same unordered pair if and
    only if their ordering is equal or reversed. -/
theorem pairSet_cases {z z' : I × I} (hz : z.1 ≠ z.2)
    (he : pairSet z = pairSet z') :
    (z.1 = z'.1 ∧ z.2 = z'.2) ∨
      (z.1 = z'.2 ∧ z.2 = z'.1) := by
  have h1 : z.1 = z'.1 ∨ z.1 = z'.2 := by
    have hm : z.1 ∈ pairSet z' := by
      rw [← he]
      simp [pairSet]
    simpa [pairSet] using hm
  have h2 : z.2 = z'.1 ∨ z.2 = z'.2 := by
    have hm : z.2 ∈ pairSet z' := by
      rw [← he]
      simp [pairSet]
    simpa [pairSet] using hm
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact False.elim (hz (h1.trans h2.symm))
  · exact Or.inl ⟨h1,h2⟩
  · exact Or.inr ⟨h1,h2⟩
  · exact False.elim (hz (h1.trans h2.symm))

omit [Fintype I] [DecidableEq I] in
theorem hermitian_zero_swap (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (i j : I) (hz : A i j = 0) : A j i = 0 := by
  rw [← hA.apply j i, hz, star_zero]

theorem hit_swap (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (z : I × I) (hz : z ∈ UpperSampling.hitPairs A) :
    (z.2,z.1) ∈ UpperSampling.hitPairs A := by
  have hh := (hit_mem_iff A z).mp hz
  apply (hit_mem_iff A (z.2,z.1)).mpr
  refine ⟨hh.1.symm, ?_⟩
  intro hzero
  exact hh.2 (hermitian_zero_swap A hA z.2 z.1 hzero)

theorem hit_endpoints_active (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (z : I × I) (hz : z ∈ UpperSampling.hitPairs A) :
    z.1 ∈ UpperSampling.activeColumns A ∧
      z.2 ∈ UpperSampling.activeColumns A := by
  have hh := (hit_mem_iff A z).mp hz
  have hs := (hit_mem_iff A (z.2,z.1)).mp (hit_swap A hA z hz)
  exact ⟨(active_mem_iff A z.1).mpr ⟨z.2,hs.1,hs.2⟩,
    (active_mem_iff A z.2).mpr ⟨z.1,hh.1,hh.2⟩⟩

theorem unorderedHits_shape (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    ∀ E ∈ unorderedHits A, E.card = 2 ∧
      E ⊆ UpperSampling.activeColumns A := by
  intro E hE
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hE
  rw [← he]
  refine ⟨pairSet_card z ((hit_mem_iff A z).mp hz).1, ?_⟩
  intro i hi
  have hh : i = z.1 ∨ i = z.2 := by simpa [pairSet] using hi
  rcases hh with h | h
  · exact h.symm ▸ (hit_endpoints_active A hA z hz).1
  · exact h.symm ▸ (hit_endpoints_active A hA z hz).2

/-- One oriented scalar call reports zero iff the corresponding
    unordered edge misses. No dependence on which orientation is used. -/
theorem pair_not_hit_iff_zero (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (z : I × I) (hz : z.1 ≠ z.2) :
    pairSet z ∉ unorderedHits A ↔ A z.1 z.2 = 0 := by
  constructor
  · intro hm
    by_contra hn
    apply hm
    exact Finset.mem_image.mpr ⟨z,(hit_mem_iff A z).mpr ⟨hz,hn⟩,rfl⟩
  · intro hzero hm
    obtain ⟨z',hz',he⟩ := Finset.mem_image.mp hm
    have hh := (hit_mem_iff A z').mp hz'
    rcases pairSet_cases hh.1 he with hsame | hsw
    · exact hh.2 (by rw [hsame.1,hsame.2,hzero])
    · exact hh.2 (by
        rw [hsw.1,hsw.2]
        exact hermitian_zero_swap A hA z.1 z.2 hzero)

omit [Fintype I] in
theorem pairSet_eq_of_mem (E : Finset I) (hE : E.card = 2)
    (i j : I) (hi : i ∈ E) (hj : j ∈ E) (hij : i ≠ j) :
    pairSet (i,j) = E := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    have hh : x = i ∨ x = j := by simpa [pairSet] using hx
    rcases hh with h | h
    · exact h.symm ▸ hi
    · exact h.symm ▸ hj
  · rw [hE, pairSet_card (i,j) hij]

theorem edge_not_hit_iff_zero (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (E : Finset I) (hE : E.card = 2) :
    E ∉ unorderedHits A ↔
      ∀ i ∈ E, ∀ j ∈ E, i ≠ j → A i j = 0 := by
  constructor
  · intro hm i hi j hj hij
    apply (pair_not_hit_iff_zero A hA (i,j) hij).mp
    rwa [pairSet_eq_of_mem E hE i j hi hj hij]
  · intro hzero hm
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hm
    have hh := (hit_mem_iff A z).mp hz
    have h1 : z.1 ∈ E := by rw [← he]; simp [pairSet]
    have h2 : z.2 ∈ E := by rw [← he]; simp [pairSet]
    exact hh.2 (hzero z.1 h1 z.2 h2 hh.1)

omit [Fintype I] in
/- Optional A-independent orientation witness for any cardinal-two set.
   Finset.card_eq_two exact output shape is a first API check. -/
theorem exists_orientation (E : Finset I) (hE : E.card = 2) :
    ∃ z : I × I, z.1 ≠ z.2 ∧ pairSet z = E := by
  obtain ⟨i,j,hij,hijE⟩ := Finset.card_eq_two.mp hE
  exact ⟨(i,j),hij,by simpa [pairSet] using hijE.symm⟩

def chosenOrientation (E : Finset I) (hE : E.card = 2) : I × I :=
  Classical.choose (exists_orientation E hE)

omit [Fintype I] in
theorem chosenOrientation_spec (E : Finset I) (hE : E.card = 2) :
    (chosenOrientation E hE).1 ≠ (chosenOrientation E hE).2 ∧
      pairSet (chosenOrientation E hE) = E :=
  Classical.choose_spec (exists_orientation E hE)

theorem scalar_observation_iff (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (E : Finset I) (hE : E.card = 2) :
    E ∉ unorderedHits A ↔
      A (chosenOrientation E hE).1 (chosenOrientation E hE).2 = 0 := by
  have hs := chosenOrientation_spec E hE
  simpa only [hs.2] using
    pair_not_hit_iff_zero A hA (chosenOrientation E hE) hs.1

/-- An arbitrary enumeration distinguishes the two orientations; no
    order structure on I is imposed or consulted by the actual sampling. -/
def orientBit (ord : I ≃ Fin n) (z : I × I) : Bool :=
  if ord z.1 < ord z.2 then true else false

omit [DecidableEq I] in
theorem orientBit_swap (ord : I ≃ Fin n) (z : I × I)
    (hz : z.1 ≠ z.2) :
    orientBit ord (z.2,z.1) = Bool.not (orientBit ord z) := by
  have hne : ord z.1 ≠ ord z.2 := fun h => hz (ord.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · simp [orientBit,h,not_lt_of_ge h.le]
  · simp [orientBit,h,not_lt_of_ge h.le]

def encodeHit (A : Matrix I I ℂ) (ord : I ≃ Fin n)
    (z : ↥(UpperSampling.hitPairs A)) : Bool × ↥(unorderedHits A) :=
  (orientBit ord z.val, ⟨pairSet z.val,
    Finset.mem_image.mpr ⟨z.val,z.property,rfl⟩⟩)

theorem encodeHit_injective (A : Matrix I I ℂ) (ord : I ≃ Fin n) :
    Function.Injective (encodeHit A ord) := by
  intro x y hxy
  have hx := (hit_mem_iff A x.val).mp x.property
  have hs : pairSet x.val = pairSet y.val :=
    congrArg (fun z : Bool × ↥(unorderedHits A) => z.2.val) hxy
  have hb : orientBit ord x.val = orientBit ord y.val :=
    congrArg Prod.fst hxy
  rcases pairSet_cases hx.1 hs with hsame | hsw
  · exact Subtype.ext (Prod.ext hsame.1 hsame.2)
  · have hswap : y.val = (x.val.2,x.val.1) :=
      Prod.ext hsw.2.symm hsw.1.symm
    rw [hswap, orientBit_swap ord x.val hx.1] at hb
    cases he : orientBit ord x.val <;> simp [he] at hb

theorem encodeHit_surjective (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (ord : I ≃ Fin n) :
    Function.Surjective (encodeHit A ord) := by
  rintro ⟨b,E⟩
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp E.property
  have hh := (hit_mem_iff A z).mp hz
  by_cases hb : orientBit ord z = b
  · refine ⟨⟨z,hz⟩, ?_⟩
    exact Prod.ext hb (Subtype.ext he)
  · refine ⟨⟨(z.2,z.1),hit_swap A hA z hz⟩, ?_⟩
    apply Prod.ext
    · change orientBit ord (z.2,z.1) = b
      rw [orientBit_swap ord z hh.1]
      cases hbo : orientBit ord z <;> cases b <;> simp_all
    · exact Subtype.ext ((pairSet_swap z).trans he)

/-- An honest two-to-one equivalence, not division/floor arithmetic. -/
def orderedHitEquiv (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (ord : I ≃ Fin n) :
    ↥(UpperSampling.hitPairs A) ≃ (Bool × ↥(unorderedHits A)) :=
  Equiv.ofBijective (encodeHit A ord)
    ⟨encodeHit_injective A ord, encodeHit_surjective A hA ord⟩

theorem unorderedHits_card_twice (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    (unorderedHits A).card * 2 = (UpperSampling.hitPairs A).card := by
  classical
  let ord : I ≃ Fin n := (Fintype.equivOfCardEq (Fintype.card_fin n)).symm
  have h := Fintype.card_congr (orderedHitEquiv A hA ord)
  simpa [Fintype.card_prod, Fintype.card_coe, Nat.mul_comm] using h.symm

theorem actual_matching_iff (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (k e' : ℕ) (a : UnreadTape I) :
    a ∈ matchingUnreadTapes (UpperSampling.activeColumns A)
      (unorderedHits A) k e' ↔
      a ∈ allUnreadTapes k e' ∧
      (∀ j ∈ a.1, ∀ i, i ≠ j → A i j = 0) ∧
      (∀ E ∈ a.2, ∀ i ∈ E, ∀ j ∈ E, i ≠ j → A i j = 0) := by
  simp only [matchingUnreadTapes, allUnreadTapes, Finset.mem_sigma,
    UpperSampling.matchedColumns, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hC,hCd⟩,⟨hE,hEd⟩⟩
    refine ⟨⟨hC,hE⟩, ?_, ?_⟩
    · intro j hj i hij
      by_contra hn
      exact Finset.disjoint_left.mp hCd hj
        ((active_mem_iff A j).mpr ⟨i,hij,hn⟩)
    · intro E hmem
      have hu : E ∈ unreadPairs a.1 :=
        (Finset.mem_powersetCard.mp hE).1 hmem
      have hc : E.card = 2 := (Finset.mem_powersetCard.mp hu).2
      exact (edge_not_hit_iff_zero A hA E hc).mp
        (Finset.disjoint_left.mp hEd hmem)
  · rintro ⟨⟨hC,hE⟩,hcol,hrow⟩
    refine ⟨⟨hC,Finset.disjoint_left.mpr ?_⟩,
      ⟨hE,Finset.disjoint_left.mpr ?_⟩⟩
    · intro j hj ha
      obtain ⟨i,hij,hn⟩ := (active_mem_iff A j).mp ha
      exact hn (hcol j hj i hij)
    · intro E hm hh
      have hu : E ∈ unreadPairs a.1 :=
        (Finset.mem_powersetCard.mp hE).1 hm
      have hc : E.card = 2 := (Finset.mem_powersetCard.mp hu).2
      exact (edge_not_hit_iff_zero A hA E hc).mpr (hrow E hm) hh

/-- Total observation function; the arbitrary ill-shaped branch is
    never queried by a member of allUnreadTapes. Selection uses E alone. -/
def scalarObservation (A : Matrix I I ℂ) (E : Finset I) : ℂ :=
  if hE : E.card = 2 then
    A (chosenOrientation E hE).1 (chosenOrientation E hE).2
  else 0

theorem scalarObservation_zero_iff (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (E : Finset I) (hE : E.card = 2) :
    scalarObservation A E = 0 ↔ E ∉ unorderedHits A := by
  rw [scalarObservation, dite_eq_left hE]
  exact (scalar_observation_iff A hA E hE).symm

theorem allUnread_edge_card (k e' : ℕ) (a : UnreadTape I)
    (ha : a ∈ allUnreadTapes k e') (E : Finset I) (hE : E ∈ a.2) :
    E.card = 2 := by
  have hs : a.1 ∈ columns k ∧ a.2 ∈ (unreadPairs a.1).powersetCard e' :=
    Finset.mem_sigma.mp ha
  have he : E ∈ unreadPairs a.1 := (Finset.mem_powersetCard.mp hs.2).1 hE
  exact (Finset.mem_powersetCard.mp he).2

/-- One actual scalar observation per selected unordered edge. -/
theorem actual_matching_observations_iff (A : Matrix I I ℂ)
    (hA : A.IsHermitian) (k e' : ℕ) (a : UnreadTape I) :
    a ∈ matchingUnreadTapes (UpperSampling.activeColumns A)
      (unorderedHits A) k e' ↔
      a ∈ allUnreadTapes k e' ∧
      (∀ j ∈ a.1, ∀ i, i ≠ j → A i j = 0) ∧
      (∀ E ∈ a.2, scalarObservation A E = 0) := by
  rw [actual_matching_iff A hA k e' a]
  constructor
  · rintro ⟨ha,hcol,hscalar⟩
    refine ⟨ha,hcol,?_⟩
    intro E hE
    have hc := allUnread_edge_card k e' a ha E hE
    exact (scalarObservation_zero_iff A hA E hc).mpr
      ((edge_not_hit_iff_zero A hA E hc).mpr (hscalar E hE))
  · rintro ⟨ha,hcol,hscalar⟩
    refine ⟨ha,hcol,?_⟩
    intro E hE
    have hc := allUnread_edge_card k e' a ha E hE
    exact (edge_not_hit_iff_zero A hA E hc).mp
      ((scalarObservation_zero_iff A hA E hc).mp (hscalar E hE))

/-- Plug the actual edge set into the exact unordered probability formula.
    Keep unordered cardinality directly in the binomial; the twice lemma
    above permits ordered-count conversion separately. -/
theorem actual_unread_prob_eq (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (k e' : ℕ) :
    unreadMatchProb (UpperSampling.activeColumns A) (unorderedHits A) k e' =
      (((n-(UpperSampling.activeColumns A).card).choose k : ℝ)/(n : ℕ).choose k) *
      (((((n-k).choose 2)-(unorderedHits A).card).choose e' : ℝ) /
        ((n-k).choose 2).choose e') :=
  unreadMatchProb_eq (UpperSampling.activeColumns A) (unorderedHits A)
    k e' (unorderedHits_shape A hA)

end UpperUnreadMatrix
