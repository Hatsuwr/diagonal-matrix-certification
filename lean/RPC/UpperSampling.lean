module

public import RPC.SpectralTopSet
public import Mathlib.Data.Fintype.Pi

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace UpperSampling

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev PairCalls (I : Type) (e : ℕ) := Fin e → I × I
abbrev Tape (I : Type) (e : ℕ) := Finset I × PairCalls I e

def columns (k : ℕ) : Finset (Finset I) :=
  (Finset.univ : Finset I).powersetCard k

def matchedColumns (active : Finset I) (k : ℕ) : Finset (Finset I) :=
  (columns k).filter (fun C => Disjoint C active)

def matchedPairs (Z : Finset (I × I)) (e : ℕ) : Finset (PairCalls I e) :=
  Finset.univ.filter (fun f => ∀ j,f j ∈ Z)

def allTapes (k e : ℕ) : Finset (Tape I e) :=
  (columns k).product Finset.univ

def matchingTapes (active : Finset I) (Z : Finset (I × I)) (k e : ℕ) :
    Finset (Tape I e) :=
  (matchedColumns active k).product (matchedPairs Z e)

theorem matchedColumns_eq (active : Finset I) (k : ℕ) :
    matchedColumns active k = ((Finset.univ : Finset I) \ active).powersetCard k := by
  ext C
  simp only [matchedColumns,columns,Finset.mem_filter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub,hcard⟩,hdis⟩
    refine ⟨?_,hcard⟩
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun ha =>
      Finset.disjoint_left.mp hdis hi ha⟩
  · rintro ⟨hsub,hcard⟩
    refine ⟨⟨Finset.subset_univ _,hcard⟩,Finset.disjoint_left.mpr ?_⟩
    intro i hi ha
    exact (Finset.mem_sdiff.mp (hsub hi)).2 ha

omit [DecidableEq I] in
theorem columns_card (k : ℕ) :
    (columns (I := I) k).card = (Fintype.card I).choose k := by
  simp [columns]

theorem matchedColumns_card (active : Finset I) (k : ℕ) :
    (matchedColumns active k).card = (Fintype.card I - active.card).choose k := by
  rw [matchedColumns_eq]
  have hc : ((Finset.univ : Finset I) \ active).card =
      Fintype.card I-active.card := by
    simpa using Finset.card_sdiff_of_subset (Finset.subset_univ active)
  rw [Finset.card_powersetCard,hc]

/-- Picking independently from the matching ordered pair set on every
coordinate, including e=0 and an empty set. -/
def pairEquiv (Z : Finset (I × I)) (e : ℕ) :
    ↥(matchedPairs Z e) ≃ (Fin e → ↥Z) where
  toFun f := fun j => ⟨f.1 j,(Finset.mem_filter.mp f.2).2 j⟩
  invFun g := ⟨fun j => (g j).1,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => (g j).2⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext j
    rfl
  right_inv g := by
    funext j
    apply Subtype.ext
    rfl

theorem matchedPairs_card (Z : Finset (I × I)) (e : ℕ) :
    (matchedPairs Z e).card = Z.card^e := by
  have h := Fintype.card_congr (pairEquiv Z e)
  simpa [Fintype.card_fun] using h

omit [DecidableEq I] in
theorem allTapes_card (k e : ℕ) :
    (allTapes (I := I) k e).card =
      (Fintype.card I).choose k * (Fintype.card I * Fintype.card I)^e := by
  simp [allTapes,columns_card]

theorem matchingTapes_card (active : Finset I) (Z : Finset (I × I)) (k e : ℕ) :
    (matchingTapes active Z k e).card =
      (Fintype.card I-active.card).choose k * Z.card^e := by
  simp [matchingTapes,matchedColumns_card,matchedPairs_card]

/-- Exact uniform probability of a matching tape. -/
def matchProb (active : Finset I) (Z : Finset (I × I)) (k e : ℕ) : ℝ :=
  ((matchingTapes active Z k e).card : ℝ)/(allTapes (I := I) k e).card

theorem matchProb_eq (active : Finset I) (Z : Finset (I × I)) (k e : ℕ) :
    matchProb active Z k e =
      ((Nat.choose (Fintype.card I-active.card) k : ℝ) /
        Nat.choose (Fintype.card I) k) *
      ((Z.card : ℝ)/((Fintype.card I : ℝ)*Fintype.card I))^e := by
  unfold matchProb
  rw [matchingTapes_card,allTapes_card]
  push_cast
  rw [div_pow,div_mul_div_comm]

omit [DecidableEq I] in
theorem allTapes_nonempty {k e : ℕ} (hn : 0 < Fintype.card I)
    (hk : k ≤ Fintype.card I) : (allTapes (I := I) k e).Nonempty := by
  have hc : (columns (I := I) k).Nonempty := by
    unfold columns
    apply Finset.powersetCard_nonempty.mpr
    simpa using hk
  obtain ⟨C,hC⟩ := hc
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
  exact ⟨(C,fun _ => (i,i)),Finset.mem_product.mpr ⟨hC,Finset.mem_univ _⟩⟩

/-- D has no active columns and every ordered pair matches, even diagonal
and repeated probes. The independent real issue coin contributes exactly ρ. -/
theorem issue_on_D {k e : ℕ} (hn : 0 < Fintype.card I)
    (hk : k ≤ Fintype.card I) (ρ : ℝ) :
    ρ * matchProb (∅ : Finset I) Finset.univ k e = ρ := by
  have hmatch : matchingTapes (∅ : Finset I) Finset.univ k e =
      allTapes (I := I) k e := by
    simp [matchingTapes,allTapes,matchedColumns,matchedPairs]
  have hcard : 0 < ((allTapes (I := I) k e).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (allTapes_nonempty (e := e) hn hk)
  unfold matchProb
  rw [hmatch,div_self (ne_of_gt hcard),mul_one]

omit [DecidableEq I] in
/-- Distinct sampling provides enough distinct verified columns for any
rank cap ell≤k; no iid-column replacement shortcut is assumed. -/
theorem enough_selected (C : Finset I) {ell k : ℕ}
    (hC : C ∈ columns k) (hl : ell ≤ k) :
    ∃ S : Finset I, S ⊆ C ∧ S.card = ell := by
  have hcard : C.card = k := (Finset.mem_powersetCard.mp hC).2
  have hs : (C.powersetCard ell).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa [hcard] using hl)
  obtain ⟨S,hS⟩ := hs
  exact ⟨S,(Finset.mem_powersetCard.mp hS).1,(Finset.mem_powersetCard.mp hS).2⟩

/-- Abstract exact upper: bad is the actual bad-issue event *without* the
independent issue coin; membership in the event requires a matching tape.
On favorable fixed matrices the event can be empty. -/
def jointRisk (k e : ℕ) (ρ : ℝ) (bad : Tape I e → Prop) : ℝ :=
  ρ * (((allTapes (I := I) k e).filter bad).card : ℝ) /
    (allTapes (I := I) k e).card

theorem jointRisk_le_match (active : Finset I) (Z : Finset (I × I))
    (k e : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (bad : Tape I e → Prop)
    (hbad : ∀ a ∈ allTapes (I := I) k e, bad a →
      a ∈ matchingTapes active Z k e) :
    jointRisk k e ρ bad ≤ ρ*matchProb active Z k e := by
  have hsub : ((allTapes (I := I) k e).filter bad) ⊆ matchingTapes active Z k e := by
    intro a ha
    exact hbad a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  have hc : (((allTapes (I := I) k e).filter bad).card : ℝ) ≤
      ((matchingTapes active Z k e).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  unfold jointRisk matchProb
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hc (by positivity)) hρ

/-- Strict loss threshold algebra for uniform trace-one PSD input.
If matching output satisfies loss≤1−ell/n, false issuance implies K>β.
The actual matrix residual inequality is an explicit upstream obligation. -/
theorem failure_implies_mass {eps gamma K loss : ℝ} (heps : 0 ≤ eps)
    (hloss : loss ≤ 1-gamma) (hbad : (1+eps)*(1-K) < loss) :
    (eps+gamma)/(1+eps) < K := by
  apply (div_lt_iff₀ (by linarith : 0 < 1+eps)).2
  linarith

theorem reference_success_condition {eps gamma kr : ℝ} (heps : 0 ≤ eps) :
    1-gamma ≤ (1+eps)*(1-kr) ↔ kr ≤ (eps+gamma)/(1+eps) := by
  rw [le_div_iff₀ (by linarith : 0 < 1+eps)]
  constructor <;> intro h <;> linarith

/-- Ordered pairs include diagonal entries. A scalar miss means diagonal
or exact zero, irrespective of repeated calls. -/
def activeColumns (A : I → I → ℂ) : Finset I :=
  Finset.univ.filter (fun j => ∃ i, i ≠ j ∧ A i j ≠ 0)

def hitPairs (A : I → I → ℂ) : Finset (I × I) :=
  Finset.univ.filter (fun z => z.1 ≠ z.2 ∧ A z.1 z.2 ≠ 0)

def zeroPairs (A : I → I → ℂ) : Finset (I × I) :=
  Finset.univ \ hitPairs A

theorem matching_iff (A : I → I → ℂ) (k e : ℕ) (a : Tape I e) :
    a ∈ matchingTapes (activeColumns A) (zeroPairs A) k e ↔
      a.1 ∈ columns k ∧
      (∀ j ∈ a.1, ∀ i, i ≠ j → A i j = 0) ∧
      (∀ j, (a.2 j).1 = (a.2 j).2 ∨ A (a.2 j).1 (a.2 j).2 = 0) := by
  change a ∈ (matchedColumns (activeColumns A) k).product
      (matchedPairs (zeroPairs A) e) ↔ _
  constructor
  · intro ha
    have hp : a.1 ∈ matchedColumns (activeColumns A) k ∧
        a.2 ∈ matchedPairs (zeroPairs A) e :=
      Finset.mem_product.mp ha
    have hc : a.1 ∈ columns k ∧ Disjoint a.1 (activeColumns A) :=
      Finset.mem_filter.mp hp.1
    have hpair : ∀ j, a.2 j ∈ zeroPairs A :=
      (Finset.mem_filter.mp hp.2).2
    refine ⟨hc.1,?_,?_⟩
    · intro j hj i hij
      by_contra hn
      have hz : j ∈ activeColumns A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,hij,hn⟩⟩
      exact Finset.disjoint_left.mp hc.2 hj hz
    · intro j
      have hz := (Finset.mem_sdiff.mp (hpair j)).2
      by_cases hij : (a.2 j).1 = (a.2 j).2
      · exact Or.inl hij
      · right
        by_contra hn
        exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,hn⟩)
  · rintro ⟨hC,hcol,hpair⟩
    apply Finset.mem_product.mpr
    constructor
    · change a.1 ∈ (columns k).filter (fun C => Disjoint C (activeColumns A))
      apply Finset.mem_filter.mpr
      refine ⟨hC,Finset.disjoint_left.mpr ?_⟩
      intro j hj ha
      obtain ⟨i,hij,hn⟩ := (Finset.mem_filter.mp ha).2
      exact hn (hcol j hj i hij)
    · change a.2 ∈ Finset.univ.filter (fun f => ∀ j, f j ∈ zeroPairs A)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro j
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro hh
      have hh' := (Finset.mem_filter.mp hh).2
      rcases hpair j with h | h
      · exact hh'.1 h
      · exact hh'.2 h

/-- On actual matched tapes with a loss bound, only a sufficiently large
spectral mass can yield a strictly false issue. No issue on any mismatch.
This composes the rank-capped residual proof with the exact sampling event
without assuming that the miss probability is conditional on badness. -/
theorem risk_threshold_bound (active : Finset I) (Z : Finset (I × I))
    (k e : ℕ) {ρ eps gamma K : ℝ} (hρ : 0 ≤ ρ) (heps : 0 ≤ eps)
    (loss : Tape I e → ℝ)
    (hloss : ∀ a ∈ matchingTapes active Z k e, loss a ≤ 1-gamma) :
    jointRisk k e ρ (fun a => a ∈ matchingTapes active Z k e ∧
      (1+eps)*(1-K) < loss a) ≤
      if (eps+gamma)/(1+eps) < K then ρ*matchProb active Z k e else 0 := by
  by_cases hk : (eps+gamma)/(1+eps) < K
  · rw [ite_eq_left hk]
    exact jointRisk_le_match active Z k e hρ _ fun a _ ha => ha.1
  · rw [ite_eq_right hk]
    unfold jointRisk
    apply div_nonpos_of_nonpos_of_nonneg
    · apply mul_nonpos_of_nonneg_of_nonpos hρ
      apply le_of_eq
      norm_cast
      apply Finset.card_eq_zero.mpr
      ext a
      constructor
      · intro ha
        have hb := (Finset.mem_filter.mp ha).2
        exact (hk (failure_implies_mass heps (hloss a hb.1) hb.2)).elim
      · intro ha
        simp at ha
    · positivity

end UpperSampling
