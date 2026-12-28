module

public import RPC.UpperSampling
public import RPC.UpperClean
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section
open Matrix Finset UpperSampling
open scoped ComplexOrder
namespace UpperIntegrated

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Selection depends on the sampled columns only, never the unknown input. -/
def cleanSelector (k ell : ℕ) (hl : ell ≤ k) (C : Finset I) : Finset I :=
  if hC : C ∈ columns k then Classical.choose (enough_selected C hC hl) else ∅

theorem cleanSelector_spec (k ell : ℕ) (hl : ell ≤ k) (C : Finset I)
    (hC : C ∈ columns k) :
    cleanSelector k ell hl C ⊆ C ∧ (cleanSelector k ell hl C).card = ell := by
  simpa only [cleanSelector, dite_eq_left hC] using
    Classical.choose_spec (enough_selected C hC hl)

theorem exists_clean_selector (A : Matrix I I ℂ) (k e ell : ℕ)
    (hl : ell ≤ k) :
    ∃ sel : Tape I e → Finset I,
      ∀ a ∈ matchingTapes (activeColumns A) (zeroPairs A) k e,
        sel a ⊆ a.1 ∧ (sel a).card = ell := by
  refine ⟨fun a => cleanSelector k ell hl a.1, ?_⟩
  intro a ha
  exact cleanSelector_spec k ell hl a.1 ((matching_iff A k e a).mp ha).1

theorem cleanOutput_rank_le (d : I → ℝ) (S : Finset I) :
    (UpperResidual.cleanOutput d S).rank ≤ S.card := by
  classical
  unfold UpperResidual.cleanOutput
  rw [Matrix.rank_diagonal]
  let f : {i : I // ((if i ∈ S then d i else 0 : ℝ) : ℂ) ≠ 0} → ↥S :=
    fun i => ⟨i.1, by
      by_contra hi
      exact i.2 (by simp [hi])⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : ↥S => z.1) h
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem clean_matching_loss (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (htr : A.trace.re = 1)
    (hd : ∀ i, A i i = (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ))
    (k e ell : ℕ) (sel : Tape I e → Finset I)
    (hs : ∀ a ∈ matchingTapes (activeColumns A) (zeroPairs A) k e,
      sel a ⊆ a.1 ∧ (sel a).card = ell)
    (a : Tape I e)
    (ha : a ∈ matchingTapes (activeColumns A) (zeroPairs A) k e) :
    Capture.nuclear
      (A - UpperResidual.cleanOutput (fun _ => (Fintype.card I : ℝ)⁻¹) (sel a)) =
      1 - (ell : ℝ) / Fintype.card I := by
  have hclean : ∀ j ∈ sel a, ∀ i, i ≠ j → A i j = 0 := by
    intro j hj i hij
    exact ((matching_iff A k e a).mp ha).2.1 j ((hs a ha).1 hj) i hij
  rw [UpperResidual.clean_loss_uniform A hA (sel a) htr hd hclean, (hs a ha).2]

theorem actual_clean_risk_bound (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (htr : A.trace.re = 1)
    (hd : ∀ i, A i i = (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ))
    (k e ell : ℕ) (sel : Tape I e → Finset I)
    (hs : ∀ a ∈ matchingTapes (activeColumns A) (zeroPairs A) k e,
      sel a ⊆ a.1 ∧ (sel a).card = ell)
    {ρ eps K : ℝ} (hρ : 0 ≤ ρ) (heps : 0 ≤ eps) :
    jointRisk k e ρ (fun a =>
      a ∈ matchingTapes (activeColumns A) (zeroPairs A) k e ∧
      (1+eps)*(1-K) < Capture.nuclear
        (A - UpperResidual.cleanOutput (fun _ => (Fintype.card I : ℝ)⁻¹) (sel a))) ≤
      if (eps+(ell : ℝ)/Fintype.card I)/(1+eps) < K then
        ρ * matchProb (activeColumns A) (zeroPairs A) k e else 0 := by
  apply risk_threshold_bound (activeColumns A) (zeroPairs A) k e hρ heps
  intro a ha
  exact le_of_eq (clean_matching_loss A hA htr hd k e ell sel hs a ha)

end UpperIntegrated

#print axioms UpperIntegrated.cleanSelector_spec
#print axioms UpperIntegrated.cleanOutput_rank_le
#print axioms UpperIntegrated.exists_clean_selector
#print axioms UpperIntegrated.clean_matching_loss
#print axioms UpperIntegrated.actual_clean_risk_bound
