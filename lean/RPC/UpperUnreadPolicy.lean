module

public import RPC.UpperUnreadMatrix
public import RPC.UpperIntegrated
public import RPC.SpectralSorted

@[expose] public section

noncomputable section
open Matrix Finset UpperSampling UpperUnreadPairs UpperUnreadMatrix
open scoped Classical ComplexOrder BigOperators
namespace UpperUnreadPolicy

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "n" => Fintype.card I

/-- Saturate the scalar budget at the number of possible unread edges. -/
def scalarBudget (I : Type) [Fintype I] (k e : ℕ) : ℕ :=
  min e ((Fintype.card I-k).choose 2)

omit [DecidableEq I] in
theorem scalarBudget_le_calls (k e : ℕ) :
    scalarBudget I k e ≤ e := Nat.min_le_left _ _

omit [DecidableEq I] in
theorem scalarBudget_le_pairs (k e : ℕ) :
    scalarBudget I k e ≤ (n-k).choose 2 := Nat.min_le_right _ _

/-- Feasible finite tape law, including N=0 and e'=0.  No n>0 is
    needed for the tape count itself; n>0 is needed for trace-one D. -/
theorem actualTapes_nonempty {k e : ℕ} (hk : k ≤ n) :
    (allUnreadTapes (I := I) k (scalarBudget I k e)).Nonempty := by
  apply Finset.card_pos.mp
  rw [allUnreadTapes_card]
  exact Nat.mul_pos (Nat.choose_pos hk)
    (Nat.choose_pos (scalarBudget_le_pairs (I := I) k e))

theorem actualTapes_card_pos {k e : ℕ} (hk : k ≤ n) :
    0 < ((allUnreadTapes (I := I) k (scalarBudget I k e)).card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr (actualTapes_nonempty (I := I) (e := e) hk)

/-- Exact distinct query counts and unread edge constraint, obtained
    from the actual finite tape membership rather than an abstract budget. -/
theorem actualTape_budget (k e : ℕ) (a : UnreadTape I)
    (ha : a ∈ allUnreadTapes k (scalarBudget I k e)) :
    a.1.card = k ∧ a.2.card = scalarBudget I k e ∧ a.2.card ≤ e := by
  have h : a.1 ∈ columns k ∧
      a.2 ∈ (unreadPairs a.1).powersetCard (scalarBudget I k e) :=
    Finset.mem_sigma.mp ha
  have hc := (Finset.mem_powersetCard.mp h.1).2
  have he := (Finset.mem_powersetCard.mp h.2).2
  refine ⟨hc,he,?_⟩
  rw [he]
  exact scalarBudget_le_calls (I := I) k e

theorem actualTape_unread (k e : ℕ) (a : UnreadTape I)
    (ha : a ∈ allUnreadTapes k (scalarBudget I k e))
    (E : Finset I) (hE : E ∈ a.2) :
    E ⊆ (Finset.univ : Finset I) \ a.1 ∧ E.card = 2 := by
  have h : a.1 ∈ columns k ∧
      a.2 ∈ (unreadPairs a.1).powersetCard (scalarBudget I k e) :=
    Finset.mem_sigma.mp ha
  have he : E ∈ unreadPairs a.1 := (Finset.mem_powersetCard.mp h.2).1 hE
  exact Finset.mem_powersetCard.mp he

/-- Reuse the original selector; neither A nor the selected scalar pairs
    enter this function. The output is computed only for issued matches. -/
def selection (k ell : ℕ) (hl : ell ≤ k) (a : UnreadTape I) : Finset I :=
  UpperIntegrated.cleanSelector k ell hl a.1

theorem selection_spec (k ell e' : ℕ) (hl : ell ≤ k) (a : UnreadTape I)
    (ha : a ∈ allUnreadTapes k e') :
    selection k ell hl a ⊆ a.1 ∧ (selection k ell hl a).card = ell := by
  have h : a.1 ∈ columns k ∧
      a.2 ∈ (unreadPairs a.1).powersetCard e' := Finset.mem_sigma.mp ha
  exact UpperIntegrated.cleanSelector_spec k ell hl a.1 h.1

def output (k ell : ℕ) (hl : ell ≤ k) (a : UnreadTape I) : Matrix I I ℂ :=
  UpperResidual.cleanOutput (fun _ => (n : ℝ)⁻¹) (selection k ell hl a)

theorem output_rank_le (k ell e' : ℕ) (hl : ell ≤ k)
    (a : UnreadTape I) (ha : a ∈ allUnreadTapes k e') :
    (output k ell hl a).rank ≤ ell := by
  have h := UpperIntegrated.cleanOutput_rank_le
    (fun _ : I => (n : ℝ)⁻¹) (selection k ell hl a)
  rw [(selection_spec k ell e' hl a ha).2] at h
  exact h

theorem matched_clean_loss (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (htr : A.trace.re = 1)
    (hd : ∀ i, A i i = (((n : ℝ)⁻¹ : ℝ) : ℂ))
    (k ell e' : ℕ) (hl : ell ≤ k) (a : UnreadTape I)
    (ha : a ∈ matchingUnreadTapes (UpperSampling.activeColumns A)
      (unorderedHits A) k e') :
    Capture.nuclear (A - output k ell hl a) =
      1 - (ell : ℝ)/(n : ℝ) := by
  have hm := (actual_matching_observations_iff A hA.isHermitian k e' a).mp ha
  have hs := selection_spec k ell e' hl a hm.1
  have hclean : ∀ j ∈ selection k ell hl a, ∀ i, i ≠ j → A i j = 0 := by
    intro j hj i hij
    exact hm.2.1 j (hs.1 hj) i hij
  unfold output
  rw [UpperResidual.clean_loss_uniform A hA (selection k ell hl a)
    htr hd hclean, hs.2]

/-- Joint probability of an arbitrary event on the actual valid finite
    tape law, multiplied by independent issue coin ρ.  Conditional on
    the first-stage columns every unordered pair subset is uniform
    because the tagged fibers have equal cardinality. -/
def unreadJointRisk (k e' : ℕ) (ρ : ℝ) (bad : UnreadTape I → Prop) : ℝ :=
  ρ * (((allUnreadTapes (I := I) k e').filter bad).card : ℝ) /
    (allUnreadTapes (I := I) k e').card

theorem unreadJointRisk_nonneg (k e' : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (bad : UnreadTape I → Prop) :
    0 ≤ unreadJointRisk k e' ρ bad := by
  unfold unreadJointRisk
  positivity

theorem unreadJointRisk_le_match (active : Finset I) (H : Finset (Finset I))
    (k e' : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (bad : UnreadTape I → Prop)
    (hbad : ∀ a ∈ allUnreadTapes k e', bad a →
      a ∈ matchingUnreadTapes active H k e') :
    unreadJointRisk k e' ρ bad ≤ ρ * unreadMatchProb active H k e' := by
  have hsub : ((allUnreadTapes (I := I) k e').filter bad) ⊆
      matchingUnreadTapes active H k e' := by
    intro a ha
    exact hbad a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  have hc : (((allUnreadTapes (I := I) k e').filter bad).card : ℝ) ≤
      ((matchingUnreadTapes active H k e').card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  unfold unreadJointRisk unreadMatchProb
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hc (by positivity)) hρ

def unreadSortedRisk (A : Matrix I I ℂ) (k e ell r : ℕ) (hl : ell ≤ k)
    (ρ eps : ℝ) : ℝ :=
  unreadJointRisk k (scalarBudget I k e) ρ (fun a =>
    a ∈ matchingUnreadTapes (UpperSampling.activeColumns A)
      (unorderedHits A) k (scalarBudget I k e) ∧
    (1+eps) * Capture.SpectralBridge.sortedTail r A <
      Capture.nuclear (A-output k ell hl a))

theorem unread_sorted_risk_threshold (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (htr : A.trace.re = 1)
    (hd : ∀ i, A i i = (((n : ℝ)⁻¹ : ℝ) : ℂ))
    (k e ell r : ℕ) (hl : ell ≤ k) {ρ eps : ℝ}
    (hρ : 0 ≤ ρ) (heps : 0 ≤ eps) :
    unreadSortedRisk A k e ell r hl ρ eps ≤
      if (eps+(ell : ℝ)/(n : ℝ))/(1+eps) <
          1-Capture.SpectralBridge.sortedTail r A then
        ρ * unreadMatchProb (UpperSampling.activeColumns A)
          (unorderedHits A) k (scalarBudget I k e)
      else 0 := by
  let b := (eps+(ell : ℝ)/(n : ℝ))/(1+eps)
  let K := 1-Capture.SpectralBridge.sortedTail r A
  by_cases hk : b < K
  · change b < K at hk
    change unreadSortedRisk A k e ell r hl ρ eps ≤
      (if b < K then ρ * unreadMatchProb (UpperSampling.activeColumns A)
        (unorderedHits A) k (scalarBudget I k e) else 0)
    rw [ite_eq_left hk]
    unfold unreadSortedRisk
    exact unreadJointRisk_le_match (UpperSampling.activeColumns A)
      (unorderedHits A) k (scalarBudget I k e) hρ _ (fun a _ ha => ha.1)
  · change unreadSortedRisk A k e ell r hl ρ eps ≤
      (if b < K then ρ * unreadMatchProb (UpperSampling.activeColumns A)
        (unorderedHits A) k (scalarBudget I k e) else 0)
    rw [ite_eq_right hk]
    have hnone : ∀ (bad : UnreadTape I → Prop), (∀ a, ¬ bad a) →
        unreadJointRisk k (scalarBudget I k e) ρ bad ≤ 0 := by
      intro bad h
      have hb : ((allUnreadTapes (I := I) k (scalarBudget I k e)).filter bad) = ∅ := by
        exact Finset.filter_eq_empty_iff.mpr fun a _ => h a
      unfold unreadJointRisk
      rw [hb]
      simp
    unfold unreadSortedRisk
    apply hnone
    intro a ha
    have hK : 1-K = Capture.SpectralBridge.sortedTail r A := by
      unfold K
      ring
    have hbad : (1+eps)*(1-K) <
        Capture.nuclear (A-output k ell hl a) := by
      rw [hK]
      exact ha.2
    have hloss := matched_clean_loss A hA htr hd k ell
      (scalarBudget I k e) hl a ha.1
    exact hk (UpperSampling.failure_implies_mass heps hloss.le hbad)

/-- Explicit exact-match probability substitution; this is a finite
    conditional hypergeometric upper, not the coupled s,t spectral
    lower edge-count sharpening, which remains separate. -/
theorem unread_sorted_risk_binomial (A : Matrix I I ℂ)
    (hA : A.PosSemidef) (htr : A.trace.re = 1)
    (hd : ∀ i, A i i = (((n : ℝ)⁻¹ : ℝ) : ℂ))
    (k e ell r : ℕ) (hl : ell ≤ k) {ρ eps : ℝ}
    (hρ : 0 ≤ ρ) (heps : 0 ≤ eps) :
    unreadSortedRisk A k e ell r hl ρ eps ≤
      if (eps+(ell : ℝ)/(n : ℝ))/(1+eps) <
          1-Capture.SpectralBridge.sortedTail r A then
        ρ * (((n-(UpperSampling.activeColumns A).card).choose k : ℝ) /
          (n : ℕ).choose k) *
          (((((n-k).choose 2)-(unorderedHits A).card).choose (scalarBudget I k e) : ℝ) /
           ((n-k).choose 2).choose (scalarBudget I k e))
      else 0 := by
  have h := unread_sorted_risk_threshold A hA htr hd k e ell r hl hρ heps
  rw [actual_unread_prob_eq A hA.isHermitian k (scalarBudget I k e)] at h
  simpa only [← mul_assoc] using h

/-- Uniform diagonal reference D.  Its actual PSD proof is via the
    already-audited Capture.positive with injective labels, not a
    postulated diagonal positivity lemma. -/
def reference (I : Type) [Fintype I] [DecidableEq I] : Matrix I I ℂ :=
  Matrix.diagonal (fun _ : I => (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ))

theorem reference_diag (i : I) :
    reference I i i = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by
  simp [reference]

theorem reference_offdiag (i j : I) (hij : i ≠ j) :
    reference I i j = 0 := by
  simp [reference, Matrix.diagonal_apply_ne _ hij]

theorem reference_psd : (reference I).PosSemidef := by
  let d : I → ℝ := fun _ => (n : ℝ)⁻¹
  let s : I → Bool := fun _ => false
  have hd (i : I) : 0 ≤ d i := by unfold d; positivity
  have he : Capture.gram d (id : I → I) s = reference I := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [reference_diag]
      exact Capture.fixed_diag d hd (id : I → I) s i
    · rw [reference_offdiag i j hij]
      simp [Capture.gram, hij]
  rw [← he]
  exact Capture.positive d (id : I → I) s

theorem reference_trace (hn : 0 < n) : (reference I).trace.re = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [reference, Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.ofReal_re,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Every valid tape produces zero observations on D, including the
    scalarObservation actual one-orientation function. -/
theorem reference_matching_all (k e' : ℕ) :
    matchingUnreadTapes (UpperSampling.activeColumns (reference I))
      (unorderedHits (reference I)) k e' =
        allUnreadTapes (I := I) k e' := by
  ext a
  rw [actual_matching_iff (reference I) reference_psd.isHermitian k e' a]
  constructor
  · exact fun h => h.1
  · intro ha
    refine ⟨ha, ?_, ?_⟩
    · intro j _ i hij
      exact reference_offdiag i j hij
    · intro E _ i _ j _ hij
      exact reference_offdiag i j hij

/-- Issuance probability on D equals ρ, without conditioning on a
    successful subset or assuming with-replacement scalar samples. -/
def unreadIssueMass (A : Matrix I I ℂ) (k e : ℕ) (ρ : ℝ) : ℝ :=
  ρ * unreadMatchProb (UpperSampling.activeColumns A)
    (unorderedHits A) k (scalarBudget I k e)

theorem issue_on_reference {k e : ℕ} (hk : k ≤ n) (ρ : ℝ) :
    unreadIssueMass (reference I) k e ρ = ρ := by
  unfold unreadIssueMass unreadMatchProb
  rw [reference_matching_all]
  rw [div_self (ne_of_gt (actualTapes_card_pos (I := I) (e := e) hk)), mul_one]

/-- The actual sorted spectral tail of D.  Reuse the same eigenuinitary
    and reindex convention as checked SpectralSorted.  Matrix D is a
    scalar diagonal, commutes with U, so Uᴴ D U=D forces every actual
    eigenvalue equal to 1/n.  No supplied eigenvalue hypothesis. -/
theorem reference_sortedTail (hn : 0 < n) {r : ℕ} (hr : r ≤ n) :
    Capture.SpectralBridge.sortedTail r (reference I) =
      1 - (r : ℝ)/(n : ℝ) := by
  classical
  let D := reference I
  let h := (reference_psd (I := I)).isHermitian
  let U : Matrix I I ℂ := h.eigenvectorUnitary
  let e : I → ℝ := h.eigenvalues
  let E : Fin n ≃ I := Fintype.equivOfCardEq (Fintype.card_fin n)
  have huL : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have heig : D = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ := by
    simpa [D,U,e,Unitary.conjStarAlgAut_apply,Function.comp_def,
      Matrix.star_eq_conjTranspose] using h.spectral_theorem
  have hcomm : D * U = U * D := by
    unfold D reference
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hback : Matrix.diagonal (fun i => (e i : ℂ)) = Uᴴ * D * U := by
    symm
    rw [heig]
    calc
      _ = (Uᴴ*U) * Matrix.diagonal (fun i => (e i : ℂ)) * (Uᴴ*U) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [huL,one_mul,mul_one]
  have hUD : Uᴴ * D * U = D := by
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, huL, one_mul]
  have he (i : I) : e i = (n : ℝ)⁻¹ := by
    have hi := congrArg (fun X : Matrix I I ℂ => (X i i).re) (hback.trans hUD)
    simpa [D, Matrix.diagonal_apply_eq, reference_diag] using hi
  have he_apply (i : I) : e i = h.eigenvalues₀ (E.symm i) := by rfl
  have he0 (i : Fin n) : h.eigenvalues₀ i = (n : ℝ)⁻¹ := by
    simpa only [he_apply, Equiv.symm_apply_apply] using he (E i)
  change Capture.SpectralBridge.sortedTail r D = _
  rw [Capture.SpectralBridge.sortedTail, dite_eq_left h,
    Capture.SpectralBridge.sortedTailOf]
  have htr : D.trace.re = 1 := reference_trace hn
  rw [htr]
  simp only [he0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    min_eq_left hr, nsmul_eq_mul, div_eq_mul_inv]

/-- Actual clean output succeeds on D exactly at the reference threshold;
    ties count as success.  This explicitly isolates the supplied-rank
    case r≤n and uses the existing factor-energy residual, not a named
    conventional norm claim. -/
theorem reference_success_iff (hn : 0 < n) {r : ℕ} (hr : r ≤ n)
    (k e ell : ℕ) (hl : ell ≤ k) {eps : ℝ} (heps : 0 ≤ eps)
    (a : UnreadTape I) (ha : a ∈ allUnreadTapes k (scalarBudget I k e)) :
    Capture.nuclear (reference I-output k ell hl a) ≤
      (1+eps)*Capture.SpectralBridge.sortedTail r (reference I) ↔
      (r : ℝ)/(n : ℝ) ≤ (eps+(ell : ℝ)/(n : ℝ))/(1+eps) := by
  have hm : a ∈ matchingUnreadTapes
      (UpperSampling.activeColumns (reference I)) (unorderedHits (reference I))
      k (scalarBudget I k e) := by
    rwa [reference_matching_all]
  rw [matched_clean_loss (reference I) reference_psd (reference_trace hn)
    reference_diag k ell (scalarBudget I k e) hl a hm,
    reference_sortedTail hn hr]
  exact UpperSampling.reference_success_condition heps

/-- In the feasible-reference-success regime, D has no joint false issues
    and issues with exactly ρ. A genuine probability coin additionally
    uses ρ≤1. -/
theorem reference_success_and_issue (hn : 0 < n) {r : ℕ} (hr : r ≤ n)
    (k e ell : ℕ) (hk : k ≤ n) (hl : ell ≤ k)
    {ρ eps : ℝ} (_hρ : 0 ≤ ρ) (heps : 0 ≤ eps)
    (hβ : (r : ℝ)/(n : ℝ) ≤ (eps+(ell : ℝ)/(n : ℝ))/(1+eps)) :
    unreadIssueMass (reference I) k e ρ = ρ ∧
      ∀ a ∈ allUnreadTapes k (scalarBudget I k e),
        Capture.nuclear (reference I-output k ell hl a) ≤
          (1+eps)*Capture.SpectralBridge.sortedTail r (reference I) := by
  refine ⟨issue_on_reference (e := e) hk ρ, ?_⟩
  intro a ha
  exact (reference_success_iff hn hr k e ell hl heps a ha).mpr hβ

/-- Explicit no-false-issue conclusion on D in the claimed feasible
    reference regime.  The preceding theorem also supplies per-tape success. -/
theorem reference_falseRisk_zero (hn : 0 < n) {r : ℕ} (hr : r ≤ n)
    (k e ell : ℕ) (hl : ell ≤ k) {ρ eps : ℝ}
    (hρ : 0 ≤ ρ) (heps : 0 ≤ eps)
    (hβ : (r : ℝ)/(n : ℝ) ≤ (eps+(ell : ℝ)/(n : ℝ))/(1+eps)) :
    unreadSortedRisk (reference I) k e ell r hl ρ eps = 0 := by
  have hup := unread_sorted_risk_threshold (reference I) reference_psd
    (reference_trace hn) reference_diag k e ell r hl hρ heps
  rw [reference_sortedTail hn hr] at hup
  have hnot : ¬ (eps+(ell : ℝ)/(n : ℝ))/(1+eps) <
      1-(1-(r : ℝ)/(n : ℝ)) := by linarith
  rw [ite_eq_right hnot] at hup
  apply le_antisymm hup
  unfold unreadSortedRisk
  exact unreadJointRisk_nonneg k (scalarBudget I k e) hρ _

end UpperUnreadPolicy
