module

public import RPC.UpperUnreadPolicy
public import RPC.UpperConditionedHits
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

noncomputable section
open Matrix Finset UpperUnreadPolicy UpperUnreadMatrix
open scoped Classical ComplexOrder BigOperators
namespace UpperConditionedFinite

abbrev Row := ℕ × ℕ × ℕ

/-- Enumerate exactly the three finite integer ranges, including the
    dependent edge range H ≤ choose(s,2). -/
def candidateRows (q r : ℕ) : Finset Row :=
  (Finset.range (q+1)).biUnion fun s =>
    (Finset.range (s.choose 2+1)).biUnion fun H =>
      (Finset.range (r+1)).image fun t => (s,H,t)

theorem mem_candidateRows (q r s H t : ℕ) :
    (s,H,t) ∈ candidateRows q r ↔
      s ≤ q ∧ H ≤ s.choose 2 ∧ t ≤ r := by
  constructor
  · intro hm
    unfold candidateRows at hm
    obtain ⟨s',hs',hm⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨H',hH',hm⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨t',ht',he⟩ := Finset.mem_image.mp hm
    have hs : s' = s := congrArg Prod.fst he
    have hH : H' = H := congrArg (fun x : Row => x.2.1) he
    have ht : t' = t := congrArg (fun x : Row => x.2.2) he
    subst s'
    subst H'
    subst t'
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hs'),
      Nat.le_of_lt_succ (Finset.mem_range.mp hH'),
      Nat.le_of_lt_succ (Finset.mem_range.mp ht')⟩
  · rintro ⟨hs,hH,ht⟩
    unfold candidateRows
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_range.mpr (Nat.lt_succ_of_le hs),
      Finset.mem_biUnion.mpr ⟨H,Finset.mem_range.mpr (Nat.lt_succ_of_le hH),
        Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr (Nat.lt_succ_of_le ht),rfl⟩⟩⟩

def spectralGate (n r : ℕ) (x0 : ℝ) (z : Row) : Prop :=
  let s := z.1
  let H := z.2.1
  let t := z.2.2
  s ≤ 2*H ∧ 1 ≤ t ∧ r ≤ t+(n-s) ∧ t < s ∧
    x0 < ((s-t : ℕ) : ℝ) ∧
    (s : ℝ)*x0^2 < ((t : ℝ)*((s-t : ℕ) : ℝ))*(2*(H : ℝ))

def feasibleRows (n k r : ℕ) (x0 : ℝ) : Finset Row :=
  (candidateRows (n-k) r).filter (spectralGate n r x0)

theorem mem_feasibleRows (n k r : ℕ) (x0 : ℝ) (s H t : ℕ) :
    (s,H,t) ∈ feasibleRows n k r x0 ↔
      (s ≤ n-k ∧ H ≤ s.choose 2 ∧ t ≤ r) ∧
        spectralGate n r x0 (s,H,t) := by
  simp only [feasibleRows,Finset.mem_filter,mem_candidateRows]

/-- Probability of matching the diagonal reference tape for given s,H.
    t is a spectral witness; it does not affect the objective. -/
def matchValue (n k e : ℕ) (z : Row) : ℝ :=
  let N := (n-k).choose 2
  let e' := min e N
  ((((n-z.1).choose k : ℕ) : ℝ)/(Nat.choose n k : ℝ)) *
    ((((N-z.2.1).choose e' : ℕ) : ℝ)/(N.choose e' : ℝ))

theorem matchValue_nonneg (n k e : ℕ) (z : Row) :
    0 ≤ matchValue n k e z := by
  unfold matchValue
  positivity

/-- The column budget alone kills the match if s>q. In particular,
    the natural subtraction of N-H in the second factor is harmless. -/
theorem matchValue_eq_zero_of_support (n k e s H t : ℕ)
    (hsn : s ≤ n) (hk : k ≤ n) (hlarge : n-k < s) :
    matchValue n k e (s,H,t) = 0 := by
  have hlt : n-s < k := by omega
  have hz : (n-s).choose k = 0 := Nat.choose_eq_zero_of_lt hlt
  simp [matchValue,hz]

/-- Every candidate has the same denominator, so no real-valued
    max' or rational-comparison API is needed. Maximize the exact natural
    numerator by finite supremum (bottom=0, join=max on ℕ). -/
def matchNumerator (n k e : ℕ) (z : Row) : ℕ :=
  let N := (n-k).choose 2
  let e' := min e N
  (n-z.1).choose k * (N-z.2.1).choose e'

def matchDenominator (n k e : ℕ) : ℕ :=
  let N := (n-k).choose 2
  n.choose k * N.choose (min e N)

theorem matchValue_eq_num_div (n k e : ℕ) (z : Row) :
    matchValue n k e z =
      (matchNumerator n k e z : ℝ)/(matchDenominator n k e : ℝ) := by
  simp only [matchValue,matchNumerator,matchDenominator,Nat.cast_mul]
  rw [div_mul_div_comm]

theorem matchDenominator_pos (n k e : ℕ) (hk : k ≤ n) :
    0 < matchDenominator n k e := by
  exact Nat.mul_pos (Nat.choose_pos hk) (Nat.choose_pos (Nat.min_le_right _ _))

def finiteMaxNumerator (n k e r : ℕ) (x0 : ℝ) : ℕ :=
  (feasibleRows n k r x0).sup (matchNumerator n k e)

def finiteMax (n k e r : ℕ) (x0 : ℝ) : ℝ :=
  (finiteMaxNumerator n k e r x0 : ℝ)/(matchDenominator n k e : ℝ)

theorem zero_le_finiteMax (n k e r : ℕ) (x0 : ℝ) :
    0 ≤ finiteMax n k e r x0 := by
  unfold finiteMax
  positivity

theorem matchValue_le_finiteMax (n k e r : ℕ) (x0 : ℝ) (z : Row)
    (hz : z ∈ feasibleRows n k r x0) :
    matchValue n k e z ≤ finiteMax n k e r x0 := by
  have hnum : matchNumerator n k e z ≤ finiteMaxNumerator n k e r x0 := by
    unfold finiteMaxNumerator
    exact Finset.le_sup hz
  rw [matchValue_eq_num_div,finiteMax]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) (by positivity)

theorem finiteMax_eq_zero_of_empty (n k e r : ℕ) (x0 : ℝ)
    (he : feasibleRows n k r x0 = ∅) : finiteMax n k e r x0 = 0 := by
  simp [finiteMax,finiteMaxNumerator,he]

def betaOf (n ell : ℕ) (eps : ℝ) : ℝ :=
  (eps+(ell : ℝ)/(n : ℝ))/(1+eps)

def excessThreshold (n ell r : ℕ) (eps : ℝ) : ℝ :=
  (n : ℝ)*betaOf n ell eps-(r : ℝ)

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "n" => Fintype.card I

theorem risk_le_of_row_bounds (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (hn : 0 < n) (htr : A.trace.re = 1)
    (hd : ∀ i, A i i = (((n : ℝ)⁻¹ : ℝ) : ℂ))
    (k e ell r : ℕ) (hk : k ≤ n) (hl : ell ≤ k) (hr : r ≤ n)
    {rho eps : ℝ} (hρ : 0 ≤ rho) (heps : 0 ≤ eps)
    (hb : (r : ℝ)/(n : ℝ) ≤ betaOf n ell eps)
    (M : ℝ) (hM : 0 ≤ M)
    (hrows : ∀ z ∈ feasibleRows n k r (excessThreshold n ell r eps),
      matchValue n k e z ≤ M) :
    unreadSortedRisk A k e ell r hl rho eps ≤ rho*M := by
  classical
  let beta := betaOf n ell eps
  let x0 := excessThreshold n ell r eps
  let s := (UpperSampling.activeColumns A).card
  let H := (unorderedHits A).card
  have hbn : (r : ℝ) ≤ (n : ℝ)*beta := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hh := (div_le_iff₀ hn').mp hb
    simpa [beta,mul_comm] using hh
  have hsn : s ≤ n := by
    simpa [s] using Finset.card_le_card
      (Finset.subset_univ (UpperSampling.activeColumns A))
  have hH : H ≤ s.choose 2 :=
    UpperIntegrated.unorderedHits_card_le_active_pairs A hA.isHermitian
  have hmain := unread_sorted_risk_binomial A hA htr hd k e ell r hl hρ heps
  change unreadSortedRisk A k e ell r hl rho eps ≤
    if beta < 1-Capture.SpectralBridge.sortedTail r A then
      rho*(((n-s).choose k : ℝ)/(Nat.choose n k : ℝ))*
        (((((n-k).choose 2-H).choose (scalarBudget I k e)) : ℝ)/
          (((n-k).choose 2).choose (scalarBudget I k e) : ℝ))
    else 0 at hmain
  by_cases hbad : beta < 1-Capture.SpectralBridge.sortedTail r A
  · rw [ite_eq_left hbad] at hmain
    by_cases hs : s ≤ n-k
    · obtain ⟨hcover,t,htpos,htrank,htcomp,hts,hgt,hstrict⟩ :=
        UpperIntegrated.sorted_conditioned_unread_detector A hA hn htr hd r hr
          beta hbn hbad
      have hz : (s,H,t) ∈ feasibleRows n k r x0 := by
        apply (mem_feasibleRows n k r x0 s H t).mpr
        exact ⟨⟨hs,hH,htrank⟩,
          ⟨hcover,htpos,htcomp,hts,hgt,hstrict⟩⟩
      have hm : unreadSortedRisk A k e ell r hl rho eps ≤
          rho*matchValue n k e (s,H,t) := by
        simpa only [matchValue,scalarBudget,mul_assoc] using hmain
      exact hm.trans (mul_le_mul_of_nonneg_left (hrows (s,H,t) hz) hρ)
    · have hz := matchValue_eq_zero_of_support n k e s H 0 hsn hk (lt_of_not_ge hs)
      have hm : unreadSortedRisk A k e ell r hl rho eps ≤
          rho*matchValue n k e (s,H,0) := by
        simpa only [matchValue,scalarBudget,mul_assoc] using hmain
      rw [hz,mul_zero] at hm
      exact hm.trans (mul_nonneg hρ hM)
  · rw [ite_eq_right hbad] at hmain
    exact hmain.trans (mul_nonneg hρ hM)

/-- Exact finite maximum upper over all feasible integer triples.
    No claim every feasible triple is realizable by a PSD matrix. -/
theorem unread_sorted_risk_finiteMax (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (hn : 0 < n) (htr : A.trace.re = 1)
    (hd : ∀ i, A i i = (((n : ℝ)⁻¹ : ℝ) : ℂ))
    (k e ell r : ℕ) (hk : k ≤ n) (hl : ell ≤ k) (hr : r ≤ n)
    {rho eps : ℝ} (hρ : 0 ≤ rho) (heps : 0 ≤ eps)
    (hb : (r : ℝ)/(n : ℝ) ≤ betaOf n ell eps) :
    unreadSortedRisk A k e ell r hl rho eps ≤
      rho*finiteMax n k e r (excessThreshold n ell r eps) :=
  risk_le_of_row_bounds A hA hn htr hd k e ell r hk hl hr hρ heps hb _
    (zero_le_finiteMax _ _ _ _ _) (fun z hz => matchValue_le_finiteMax _ _ _ _ _ z hz)

/-- Explicit zero issue probability, independent of all other parameters. -/
theorem unread_sorted_risk_zero_issue (A : Matrix I I ℂ)
    (k e ell r : ℕ) (hl : ell ≤ k) (eps : ℝ) :
    unreadSortedRisk A k e ell r hl 0 eps = 0 := by
  unfold unreadSortedRisk unreadJointRisk
  simp

/-- Empty feasible domain implies no false issuance. Not merely an upper
    bound on a potentially negative quantity: actual risk is nonnegative. -/
theorem unread_sorted_risk_zero_of_empty (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (hn : 0 < n) (htr : A.trace.re = 1)
    (hd : ∀ i, A i i = (((n : ℝ)⁻¹ : ℝ) : ℂ))
    (k e ell r : ℕ) (hk : k ≤ n) (hl : ell ≤ k) (hr : r ≤ n)
    {rho eps : ℝ} (hρ : 0 ≤ rho) (heps : 0 ≤ eps)
    (hb : (r : ℝ)/(n : ℝ) ≤ betaOf n ell eps)
    (he : feasibleRows n k r (excessThreshold n ell r eps) = ∅) :
    unreadSortedRisk A k e ell r hl rho eps = 0 := by
  have h := risk_le_of_row_bounds A hA hn htr hd k e ell r hk hl hr hρ heps hb
    0 le_rfl (by intro z hz; rw [he] at hz; exact False.elim (Finset.notMem_empty _ hz))
  rw [mul_zero] at h
  apply le_antisymm h
  unfold unreadSortedRisk
  exact unreadJointRisk_nonneg k (scalarBudget I k e) hρ _

/-- All-input upper plus reference issue mass and per-tape reference
    success, in the actual policy model and feasible beta regime.
    This is not an exact minimax theorem or a conventional SVD norm bridge. -/
theorem finiteMax_policy_guarantee (hn : 0 < n)
    (k e ell r : ℕ) (hk : k ≤ n) (hl : ell ≤ k) (hr : r ≤ n)
    {rho eps : ℝ} (hρ : 0 ≤ rho) (heps : 0 ≤ eps)
    (hb : (r : ℝ)/(n : ℝ) ≤ betaOf n ell eps) :
    (∀ (A : Matrix I I ℂ), A.PosSemidef → A.trace.re = 1 →
      (∀ i, A i i = (((n : ℝ)⁻¹ : ℝ) : ℂ)) →
      unreadSortedRisk A k e ell r hl rho eps ≤
        rho*finiteMax n k e r (excessThreshold n ell r eps)) ∧
      unreadIssueMass (reference I) k e rho = rho ∧
      ∀ a ∈ UpperUnreadPairs.allUnreadTapes k (scalarBudget I k e),
        Capture.nuclear (reference I-output k ell hl a) ≤
          (1+eps)*Capture.SpectralBridge.sortedTail r (reference I) := by
  refine ⟨?_,?_⟩
  · intro A hA htr hd
    exact unread_sorted_risk_finiteMax A hA hn htr hd k e ell r hk hl hr hρ heps hb
  · exact reference_success_and_issue hn hr k e ell hk hl hρ heps hb

end UpperConditionedFinite

#print axioms UpperConditionedFinite.risk_le_of_row_bounds
#print axioms UpperConditionedFinite.unread_sorted_risk_finiteMax
#print axioms UpperConditionedFinite.finiteMax_policy_guarantee
