module

public import RPC.TraceNormBridge
public import RPC.SortedTailReverse
public import RPC.AdaptiveFinite
public import RPC.UpperConditionedFinite

@[expose] public section

open Matrix Finset
open UpperUnreadPolicy UpperUnreadPairs UpperUnreadMatrix
open scoped ComplexOrder
noncomputable section
namespace Capture.TraceNormBridge

variable {I : Type} [Fintype I] [DecidableEq I]

def badRelativeTraceNorm (tau : ℕ → Matrix I I ℂ → ℝ) (r : ℕ) (eps : ℝ)
    (A B : Matrix I I ℂ) : Prop :=
  (1+eps)*tau r A < traceNorm (A-B)

/-- This function equality rewrites the actualFailure argument in the
    compiled lower theorem, including arbitrary complex reconstruction. -/
theorem badRelative_eq_traceNorm (tau : ℕ → Matrix I I ℂ → ℝ)
    (r : ℕ) (eps : ℝ) :
    AdaptiveFinite.badRelative tau r eps = badRelativeTraceNorm tau r eps := by
  funext A B
  unfold AdaptiveFinite.badRelative badRelativeTraceNorm
  rw [nuclear_eq_traceNorm]

/-- Variational rank tail with the conventional norm; no change in
    infimum set. Equality with the actual sorted PSD tail follows by the separately
    identified reverse spectral-truncation proof. -/
def conventionalRankTail (k : ℕ) (A : Matrix I I ℂ) : ℝ :=
  sInf {x | ∃ B : Matrix I I ℂ, B.rank ≤ k ∧ x = traceNorm (A-B)}

theorem rankTail_eq_conventional (k : ℕ) (A : Matrix I I ℂ) :
    Capture.MarkedWitness.rankTail k A = conventionalRankTail k A := by
  unfold Capture.MarkedWitness.rankTail conventionalRankTail
  simp_rw [nuclear_eq_traceNorm]

theorem sortedTail_eq_conventionalRankTail (k : ℕ) (A : Matrix I I ℂ)
    (hA : A.PosSemidef) :
    Capture.SpectralBridge.sortedTail k A = conventionalRankTail k A :=
  (sortedTail_eq_rankTail k A hA).trans (rankTail_eq_conventional k A)

def unreadSortedTraceRisk (A : Matrix I I ℂ) (k e ell r : ℕ)
    (hl : ell ≤ k) (rho eps : ℝ) : ℝ :=
  unreadJointRisk k (scalarBudget I k e) rho (fun a =>
    a ∈ matchingUnreadTapes (UpperSampling.activeColumns A)
      (unorderedHits A) k (scalarBudget I k e) ∧
    (1+eps)*Capture.SpectralBridge.sortedTail r A <
      traceNorm (A-output k ell hl a))

theorem unreadSortedRisk_eq_traceRisk (A : Matrix I I ℂ) (k e ell r : ℕ)
    (hl : ell ≤ k) (rho eps : ℝ) :
    unreadSortedRisk A k e ell r hl rho eps =
      unreadSortedTraceRisk A k e ell r hl rho eps := by
  unfold unreadSortedRisk unreadSortedTraceRisk
  simp_rw [nuclear_eq_traceNorm]

/-- Actual finite upper restated with conventional norm loss and reference
    success. Its sorted PSD denominator is the best rank-r conventional
    residual by sortedTail_eq_conventionalRankTail. -/
theorem finiteMax_policy_guarantee_traceNorm
    (hn : 0 < Fintype.card I)
    (k e ell r : ℕ) (hk : k ≤ Fintype.card I)
    (hl : ell ≤ k) (hr : r ≤ Fintype.card I)
    {rho eps : ℝ} (hρ : 0 ≤ rho) (heps : 0 ≤ eps)
    (hb : (r : ℝ)/(Fintype.card I : ℝ) ≤
      UpperConditionedFinite.betaOf (Fintype.card I) ell eps) :
    (∀ (A : Matrix I I ℂ), A.PosSemidef → A.trace.re = 1 →
      (∀ i, A i i = (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ)) →
      unreadSortedTraceRisk A k e ell r hl rho eps ≤
        rho*UpperConditionedFinite.finiteMax (Fintype.card I) k e r
          (UpperConditionedFinite.excessThreshold (Fintype.card I) ell r eps)) ∧
      unreadIssueMass (reference I) k e rho = rho ∧
      ∀ a ∈ UpperUnreadPairs.allUnreadTapes k (scalarBudget I k e),
        traceNorm (reference I-output k ell hl a) ≤
          (1+eps)*Capture.SpectralBridge.sortedTail r (reference I) := by
  obtain ⟨hup,hi,href⟩ := UpperConditionedFinite.finiteMax_policy_guarantee
    (I := I) hn k e ell r hk hl hr hρ heps hb
  refine ⟨?_,hi,?_⟩
  · intro A hA htr hd
    rw [← unreadSortedRisk_eq_traceRisk]
    exact hup A hA htr hd
  · intro a ha
    simpa only [nuclear_eq_traceNorm] using href a ha

end Capture.TraceNormBridge

#print axioms Capture.TraceNormBridge.badRelative_eq_traceNorm
#print axioms Capture.TraceNormBridge.rankTail_eq_conventional
#print axioms Capture.TraceNormBridge.unreadSortedRisk_eq_traceRisk

#print axioms Capture.TraceNormBridge.sortedTail_eq_conventionalRankTail
#print axioms Capture.TraceNormBridge.finiteMax_policy_guarantee_traceNorm
