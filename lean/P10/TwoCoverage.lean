module

public import P10.TwoEquity

@[expose] public section

/-! The angular coverage conditions for any optimal compact law.
These are the input to a separate non-atomicity argument. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two
open MeasureTheory UpperUnreadMatrix P10.Global
open scoped ENNReal
set_option maxHeartbeats 550000

variable {I : Type} [Fintype I] [DecidableEq I] {r q : ℕ} {ε : ℝ}
    {correct : Prop}

theorem unrestricted_coverage (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hε : 0 ≤ ε) (hE : ε*q < 1) {μ : Measure (Plays I r ε correct)}
    [IsProbabilityMeasure μ] (hμ : OptimalLaw μ (Arc.portion (ε*q))) (E : Edge I) :
    Coverage μ E (Arc.width (ε*q)) := by
  have h₀ := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) q)
  have ha : Arc.width (ε*q) < Real.pi := by
    unfold Arc.width
    linarith [Real.arcsin_le_pi_div_two (ε*q/2),Real.pi_pos]
  refine optimal_cover (by omega) ha hμ ?_ E
  intro F x _
  refine Arc.cover h₀ hE _ ?_
  intro u hu v hv
  exact diameter (edge_ne F) hr hn hE x.2.property.1.1 (Arc.norm_phase u)
    (Arc.norm_phase v) hu.2 hv.2

theorem clipped_coverage (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hε : 0 ≤ ε) (hE : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hclip : limit (ε*q) ε ≤ Real.sqrt (4-(ε*q)^2))
    {μ : Measure (Plays I r ε True)} [IsProbabilityMeasure μ]
    (hμ : OptimalLaw μ (arcFraction (ε*q) (limit (ε*q) ε))) (E : Edge I) :
    Coverage μ E (Real.arccos (cutoff (ε*q) (limit (ε*q) ε))) := by
  have h₀ := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) q)
  have hs := clipped_size h₀ hE hε hmin hclip
  have hc := cutoff_nonneg h₀ hE (show 0 ≤ limit (ε*q) ε by linarith [hs.lo])
  have hu := cutoff_le hE hs.radius hs.hi
  have ha := (Real.arccos_le_pi_div_two.mpr hc).trans_lt (by linarith [Real.pi_pos] :
    Real.pi/2 < Real.pi)
  refine optimal_cover (by omega) ha hμ ?_ E
  intro F x _
  obtain ⟨z,hz,hh⟩ := phase_cap (edge_ne F) hr hn hε hE hmin hclip
    x.2.property.1.1 (x.2.property.2 trivial)
  obtain ⟨v,rfl⟩ := Arc.phase_onto z hz
  refine ⟨v,?_⟩
  intro u h
  exact (Arc.dot_arccos_iff (by linarith) hu u v).mp (hh _ (Arc.norm_phase u) h.2)

end P10.Two
#print axioms P10.Two.unrestricted_coverage
#print axioms P10.Two.clipped_coverage
