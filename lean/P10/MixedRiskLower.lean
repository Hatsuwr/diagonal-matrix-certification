module

public import P10.MixedRisk
public import P10.TwoClipGame

@[expose] public section

/-! Lower bounds beyond the equality window for all mixed budgets.
The sign and Haar alternatives are tested at each missed edge separately.
The compact minimax theorem then covers arbitrary adaptive controllers. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Mixed
open MeasureTheory UpperUnreadMatrix P10.Global P10.Two
open scoped ENNReal
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {k e r q : ℕ} {ε : ℝ}
    {correct realOnly total : Prop} {b ρ : ℝ≥0∞}

theorem sign_cover (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hE : ε*q < 1)
    (E : Edge I) :
    (missed E : Set (Plays I k e r ε correct)) ⊆
      Game.bad (pair (left E) (right E) 1) ∪ Game.bad (pair (left E) (right E) (-1)) := by
  intro x hx
  rcases two_signs (edge_ne E) hr hn hE x.2.property.1.1 with h|h
  · exact .inl ⟨miss_hidden hx 1,h⟩
  · exact .inr ⟨miss_hidden hx (-1),h⟩

theorem real_lower (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hE : ε*q < 1)
    (correct : Prop) :
    pairRate I * ((missCount I k e : ℝ≥0∞) * (2:ℝ≥0∞)⁻¹) ≤ Game.value (game I k e r ε correct True) := by
  apply le_iInf
  intro μ
  let ν : Measure (Plays I k e r ε correct) := μ
  let b := ⨆ a, Game.cost (game I k e r ε correct True) μ a
  have hν : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ : Measure (Plays I k e r ε correct)))
  refine spread (show 2 ≤ Fintype.card I by omega) ν ?_
  intro E
  have h₁ := pair_cost_le (realOnly := True) μ E (z:=1) (by simp) (by simp)
  have h₂ := pair_cost_le (realOnly := True) μ E (z:=(-1)) (by simp) (by simp)
  have hh : ν (missed E) ≤ b+b :=
    (measure_mono (μ:=ν) (sign_cover hr hn hE E)).trans
      ((measure_union_le _ _).trans (add_le_add h₁ h₂))
  calc
    _ ≤ (b+b)*(2:ℝ≥0∞)⁻¹ := mul_le_mul' hh le_rfl
    _ = b := by rw [←mul_two,mul_assoc,ENNReal.mul_inv_cancel (by norm_num)
      (by finiteness),mul_one]

theorem complex_lower (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (h₀ : 0 ≤ ε*q)
    (hE : ε*q < 1) (correct : Prop) :
    pairRate I * ((missCount I k e : ℝ≥0∞) * (1-Arc.portion (ε*q))) ≤ Game.value (game I k e r ε correct False) := by
  apply le_iInf
  intro μ
  let ν : Measure (Plays I k e r ε correct) := μ
  have hν : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (μ : Measure (Plays I k e r ε correct)))
  refine spread (show 2 ≤ Fintype.card I by omega) ν ?_
  intro E
  have hh (x : Plays I k e r ε correct) (hx : x ∈ missed E) (u : Arc.Θ)
      (hu : (x,u) ∉ angular E) :
      x.2.val ∈ Game.win (pair (left E) (right E) (Arc.phase u)) r ε :=
    Classical.byContradiction fun h => hu ⟨hx,h⟩
  have havg := Arc.average ν (missed E) (missed_open E).measurableSet (angular E)
    (angular_open E).measurableSet h₀ hE (fun x hx u hu v hv =>
      diameter (edge_ne E) hr hn hE x.2.property.1.1 (Arc.norm_phase u)
        (Arc.norm_phase v) (hh x hx u hu) (hh x hx v hv))
  refine havg.trans (iSup_le fun u => ?_)
  refine le_trans ?_ (pair_cost_le (realOnly := False) μ E (Arc.norm_phase u).le (by simp))
  apply measure_mono
  intro x hx
  exact ⟨miss_hidden hx.1 _,hx.2⟩

theorem clipped_lower (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hε : 0 ≤ ε) (hE' : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hclip : limit (ε*q) ε ≤ Real.sqrt (4-(ε*q)^2)) :
    pairRate I * ((missCount I k e : ℝ≥0∞) * (1-arcFraction (ε*q) (limit (ε*q) ε))) ≤
      Game.value (game I k e r ε True False) := by
  have hE := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) q)
  have hs := clipped_size hE hE' hε hmin hclip
  have hc := cutoff_nonneg hE hE' (show 0 ≤ limit (ε*q) ε by linarith [hs.lo])
  have hu := cutoff_le hE' hs.radius hs.hi
  apply le_iInf
  intro μ
  let ν : Measure (Plays I k e r ε True) := μ
  have hν : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (μ : Measure (Plays I k e r ε True)))
  refine spread (show 2 ≤ Fintype.card I by omega) ν ?_
  intro E
  have hh (x : Plays I k e r ε True) (hx : x ∈ missed E) :
      ∃ z : ℂ, ‖z‖=1 ∧ ∀ v : Arc.Θ, (x,v) ∉ angular E →
        cutoff (ε*q) (limit (ε*q) ε) ≤ (Arc.phase v * star z).re := by
    obtain ⟨u,hunit,hcap⟩ := phase_cap (edge_ne E) hr hn hε hE' hmin hclip
      x.2.property.1.1 (x.2.property.2 trivial)
    exact ⟨u,hunit,fun v hv => hcap _ (Arc.norm_phase v)
      (Classical.byContradiction fun h => hv ⟨hx,h⟩)⟩
  have havg := Arc.average_cap ν (missed E) (missed_open E).measurableSet (angular E)
    (angular_open E).measurableSet hc hu hh
  refine havg.trans (iSup_le fun u => ?_)
  refine le_trans ?_ (pair_cost_le (realOnly := False) μ E (Arc.norm_phase u).le (by simp))
  apply measure_mono
  intro x hx
  exact ⟨miss_hidden hx.1 _,hx.2⟩


/-- Real sign tests. The reference contract may require only issuance. -/
theorem real_any (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε) (hρ : ρ ≤ 1)
    (hE : ε*q < 1) (hb : b ∈ bounds I k e r ε correct True total ρ) :
    ρ * (pairRate I * ((missCount I k e : ℝ≥0∞) * (2:ℝ≥0∞)⁻¹)) ≤ b :=
  (mul_le_mul' le_rfl (real_lower hr hn hE correct)).trans
    ((least k e hr hn hε hρ correct True total).2 hb)

/-- The unrestricted angular width gives the sharp one-miss coefficient
whenever the optimal orbit fits the reference error budget. -/
theorem complex_any (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε) (hρ : ρ ≤ 1)
    (hE : ε*q < 1) (hb : b ∈ bounds I k e r ε correct False total ρ) :
    ρ * (pairRate I * ((missCount I k e : ℝ≥0∞) * (1-Arc.portion (ε*q)))) ≤ b :=
  (mul_le_mul' le_rfl (complex_lower hr hn (by positivity) hE correct)).trans
    ((least k e hr hn hε hρ correct False total).2 hb)

/-- Correctness on the reference imposes a narrower cap in the clipped regime. -/
theorem clipped_any (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hε : 0 ≤ ε) (hρ : ρ ≤ 1) (hE : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hclip : limit (ε*q) ε ≤ Real.sqrt (4-(ε*q)^2))
    (hb : b ∈ bounds I k e r ε True False total ρ) :
    ρ * (pairRate I * ((missCount I k e : ℝ≥0∞) *
      (1-arcFraction (ε*q) (limit (ε*q) ε)))) ≤ b :=
  (mul_le_mul' le_rfl (clipped_lower hr hn hε hE hmin hclip)).trans
    ((least k e hr hn hε hρ True False total).2 hb)

end P10.Mixed
