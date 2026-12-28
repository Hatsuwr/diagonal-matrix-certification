module

public import P10.TwoSmall
public import P10.TwoClipAngle
public import P10.ArcCap

@[expose] public section

/-! The intermediate complex branch of the correct-reference game.
The orbit is clipped to a smaller amplitude than the orbit optimizing
angular coverage on the outer circle alone. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two
open MeasureTheory UpperUnreadMatrix P10.Global
open scoped ENNReal
set_option maxHeartbeats 550000

def arcFraction (E s : ℝ) := ENNReal.ofReal (Real.arccos (cutoff E s) / Real.pi)

variable {I : Type} [Fintype I] [DecidableEq I] {r q : ℕ} {ε : ℝ} {ρ : ℝ≥0∞}

theorem clipped_lower (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hε : 0 ≤ ε) (hE' : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hclip : limit (ε*q) ε ≤ Real.sqrt (4-(ε*q)^2)) :
    pairRate I * (1-arcFraction (ε*q) (limit (ε*q) ε)) ≤
      Game.value (game I r ε True False) := by
  have hE := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) q)
  have hs := clipped_size hE hE' hε hmin hclip
  have hc := cutoff_nonneg hE hE' (show 0 ≤ limit (ε*q) ε by linarith [hs.lo])
  have hu := cutoff_le hE' hs.radius hs.hi
  apply le_iInf
  intro μ
  let ν : Measure (Plays I r ε True) := μ
  have hν : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (μ : Measure (Plays I r ε True)))
  refine spread (show 2 ≤ Fintype.card I by omega) ν ?_
  intro E
  have hh (x : Plays I r ε True) (hx : x ∈ missed E) :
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

theorem clipped_components (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hε : 0 ≤ ε) (hE' : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hclip : limit (ε*q) ε ≤ Real.sqrt (4-(ε*q)^2))
    (correct : Prop) (E : Edge I) :
    ∃ ν : Measure (Plays I r ε correct),
      Component E False (1-arcFraction (ε*q) (limit (ε*q) ε)) ν := by
  obtain ⟨T,hi,hj,ht⟩ := outside_exists (edge_ne E) hr hn
  have hE := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) q)
  have hs := clipped_size hE hE' hε hmin hclip
  have hc := cutoff_nonneg hE hE' (show 0 ≤ limit (ε*q) ε by linarith [hs.lo])
  have hu := cutoff_le hE' hs.radius hs.hi
  refine phase_component Arc.law E hi hj ht hn hε hs Arc.phase Arc.phase_cont
    Arc.norm_phase ?_ correct
  intro z hz _
  obtain ⟨x,hx,he⟩ := unit_factor z
  let S := {v : Arc.Θ | cutoff (ε*q) (limit (ε*q) ε) ≤ (x * star (Arc.phase v)).re}
  have hm : MeasurableSet S :=
    (isClosed_le continuous_const (Complex.continuous_re.comp
      (continuous_const.mul Arc.phase_cont.star))).measurableSet
  have hl : Arc.law Sᶜ = 1-arcFraction (ε*q) (limit (ε*q) ε) := by
    rw [measure_compl hm (measure_ne_top _ _),measure_univ]
    exact congrArg (fun a : ℝ≥0∞ => 1-a) (Arc.dot_arccos hc hu hx)
  refine le_trans (measure_mono ?_) hl.le
  intro v hbad hgood
  apply hbad
  rw [he]
  exact clipped_success (edge_ne E) hi hj ht hn hε hE' hmin hclip
    (Arc.norm_phase v) hx (norm_nonneg _) hz hgood

theorem clipped_upper (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hε : 0 ≤ ε) (hE' : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hclip : limit (ε*q) ε ≤ Real.sqrt (4-(ε*q)^2)) (correct : Prop) :
    Game.value (game I r ε correct False) ≤
      pairRate I * (1-arcFraction (ε*q) (limit (ε*q) ε)) :=
  mixture_bound (by omega) (clipped_components hr hn hε hE' hmin hclip correct)

theorem clipped_exact (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hε : 0 ≤ ε) (hρ : ρ ≤ 1) (hE' : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hclip : limit (ε*q) ε ≤ Real.sqrt (4-(ε*q)^2)) (total : Prop) :
    IsLeast (bounds I r ε True False total ρ)
      (ρ * pairRate I * (1-arcFraction (ε*q) (limit (ε*q) ε))) := by
  rw [mul_assoc,←le_antisymm (clipped_upper hr hn hε hE' hmin hclip True)
    (clipped_lower hr hn hε hE' hmin hclip)]
  exact least hr hn hε hρ True False total

end P10.Two
#print axioms P10.Two.clipped_lower
#print axioms P10.Two.clipped_upper
#print axioms P10.Two.clipped_exact
