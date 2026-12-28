module

public import P10X.Tests
public import P10X.Roots
public import P10X.Support

@[expose] public section

/-! Existence of a finitely supported optimal law exactly for rational
phase fractions, with the contract hypotheses of the phase criterion. -/

noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal

namespace P10.Two
set_option maxHeartbeats 500000

variable {I : Type} [Fintype I] [DecidableEq I] {r q : ℕ} {ε s : ℝ}
    {correct : Prop}

theorem best_size {E : ℝ} (h₀ : 0 ≤ E) (hE : E < 1) (hε : 0 ≤ ε)
    (hmin : 1 ≤ 2*E+ε) : Size E ε (bestWeight E ε) := by
  unfold bestWeight
  rcases le_total (limit E ε) (Real.sqrt (4-E^2)) with h|h
  · rw [min_eq_left h]
    exact clipped_size h₀ hE hε hmin h
  · rw [min_eq_right h]
    exact complex_size h₀ hE h

/-- A finite grid of phases works for all inputs, including every amplitude. -/
theorem grid_component (hr : 1 ≤ r) (hn : Fintype.card I = r+q+1)
    (hε : 0 ≤ ε) (hE : ε*q < 1) (hs : Size (ε*q) ε s)
    (hγ : ∃ z : ℚ, (z:ℝ) = arccos (cutoff (ε*q) s) / π)
    (correct : Prop) (E : Edge I) :
    ∃ ν : Measure (Plays I r ε correct),
      Component E False (1-arcFraction (ε*q) s) ν ∧ FiniteLaw ν := by
  have h₀ : 0 ≤ ε*q := by positivity
  have hp : 0 < s := by linarith [hs.lo]
  have hc := cutoff_nonneg h₀ hE hp.le
  have hu := cutoff_le hE hs.radius hs.hi
  obtain ⟨n,m,hpos,hm⟩ := Arc.rational_period ((div_le_one pi_pos).mpr (arccos_le_pi _)) hγ
  have : NeZero n := ⟨hpos.ne'⟩
  obtain ⟨T,hi,hj,ht⟩ := outside_exists (edge_ne E) hr hn
  refine finite_component (Arc.equalLaw n) E hi hj ht hn hε hs
    (fun j => Arc.phase (Arc.grid n 0 j)) continuous_of_discreteTopology
    (fun j => Arc.norm_phase _) ?_ correct
  intro z hz _
  obtain ⟨x,hx,he⟩ := unit_factor z
  refine le_trans (measure_mono ?_) (Arc.grid_cost hpos hc hu hx hm)
  intro j hbad hgood
  apply hbad
  rw [he]
  have hd := mul_le_mul_of_nonneg_left hgood (show 0 ≤ 4*s by positivity)
  rw [cutoff_eq hp] at hd
  exact orbit_success (edge_ne E) hi hj ht hn hs (Arc.norm_phase _) hx
    (norm_nonneg z) hz (chord_le hx (Arc.norm_phase _) h₀ (by linarith only [hd]))

theorem rational_minimizer (hr : 1 ≤ r) (hn : Fintype.card I = r+q+1)
    (hε : 0 ≤ ε) (hE : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hcontract : correct ∨ Real.sqrt (4-(ε*q)^2) ≤ limit (ε*q) ε)
    (hγ : ∃ z : ℚ, (z:ℝ) = arccos (cutoff (ε*q) (bestWeight (ε*q) ε)) / π) :
    ∃ ν : ProbabilityMeasure (Plays I r ε correct),
      Minimizes ν ∧ FiniteLaw (ν : Measure (Plays I r ε correct)) := by
  have hs := best_size (by positivity) hE hε hmin
  obtain ⟨ν,hfin,hbound⟩ := finite_mixture (by omega)
    (grid_component hr hn hε hE hs hγ correct)
  refine ⟨ν,le_antisymm ?_ (Game.value_le (game I r ε correct False) ν),hfin⟩
  rw [phase_value hr hn hε hE hmin hcontract]
  exact iSup_le fun A => hbound A.val A.property

theorem finite_law_iff_rational (hr : 1 ≤ r) (hn : Fintype.card I = r+q+1)
    (hε : 0 ≤ ε) (hE : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hcontract : correct ∨ Real.sqrt (4-(ε*q)^2) ≤ limit (ε*q) ε) :
    (∃ ν : ProbabilityMeasure (Plays I r ε correct),
      Minimizes ν ∧ FiniteLaw (ν : Measure (Plays I r ε correct))) ↔
      ∃ z : ℚ, (z:ℝ) = arccos (cutoff (ε*q) (bestWeight (ε*q) ε)) / π := by
  refine ⟨?_,rational_minimizer hr hn hε hE hmin hcontract⟩
  rintro ⟨ν,hopt,S,hS,hzero⟩
  by_contra hi
  have hd := minimizer_diffuse hr hn hε hE hmin hcontract hi hopt
  have hnull := hd.countable_null hS.countable
  rw [measure_compl hS.measurableSet (measure_ne_top _ _),measure_univ,hnull,
    tsub_zero] at hzero
  exact one_ne_zero hzero

end P10.Two

#print axioms P10.Two.best_size
#print axioms P10.Two.grid_component
#print axioms P10.Two.rational_minimizer
#print axioms P10.Two.finite_law_iff_rational
