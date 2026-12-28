module

public import P10X.Phase

@[expose] public section

/-!
Apply the irrational phase criterion directly to probability laws that minimize
the worst loss over the full complex input family. The variable q below is
the integer called m in the paper. The Boolean choice of contract is encoded
by the proposition correct, true for (C) and false for (I).
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal

namespace P10.Two
set_option maxHeartbeats 800000

/-- A minimizer of the compact action game, defined without a value formula. -/
def Minimizes {I : Type} [Fintype I] [DecidableEq I] {r : ℕ} {ε : ℝ} {correct : Prop}
    (ν : ProbabilityMeasure (Plays I r ε correct)) : Prop :=
  (⨆ A, Game.cost (game I r ε correct False) ν A) =
    Game.value (game I r ε correct False)

variable {I : Type} [Fintype I] [DecidableEq I] {r q : ℕ} {ε : ℝ}
    {correct : Prop}

theorem minimizer_exists (hr : 1 ≤ r) (hn : Fintype.card I = r+q+1)
    (hε : 0 ≤ ε) (correct : Prop) :
    ∃ ν : ProbabilityMeasure (Plays I r ε correct), Minimizes ν := by
  have : Nonempty (Plays I r ε correct) := play_exists hr hn hε correct
  exact Game.optimal (game I r ε correct False) (fun A => Game.bad_open A.val)

/-- Bridge the existing exact game bounds to the best-weight formula on
the contract range in the phase criterion. -/
theorem phase_value (hr : 1 ≤ r) (hn : Fintype.card I = r+q+1)
    (hε : 0 ≤ ε) (hE : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hcontract : correct ∨ Real.sqrt (4-(ε*q)^2) ≤ limit (ε*q) ε) :
    Game.value (game I r ε correct False) =
      pairRate I * (1 - arcFraction (ε*q) (bestWeight (ε*q) ε)) := by
  unfold bestWeight
  rcases le_or_gt (Real.sqrt (4-(ε*q)^2)) (limit (ε*q) ε) with h|h
  · rw [min_eq_right h,unconstrained_fraction (by positivity) hE]
    exact le_antisymm (complex_upper hr hn hε hE h correct)
      (complex_lower hr hn (by positivity) hE correct)
  · rw [min_eq_left h.le]
    have he : correct = True := eq_true (hcontract.resolve_right h.not_ge)
    subst correct
    exact le_antisymm (clipped_upper hr hn hε hE hmin h.le True)
      (clipped_lower hr hn hε hE hmin h.le)

theorem minimizer_diffuse (hr : 1 ≤ r) (hn : Fintype.card I = r+q+1)
    (hε : 0 ≤ ε) (hE : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hcontract : correct ∨ Real.sqrt (4-(ε*q)^2) ≤ limit (ε*q) ε)
    (hi : Irrational (arccos (cutoff (ε*q) (bestWeight (ε*q) ε)) / π))
    {ν : ProbabilityMeasure (Plays I r ε correct)} (hν : Minimizes ν) :
    Diffuse (ν : Measure (Plays I r ε correct)) := by
  apply irrational_phase hr hn hε hE hmin hcontract _ hi
  intro A hA
  have hb := le_iSup (Game.cost (game I r ε correct False) ν) ⟨A,hA⟩
  exact hb.trans_eq (hν.trans (phase_value hr hn hε hE hmin hcontract))

theorem three_value (hn : Fintype.card I = 3) (correct : Prop) :
    Game.value (game I 1 (1/2) correct False) = pairRate I * (1 - Arc.portion (1/2)) := by
  have he : (1/2:ℝ) * (1:ℕ) < 1 := by norm_num
  have hs : Real.sqrt (4-((1/2:ℝ)*(1:ℕ))^2) ≤ 1+(1/2:ℝ)*(1:ℕ)+(1/2:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num
  simpa using le_antisymm (complex_upper (r:=1) le_rfl hn (by norm_num) he hs correct)
    (complex_lower (r:=1) le_rfl hn (by norm_num) he correct)

/-- Any countable set of plays, in particular a finite candidate support,
has zero mass under a diffuse law. -/
theorem Diffuse.countable_null {X : Type} [MeasurableSpace X] {μ : Measure X}
    (hd : Diffuse μ) {s : Set X} (hs : s.Countable) : μ s = 0 := by
  have : NullSingletonClass μ := ⟨hd.1⟩
  exact hs.measure_zero μ

/-- The example of order three under either contract. -/
theorem three_minimizer_diffuse (hn : Fintype.card I = 3)
    {ν : ProbabilityMeasure (Plays I 1 (1/2) correct)} (hν : Minimizes ν) :
    Diffuse (ν : Measure (Plays I 1 (1/2) correct)) := by
  apply three_diffuse hn
  intro A hA
  have hb := le_iSup (Game.cost (game I 1 (1/2) correct False) ν) ⟨A,hA⟩
  exact hb.trans_eq (hν.trans (three_value hn correct))

end P10.Two

#print axioms P10.Two.minimizer_exists
#print axioms P10.Two.phase_value
#print axioms P10.Two.minimizer_diffuse
#print axioms P10.Two.three_value
#print axioms P10.Two.Diffuse.countable_null
#print axioms P10.Two.three_minimizer_diffuse
