module

public import P10X.Minimizers
public import P10.GameFinite

@[expose] public section

/-!
No finite restriction attains an irrational game value. Here the test sets
can consist of arbitrary complex inputs, without rationality assumptions.
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal

namespace P10.Two
set_option maxHeartbeats 450000

theorem finite_strict_of_irrational {A X : Type} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] [T2Space X] [CompactSpace X]
    [HasOuterApproxClosed X] [Nonempty X]
    (B : A → Set X) (ho : ∀ a, IsOpen (B a)) (hi : Irrational (Game.value B).toReal)
    (s : Finset A) : Game.value (Game.finiteGame B s) < Game.value B := by
  have hle := le_iSup (fun t => Game.value (Game.finiteGame B t)) s
  refine (hle.trans_eq (Game.finite_value B ho).symm).lt_of_ne ?_
  intro he
  obtain ⟨z,hz⟩ := (Game.rational_law (Game.finiteGame B s) (fun a => ho a.val)).1
  rw [← he,hz,ENNReal.toReal_ofReal'] at hi
  rcases le_total 0 (z : ℝ) with h|h
  · rw [max_eq_left h] at hi
    exact hi.ne_rat z rfl
  · rw [max_eq_right h] at hi
    exact hi.ne_zero rfl

variable {I : Type} [Fintype I] [DecidableEq I] {r q : ℕ} {ε γ : ℝ}
    {correct : Prop}

omit [DecidableEq I] in
theorem normalized_irrational (hn : 2 ≤ Fintype.card I)
    (hlo : 0 ≤ γ) (hhi : γ ≤ 1) (hi : Irrational γ) :
    Irrational (pairRate I * (1 - ENNReal.ofReal γ)).toReal := by
  have hle : ENNReal.ofReal γ ≤ 1 := ENNReal.ofReal_le_one.mpr hhi
  rw [pairRate,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top,ENNReal.toReal_one,
    ENNReal.toReal_ofReal hlo,mul_comm,← div_eq_mul_inv]
  have h := hi.natCast_sub 1
  rw [Nat.cast_one] at h
  exact h.div_natCast (Nat.choose_pos hn).ne'

/-- Every finite restriction has strictly smaller value throughout the irrational branch. -/
theorem finite_tests_strict (hr : 1 ≤ r) (hn : Fintype.card I = r+q+1)
    (hε : 0 ≤ ε) (hE : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hcontract : correct ∨ Real.sqrt (4-(ε*q)^2) ≤ limit (ε*q) ε)
    (hi : Irrational (arccos (cutoff (ε*q) (bestWeight (ε*q) ε)) / π))
    (s : Finset (↥(inputs I False))) :
    Game.value (Game.finiteGame (game I r ε correct False) s) <
      Game.value (game I r ε correct False) := by
  have : Nonempty (Plays I r ε correct) := play_exists hr hn hε correct
  refine finite_strict_of_irrational (game I r ε correct False) (fun a => Game.bad_open a.val) ?_ s
  rw [phase_value hr hn hε hE hmin hcontract]
  exact normalized_irrational (I:=I) (by omega) (div_nonneg (arccos_nonneg _) pi_pos.le)
    ((div_le_one pi_pos).mpr (arccos_le_pi _)) hi

theorem three_irrational (hn : Fintype.card I = 3) (correct : Prop) :
    Irrational (Game.value (game I 1 (1/2) correct False)).toReal := by
  rw [three_value hn correct]
  refine normalized_irrational (I:=I) (γ := Arc.width (1/2) / π) (by omega)
    (div_nonneg (Arc.width_nonneg (by norm_num)) pi_pos.le) ?_ Arc.quarter_irrational
  exact (div_le_one pi_pos).mpr (by
    linarith [Arc.small (E:=1/2) (by norm_num) (by norm_num),pi_pos])

/-- In the example of order three every finite input restriction has
strictly smaller value, for either contract. -/
theorem three_finite_tests_strict (hn : Fintype.card I = 3) (correct : Prop)
    (s : Finset (↥(inputs I False))) :
    Game.value (Game.finiteGame (game I 1 (1/2) correct False) s) <
      Game.value (game I 1 (1/2) correct False) := by
  have : Nonempty (Plays I 1 (1/2) correct) :=
    play_exists (q:=1) le_rfl hn (by norm_num) correct
  exact finite_strict_of_irrational (game I 1 (1/2) correct False) (fun a => Game.bad_open a.val)
    (three_irrational hn correct) s

end P10.Two

#print axioms P10.Two.finite_strict_of_irrational
#print axioms P10.Two.normalized_irrational
#print axioms P10.Two.finite_tests_strict
#print axioms P10.Two.three_irrational
#print axioms P10.Two.three_finite_tests_strict
