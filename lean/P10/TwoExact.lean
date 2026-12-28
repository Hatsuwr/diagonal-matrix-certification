module

public import P10.TwoLower
public import P10.TwoUpper
public import P10.GameMinimax

@[expose] public section

/-! Exact hidden-pair minimax for arbitrary eventwise measurable
controllers. The same probabilities hold with either reference contract,
even when termination is required. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two
open MeasureTheory UpperUnreadMatrix P10.Global
open scoped ENNReal
set_option maxHeartbeats 550000

abbrev bounds (I : Type) [Fintype I] [DecidableEq I] (r : ℕ) (ε : ℝ)
    (correct realOnly total : Prop) (ρ : ℝ≥0∞) :=
  Game.bounds (uniform I) (Fintype.card I-2) 0 r r ε correct total (inputs I realOnly) ρ

variable {I : Type} [Fintype I] [DecidableEq I] {r q : ℕ} {ε : ℝ}
    {ρ b : ℝ≥0∞} {correct total : Prop}

omit [DecidableEq I] in
theorem uniform_simplex (hn : 1 ≤ Fintype.card I) : Game.Simplex (uniform I) := by
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast hn
  refine ⟨fun i => inv_nonneg.mpr hp.le,?_⟩
  change (∑ _ : I, level I) = 1
  rw [sum_const,card_univ,nsmul_eq_mul,level,mul_inv_cancel₀ hp.ne']

theorem play_exists (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (correct : Prop) : Nonempty (Plays I r ε correct) := by
  have hd := uniform_simplex (I := I) (by omega)
  have ht : r ≤ (univ : Finset I).card := by rw [card_univ,hn]; omega
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq ht
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  have htop : Top (uniform I) T (level I) :=
    ⟨hd.nn,hd.total,fun _ _ => le_rfl,fun _ _ => le_rfl,i,hi,rfl⟩
  refine Game.available hd hε ⟨keep (uniform I) T,(keep_rank (uniform I) T).trans_eq ht,fun _ => ?_⟩
  have hw := reference_success htop
  rw [ht,Zero.Success] at hw
  exact hw.trans (le_mul_of_one_le_left ((norm_nn _).trans hw) (by linarith))

theorem least (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε) (hρ : ρ ≤ 1)
    (correct realOnly total : Prop) :
    IsLeast (bounds I r ε correct realOnly total ρ)
      (ρ * Game.value (game I r ε correct realOnly)) := by
  have : Nonempty (Plays I r ε correct) := play_exists hr hn hε correct
  exact Game.minimax (uniform_simplex (by omega)) hε hρ (fun _ ha => ha.1)

theorem real_any (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε) (hρ : ρ ≤ 1)
    (hE : ε*q < 1) (hb : b ∈ bounds I r ε correct True total ρ) :
    ρ * pairRate I * (2:ℝ≥0∞)⁻¹ ≤ b := by
  rw [mul_assoc]
  exact (mul_le_mul' le_rfl (real_lower hr hn hE correct)).trans
    ((least hr hn hε hρ correct True total).2 hb)

theorem complex_any (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε) (hρ : ρ ≤ 1)
    (hE : ε*q < 1) (hb : b ∈ bounds I r ε correct False total ρ) :
    ρ * pairRate I * (1-Arc.portion (ε*q)) ≤ b := by
  rw [mul_assoc]
  exact (mul_le_mul' le_rfl (complex_lower hr hn (by positivity) hE correct)).trans
    ((least hr hn hε hρ correct False total).2 hb)

/-- The real branch of the hidden-pair theorem. Outputs may be complex. -/
theorem real_exact (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε) (hρ : ρ ≤ 1)
    (hE : ε*q < 1) (hs : 1 ≤ 2*(ε*q)+ε) (correct total : Prop) :
    IsLeast (bounds I r ε correct True total ρ) (ρ * pairRate I * (2:ℝ≥0∞)⁻¹) := by
  rw [mul_assoc,←le_antisymm (real_upper hr hn hε hE hs correct) (real_lower hr hn hE correct)]
  exact least hr hn hε hρ correct True total

/-- The complex branch of the hidden-pair theorem. No joint
measurability or finiteness of the original tape law is imposed. -/
theorem complex_exact (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε) (hρ : ρ ≤ 1)
    (hE : ε*q < 1) (hs : Real.sqrt (4-(ε*q)^2) ≤ 1+ε*q+ε) (correct total : Prop) :
    IsLeast (bounds I r ε correct False total ρ) (ρ * pairRate I * (1-Arc.portion (ε*q))) := by
  rw [mul_assoc,←le_antisymm (complex_upper hr hn hε hE hs correct)
    (complex_lower hr hn (by positivity) hE correct)]
  exact least hr hn hε hρ correct False total

end P10.Two
#print axioms P10.Two.real_any
#print axioms P10.Two.complex_any
#print axioms P10.Two.real_exact
#print axioms P10.Two.complex_exact
