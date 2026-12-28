module

public import P10.TwoCompletion
public import P10.GameMatrix

@[expose] public section

/-! Compact arbitrary-output game with two unread coordinates.
Every deterministic plan leaves at least one pair available. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two
open MeasureTheory UpperUnreadMatrix P10.Global
open scoped ENNReal
set_option maxHeartbeats 550000

abbrev Plays (I : Type) [Fintype I] [DecidableEq I] (r : ℕ) (ε : ℝ) (correct : Prop) :=
  Game.Play (uniform I) (Fintype.card I - 2) 0 r r ε correct

def inputs (I : Type) [Fintype I] (realOnly : Prop) : Set (Matrix I I ℂ) :=
  {A | Input (uniform I) A ∧ (realOnly → IsReal A)}

abbrev game (I : Type) [Fintype I] [DecidableEq I] (r : ℕ) (ε : ℝ) (correct realOnly : Prop) :=
  Game.scenarios (uniform I) (Fintype.card I-2) 0 r r ε correct (inputs I realOnly)

def pairRate (I : Type) [Fintype I] : ℝ≥0∞ := ((Fintype.card I).choose 2 : ℝ≥0∞)⁻¹

variable {I : Type} [Fintype I] [DecidableEq I] {r q : ℕ} {ε : ℝ}
    {correct realOnly : Prop} {i j : I} {p b : ℝ≥0∞}

def missed (E : Edge I) : Set (Plays I r ε correct) :=
  {x | omitted x.1.plan E}

theorem missed_open (E : Edge I) : IsOpen (missed E : Set (Plays I r ε correct)) := by
  have h : IsOpen {t : Game.Pattern I (Fintype.card I-2) 0 | omitted t.plan E} :=
    isOpen_discrete _
  exact h.preimage continuous_fst

omit [DecidableEq I] in
theorem pairRate_cancel (hn : 2 ≤ Fintype.card I) :
    pairRate I * Fintype.card (Edge I) = 1 := by
  rw [edge_count,pairRate]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.choose_pos hn).ne') (by finiteness)

theorem covering (hn : 2 ≤ Fintype.card I) :
    (⋃ E : Edge I, missed E : Set (Plays I r ε correct)) = Set.univ := by
  ext x
  have hm := some_omitted hn x.1.plan
  exact iff_of_true (Set.mem_iUnion.mpr hm) (Set.mem_univ _)

theorem spread (hn : 2 ≤ Fintype.card I) (μ : Measure (Plays I r ε correct))
    [IsProbabilityMeasure μ] (h : ∀ E : Edge I, μ (missed E) * p ≤ b) :
    pairRate I * p ≤ b := by
  have ht := measure_iUnion_fintype_le μ (fun E : Edge I => missed E)
  rw [covering hn,measure_univ] at ht
  calc
    _ = pairRate I * (1*p) := by rw [one_mul]
    _ ≤ pairRate I * ((∑ E : Edge I, μ (missed E))*p) :=
      mul_le_mul' le_rfl (mul_le_mul' ht le_rfl)
    _ ≤ pairRate I * ∑ _ : Edge I, b := by
      rw [sum_mul]
      exact mul_le_mul' le_rfl (sum_le_sum fun E _ => h E)
    _ = b := by rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,pairRate_cancel hn,one_mul]

theorem pair_cost_le (μ : ProbabilityMeasure (Plays I r ε correct))
    (E : Edge I) {z : ℂ} (hz : ‖z‖≤1) (hreal : realOnly → z.im = 0) :
    (μ : Measure (Plays I r ε correct)) (Game.bad (pair (left E) (right E) z)) ≤
      ⨆ a, Game.cost (game I r ε correct realOnly) μ a :=
  le_iSup (Game.cost (game I r ε correct realOnly) μ)
    ⟨_,pair_input (edge_ne E) hz,fun h => pair_real (edge_ne E) (hreal h)⟩

theorem pair_cont (hij : i ≠ j) : Continuous (fun z : ℂ => pair i j z) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  simp only [pair,Matrix.smul_apply,plane_raw hij]
  split_ifs <;> fun_prop

end P10.Two
#print axioms P10.Two.spread
#print axioms P10.Two.pair_cont
