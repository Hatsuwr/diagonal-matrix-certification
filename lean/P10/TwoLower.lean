module

public import P10.TwoGame
public import P10.ArcAverage

@[expose] public section

/-! Lower bounds for the two-unread game. The sign argument and
Tonelli's theorem apply to the compact action law. The subsequent
controller theorem uses only eventwise measurability of original tapes. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two
open MeasureTheory UpperUnreadMatrix P10.Global
open scoped ENNReal
set_option maxHeartbeats 550000

variable {I : Type} [Fintype I] [DecidableEq I]
    {r q : ℕ} {ε : ℝ} {correct : Prop}

theorem sign_cover (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hE : ε*q < 1)
    (E : Edge I) :
    (missed E : Set (Plays I r ε correct)) ⊆
      Game.bad (pair (left E) (right E) 1) ∪ Game.bad (pair (left E) (right E) (-1)) := by
  intro x hx
  rcases two_signs (edge_ne E) hr hn hE x.2.property.1.1 with h|h
  · exact .inl ⟨miss_hidden hx 1,h⟩
  · exact .inr ⟨miss_hidden hx (-1),h⟩

theorem real_lower (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hE : ε*q < 1)
    (correct : Prop) :
    pairRate I * (2:ℝ≥0∞)⁻¹ ≤ Game.value (game I r ε correct True) := by
  apply le_iInf
  intro μ
  let ν : Measure (Plays I r ε correct) := μ
  let b := ⨆ a, Game.cost (game I r ε correct True) μ a
  have hν : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ : Measure (Plays I r ε correct)))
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

def angular (E : Edge I) : Set (Plays I r ε correct × Arc.Θ) :=
  {x | x.1 ∈ missed E ∧ x.1.2.val ∉ Game.win
    (pair (left E) (right E) (Arc.phase x.2)) r ε}

theorem angular_open (E : Edge I) :
    IsOpen (angular E : Set (Plays I r ε correct × Arc.Θ)) := by
  let A := fun x : Plays I r ε correct × Arc.Θ => pair (left E) (right E) (Arc.phase x.2)
  let B := fun x : Plays I r ε correct × Arc.Θ => x.1.2.val
  have hA : Continuous A := (pair_cont (edge_ne E)).comp (Arc.phase_cont.comp continuous_snd)
  have hB : Continuous B := continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
  have hF := isOpen_lt ((continuous_const (y := (1+ε))).mul ((Game.tail_cont r).comp hA)) (Game.trace_cont.comp (hA.sub hB))
  have hm : IsOpen (missed E : Set (Plays I r ε correct)) := missed_open E
  simpa [angular,Game.win,A,B,Set.inter_def] using (hm.preimage continuous_fst).inter hF

theorem complex_lower (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (h₀ : 0 ≤ ε*q)
    (hE : ε*q < 1) (correct : Prop) :
    pairRate I * (1-Arc.portion (ε*q)) ≤ Game.value (game I r ε correct False) := by
  apply le_iInf
  intro μ
  let ν : Measure (Plays I r ε correct) := μ
  have hν : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (μ : Measure (Plays I r ε correct)))
  refine spread (show 2 ≤ Fintype.card I by omega) ν ?_
  intro E
  have hh (x : Plays I r ε correct) (hx : x ∈ missed E) (u : Arc.Θ)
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

end P10.Two
#print axioms P10.Two.real_lower
#print axioms P10.Two.complex_lower
