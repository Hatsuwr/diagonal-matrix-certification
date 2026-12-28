module

public import P10.TwoMap
public import P10.ArcDiameter

@[expose] public section

/-! Optimal upper laws for real and complex hidden pairs. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two
open MeasureTheory UpperUnreadMatrix P10.Global
open scoped ENNReal
set_option maxHeartbeats 550000

def fair : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance fair_prob : IsProbabilityMeasure fair := by
  constructor
  rw [fair,smul_apply,smul_eq_mul,_root_.add_apply]
  simp only [measure_univ,one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

theorem fair_bound {S : Set Bool} (h : true ∉ S ∨ false ∉ S) : fair S ≤ (2 : ℝ≥0∞)⁻¹ := by
  rw [fair,smul_apply,smul_eq_mul,_root_.add_apply,Measure.dirac_apply,Measure.dirac_apply]
  rcases h with ht|hf
  · by_cases hf : false ∈ S <;> simp [Set.indicator,ht,hf]
  · by_cases ht : true ∈ S <;> simp [Set.indicator,ht,hf]

def sign (b : Bool) : ℂ := if b then 1 else -1

theorem sign_norm (b : Bool) : ‖sign b‖=1 := by cases b <;> simp [sign]

variable {I : Type} [Fintype I] [DecidableEq I] {r q : ℕ} {ε : ℝ}

theorem real_components (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (hE : ε*q < 1) (hs : 1 ≤ 2*(ε*q)+ε) (correct : Prop) (E : Edge I) :
    ∃ ν : Measure (Plays I r ε correct), Component E True (2:ℝ≥0∞)⁻¹ ν := by
  obtain ⟨T,hi,hj,ht⟩ := outside_exists (edge_ne E) hr hn
  have h₀ := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) q)
  refine phase_component fair E hi hj ht hn hε (real_size h₀ hE hs)
    sign (continuous_of_discreteTopology) sign_norm ?_ correct
  intro z hz hR
  apply fair_bound
  rcases real_sign (hR trivial) with he|he
  · left
    intro hf
    apply hf
    rw [he]
    exact real_success (edge_ne E) hi hj ht hn h₀ hE hs (u := 1) norm_one (norm_nonneg z) hz
  · right
    intro hf
    apply hf
    rw [he]
    exact real_success (edge_ne E) hi hj ht hn h₀ hE hs (u := -1) (by simp) (norm_nonneg z) hz

theorem complex_components (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (hE : ε*q < 1) (hs : Real.sqrt (4-(ε*q)^2) ≤ 1+ε*q+ε)
    (correct : Prop) (E : Edge I) :
    ∃ ν : Measure (Plays I r ε correct), Component E False (1-Arc.portion (ε*q)) ν := by
  obtain ⟨T,hi,hj,ht⟩ := outside_exists (edge_ne E) hr hn
  have h₀ := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) q)
  refine phase_component Arc.law E hi hj ht hn hε (complex_size h₀ hE hs)
    Arc.phase Arc.phase_cont Arc.norm_phase ?_ correct
  intro z hz _
  obtain ⟨x,hx,he⟩ := unit_factor z
  let S := {v : Arc.Θ | Real.sqrt (4-(ε*q)^2)/2 ≤ (x * star (Arc.phase v)).re}
  have hm : MeasurableSet S :=
    (isClosed_le continuous_const (Complex.continuous_re.comp
      (continuous_const.mul Arc.phase_cont.star))).measurableSet
  have hl : Arc.law Sᶜ = 1-Arc.portion (ε*q) := by
    rw [measure_compl hm (measure_ne_top _ _),measure_univ]
    exact congrArg (fun a : ℝ≥0∞ => 1-a) (Arc.dot_mass h₀ hx)
  refine le_trans (measure_mono ?_) hl.le
  intro v hbad hgood
  apply hbad
  rw [he]
  exact complex_success (edge_ne E) hi hj ht hn h₀ hE hs (Arc.norm_phase v) hx
    (norm_nonneg _) hz hgood

theorem real_upper (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (hE : ε*q < 1) (hs : 1 ≤ 2*(ε*q)+ε) (correct : Prop) :
    Game.value (game I r ε correct True) ≤ pairRate I * (2:ℝ≥0∞)⁻¹ :=
  mixture_bound (by omega) (real_components hr hn hε hE hs correct)

theorem complex_upper (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (hE : ε*q < 1) (hs : Real.sqrt (4-(ε*q)^2) ≤ 1+ε*q+ε) (correct : Prop) :
    Game.value (game I r ε correct False) ≤ pairRate I * (1-Arc.portion (ε*q)) :=
  mixture_bound (by omega) (complex_components hr hn hε hE hs correct)

end P10.Two
#print axioms P10.Two.real_upper
#print axioms P10.Two.complex_upper
