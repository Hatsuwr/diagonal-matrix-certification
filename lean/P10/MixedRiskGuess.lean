module

public import P10.MixedRiskOne
public import P10.MixedRiskLower
public import P10.TwoWide

@[expose] public section

/-! A law on the output alone, for use with arbitrary mixed plans.
The loss guarantee for the nominated pair is uniform in its amplitude
and phase. It does not rely on the other observations of a plan. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Mixed
open MeasureTheory UpperUnreadMatrix P10.Global P10.Two
open scoped ENNReal
set_option maxHeartbeats 850000

variable {I : Type} [Fintype I] [DecidableEq I] {T : Finset I} {r q : ℕ}
    {ε s : ℝ} {realOnly : Prop} {p : ℝ≥0∞}

abbrev Output (I : Type) [Fintype I] [DecidableEq I] (r : ℕ) (ε : ℝ) :=
  ↥(Game.feasible (diagR (uniform I)) r r ε True)

instance outputMeasurable : MeasurableSpace (Output I r ε) := borel _
instance outputBorel : BorelSpace (Output I r ε) := ⟨rfl⟩

def Guess (E : Edge I) (r : ℕ) (ε : ℝ) (realOnly : Prop) (p : ℝ≥0∞) : Prop :=
  ∃ ν : Measure (Output I r ε), IsProbabilityMeasure ν ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → (realOnly → z.im = 0) →
      ν {b | b.val ∉ Game.win (pair (left E) (right E) z) r ε} ≤ p

theorem phase_guess {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Edge I) (hi : left E ∉ T) (hj : right E ∉ T)
    (hr : T.card+1=r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (hs : Size (ε*q) ε s) (f : Ω → ℂ) (hf : Continuous f) (hu : ∀ ω, ‖f ω‖ = 1)
    (hp : ∀ z : ℂ, ‖z‖ ≤ 1 → (realOnly → z.im = 0) →
      μ {ω | answer (left E) (right E) T s (f ω) ∉ Game.win (pair (left E) (right E) z) r ε} ≤ p) :
    Guess E r ε realOnly p := by
  let g := fun ω => answer (left E) (right E) T s (f ω)
  have hg (ω : Ω) := answer_feasible (edge_ne E) hi hj hr hn hε hs (hu ω) True
  let a : Ω → Output I r ε := fun ω => ⟨g ω,hg ω⟩
  have hc : Continuous a := ((answer_cont _ _ _ _).comp hf).subtype_mk hg
  have hm : IsProbabilityMeasure (μ.map a) := by
    constructor
    rw [Measure.map_apply hc.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]
  refine ⟨μ.map a,hm,?_⟩
  intro z hz hrz
  have hmeas : MeasurableSet {b : Output I r ε |
      b.val ∉ Game.win (pair (left E) (right E) z) r ε} :=
    ((Game.win_closed _ _ _).isOpen_compl.preimage continuous_subtypeVal).measurableSet
  rw [Measure.map_apply hc.measurable hmeas]
  exact hp z hz hrz

theorem wide_guess (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (hE : 1 ≤ ε*q) (E : Edge I) : Guess E r ε realOnly 0 := by
  have hq : q ≠ 0 := by intro h; norm_num [h] at hE
  have hc : r ≤ E.valᶜ.card := by rw [card_compl,edge_size,hn]; omega
  obtain ⟨T,hs,ht⟩ := exists_subset_card_eq hc
  have hi : left E ∉ T := fun h => (mem_compl.mp (hs h)) (by rw [edge_eq]; simp)
  have hj : right E ∉ T := fun h => (mem_compl.mp (hs h)) (by rw [edge_eq]; simp)
  have hw := verified_win (edge_ne E) hi hj ht hr hn hε hE (z := 0) (by simp)
  have hb := Game.win_bounded (pair_norm (edge_ne E) (z := 0) (by simp)).le hε hw
  rw [pair_zero] at hw
  let a : Output I r ε := ⟨level I • axes T,⟨(axes_rank T).trans_eq ht,hb⟩,fun _ => hw⟩
  refine ⟨Measure.dirac a,inferInstance,?_⟩
  intro z hz _
  have hmeas : MeasurableSet {b : Output I r ε |
      b.val ∉ Game.win (pair (left E) (right E) z) r ε} :=
    ((Game.win_closed _ _ _).isOpen_compl.preimage continuous_subtypeVal).measurableSet
  have hgood : a ∉ {b : Output I r ε | b.val ∉ Game.win (pair (left E) (right E) z) r ε} :=
    fun h => h (verified_win (edge_ne E) hi hj ht hr hn hε hE hz)
  rw [Measure.dirac_apply' _ hmeas,Set.indicator_of_notMem hgood]

theorem real_guess (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (hE : ε*q < 1) (hs : 1 ≤ 2*(ε*q)+ε) (E : Edge I) :
    Guess E r ε True (2:ℝ≥0∞)⁻¹ := by
  obtain ⟨T,hi,hj,ht⟩ := outside_exists (edge_ne E) hr hn
  have h₀ := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) q)
  refine phase_guess fair E hi hj ht hn hε (real_size h₀ hE hs)
    sign (continuous_of_discreteTopology) sign_norm ?_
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

theorem complex_guess (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (hE : ε*q < 1) (hs : Real.sqrt (4-(ε*q)^2) ≤ 1+ε*q+ε)
    (E : Edge I) :
    Guess E r ε False (1-Arc.portion (ε*q)) := by
  obtain ⟨T,hi,hj,ht⟩ := outside_exists (edge_ne E) hr hn
  have h₀ := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) q)
  refine phase_guess Arc.law E hi hj ht hn hε (complex_size h₀ hE hs)
    Arc.phase Arc.phase_cont Arc.norm_phase ?_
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

theorem clipped_guess (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hε : 0 ≤ ε) (hE' : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hclip : limit (ε*q) ε ≤ Real.sqrt (4-(ε*q)^2))
    (E : Edge I) :
    Guess E r ε False (1-arcFraction (ε*q) (limit (ε*q) ε)) := by
  obtain ⟨T,hi,hj,ht⟩ := outside_exists (edge_ne E) hr hn
  have hE := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) q)
  have hs := clipped_size hE hE' hε hmin hclip
  have hc := cutoff_nonneg hE hE' (show 0 ≤ limit (ε*q) ε by linarith [hs.lo])
  have hu := cutoff_le hE' hs.radius hs.hi
  refine phase_guess Arc.law E hi hj ht hn hε hs Arc.phase Arc.phase_cont
    Arc.norm_phase ?_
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

/-- Strictly positive success probability, uniform in the nominated pair,
for all tolerances outside the exact equality window. -/
theorem strict_guess (hr : 1 ≤ r) (hn : Fintype.card I = r+q+1) (hε : 0 ≤ ε)
    (hR : realOnly → 1 ≤ 2*(ε*q)+ε)
    (hC : ¬ realOnly → 0 < q ∧ 1 < 2*(ε*q)+ε) :
    ∃ p : ℝ≥0∞, p < 1 ∧ ∀ E : Edge I,
      ∃ ν : Measure (↥(Game.feasible (diagR (uniform I)) r r ε True)),
        IsProbabilityMeasure ν ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → (realOnly → z.im = 0) →
          ν {b | b.val ∉ Game.win (pair (left E) (right E) z) r ε} ≤ p := by
  rcases lt_or_ge (ε*q) 1 with hE | hE
  · by_cases h : realOnly
    · have hs := hR h
      rw [eq_true h]
      exact ⟨_,ENNReal.inv_lt_one.mpr (by norm_num : (1:ℝ≥0∞)<2),
        real_guess hr hn hε hE hs⟩
    obtain ⟨hq,hs⟩ := hC h
    have hp : 0 < ε := by
      by_contra! hneg
      have heq := le_antisymm hneg hε
      norm_num [heq] at hs
    have hpq : 0 < ε*q := mul_pos hp (Nat.cast_pos.mpr hq)
    rw [eq_false h]
    rcases le_total (Real.sqrt (4-(ε*q)^2)) (limit (ε*q) ε) with hwide|hclip
    · have hpos : 0 < Arc.portion (ε*q) := ENNReal.ofReal_pos.mpr
        (div_pos (Real.arcsin_pos.mpr (by positivity)) Real.pi_pos)
      exact ⟨_,ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne',
        complex_guess hr hn hε hE hwide⟩
    have hc := clipped_size hpq.le hE hε hs.le hclip
    have hcut : cutoff (ε*q) (limit (ε*q) ε) < 1 := by
      let s := limit (ε*q) ε
      have h₀ : 0 < s := by unfold s limit; positivity
      have h₁ : 2-ε*q < s := by unfold s limit; linarith
      have h₂ : s < 2+ε*q := by linarith [show s ≤ 2 from hc.hi]
      unfold cutoff
      apply (div_lt_iff₀ (show 0 < 4*s by positivity)).mpr
      nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
    have hpos : 0 < arcFraction (ε*q) (limit (ε*q) ε) :=
      ENNReal.ofReal_pos.mpr (div_pos (Real.arccos_pos.mpr hcut) Real.pi_pos)
    exact ⟨_,ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne',
      clipped_guess hr hn hε hE hs.le hclip⟩
  · exact ⟨0,zero_lt_one,wide_guess hr hn hε hE⟩

end P10.Mixed
