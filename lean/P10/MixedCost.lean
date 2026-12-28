module

public import P10.MixedRiskOne
public import P10.ToleranceGame

@[expose] public section

/-! Distinct-pair cost on actual adaptive traces. A column charges every
off-diagonal pair newly revealed, even if the controller does not use
the value. Reversed reads and repetitions incur no further cost. The
simulating action concerns the reference transcript alone. -/
noncomputable section
open Matrix Finset MeasureTheory
open Capture Capture.TraceNormBridge UpperUnreadMatrix P10.Zero P10.Global
open AdaptiveTranscript AdaptiveCapture AdaptiveBudget AdaptiveController
open P10.Two
open scoped ENNReal ComplexOrder Classical
namespace P10.PairCost
set_option maxHeartbeats 800000

variable {I Ω : Type} [Fintype I] [DecidableEq I] {b r m : ℕ} {ε : ℝ}
    {realOnly : Prop} {ρ v : ℝ≥0∞}

def recorded (ts : Trace I) : Plan I (columnCalls ts) (entryCalls ts) :=
  ofTrace ts (columnCalls ts) (entryCalls ts)

def revealed (ts : Trace I) : Finset (Finset I) :=
  (univ : Finset I).powersetCard 2 \ Mixed.unread (recorded ts)

theorem revealed_le (ts : Trace I) (hc : columnCalls ts ≤ 0) (he : entryCalls ts ≤ b) :
    (revealed ts).card ≤ b := by
  have hs : Mixed.unread (recorded ts) ⊆ (univ : Finset I).powersetCard 2 := by
    intro F hF
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp (mem_sdiff.mp hF).1).2⟩
  have hm := Mixed.count_unread (recorded ts)
  simp only [Mixed.missCount,Nat.eq_zero_of_le_zero hc,zero_min,Nat.sub_zero] at hm
  rw [revealed,card_sdiff_of_subset hs,card_powersetCard,card_univ]
  omega

/-- One oriented read for each distinct revealed pair dominates the
reference plan for all support masks. -/
theorem replace_trace (ts : Trace I) (ht : (revealed ts).card ≤ b) :
    ∃ u : Plan I 0 b, ∀ H : Mask I, Miss u H → Miss (recorded ts) H := by
  have hpair (E : ↥(revealed ts)) : ∃ z : I × I, ({z.1,z.2} : Finset I) = E.val := by
    obtain ⟨i,j,_,he⟩ := card_eq_two.mp (mem_powersetCard.mp (mem_sdiff.mp E.property).1).2
    exact ⟨(i,j),he.symm⟩
  choose f hf using hpair
  let u : Plan I 0 b := ⟨(∅,(revealed ts).attach.image f),by simp,
    card_image_le.trans (by rw [card_attach]; exact ht)⟩
  refine ⟨u,fun H hM => (Mixed.miss_iff _ H).mpr ?_⟩
  intro F hF
  have hn := (mem_sdiff.mp ((Mixed.miss_iff u H).mp hM F hF)).2
  by_contra hmiss
  let y : ↥(revealed ts) := ⟨F.val,mem_sdiff.mpr ⟨F.property,hmiss⟩⟩
  exact hn (mem_image.mpr ⟨f y,mem_image.mpr ⟨y,mem_attach _ _,rfl⟩,hf y⟩)

def Hard (d : I → ℝ) (step : Controller Ω I) (b r : ℕ) : Prop :=
  ∀ (ω : Ω) (A : Matrix I I ℂ), Input d A →
    ∀ (ts : Trace I) (o : Option (Matrix I I ℂ)), Valid (step ω) (oracle A) ts [] o →
      (revealed ts).card ≤ b ∧ ∀ B, o = some B → B.rank ≤ r

def attainable (I : Type) [Fintype I] [DecidableEq I] (b r : ℕ) (ε : ℝ)
    (realOnly : Prop) (ρ : ℝ≥0∞) : Set ℝ≥0∞ :=
  {x | ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ μ : Measure Ω, ∃ step : Controller Ω I,
    IsProbabilityMeasure μ ∧ Hard (uniform I) step b r ∧ Terminates step ∧
    Game.HistoryEvents step ∧ MeasurableSet (Game.issues (uniform I) step r ε True) ∧
    ρ ≤ μ (Game.issues (uniform I) step r ε True) ∧
    (∀ A, Input (uniform I) A → MeasurableSet (Game.fails step r ε A)) ∧
    ∀ A ∈ inputs I realOnly, μ (Game.fails step r ε A) ≤ x}

theorem entries_suffice :
    Mixed.bounds I 0 b r ε True realOnly True ρ ⊆ attainable I b r ε realOnly ρ := by
  rintro x ⟨Ω,inst,μ,step,hμ,_,hs,hu,hr,hf,hx⟩
  obtain ⟨ht,hb,ho⟩ := hs trivial
  refine ⟨Ω,inst,μ,step,hμ,?_,ht,ho,hu,hr,hf,hx⟩
  intro ω A ha ts o hv
  obtain ⟨hc,he,hB⟩ := hb ω A ha ts o hv
  exact ⟨revealed_le ts hc he,hB⟩

theorem charged_action (hd : Game.Simplex (uniform I)) (he : 0 ≤ ε)
    {step : Controller Ω I} (hs : Hard (uniform I) step b r)
    (ω : Ω) (hi : ω ∈ Game.issues (uniform I) step r ε True) :
    ∃ p : Mixed.Plays I 0 b r ε True, ∀ A, Input (uniform I) A →
      p ∈ Game.bad A → ω ∈ Game.fails step r ε A := by
  have hv := reference_valid _ step ω hi.1
  rw [← ref_eq (uniform I)] at hv
  obtain ⟨hc,hr⟩ := hs ω _ hd.ref _ _ hv
  obtain ⟨u,hu⟩ := replace_trace _ hc
  obtain ⟨B,hB,hg⟩ := Game.bound_replacement (hd.norm hd.ref).le he (hr _ rfl) hi.2
  refine ⟨(⟨u⟩,⟨B,hB⟩),?_⟩
  rintro A hA ⟨hm,hfail⟩
  exact ⟨_,_,identical_replay hA (within_support A) step ω hi.1
    ⟨le_rfl,le_rfl⟩ (hu _ hm),fun hw => hfail (hg A (hd.norm hA).le hw)⟩

theorem charged_least (hr : 1 ≤ r) (hn : Fintype.card I = r+m+1)
    (hε : 0 ≤ ε) (hρ : ρ ≤ 1) (realOnly : Prop) (b : ℕ) :
    IsLeast (attainable I b r ε realOnly ρ)
      (ρ * Game.value (Mixed.game I 0 b r ε True realOnly)) := by
  refine ⟨entries_suffice (Mixed.least 0 b hr hn hε hρ True realOnly True).1,?_⟩
  rintro v ⟨Ω,inst,μ,step,hμ,hs,_,_,_,hc,_,hb⟩
  obtain ⟨x⟩ := play_exists hr hn hε True
  have : Nonempty (Mixed.Plays I 0 b r ε True) := ⟨⟨⟨emptyPlan I 0 b⟩,x.2⟩⟩
  refine le_trans (Game.dominate_lower (Mixed.game I 0 b r ε True realOnly)
    (fun a => Game.bad_open a.val) μ (Game.issues (uniform I) step r ε True)
    (fun a => Game.fails step r ε a.val) ?_ hc) (iSup_le fun a => hb a.val a.property)
  intro ω hi
  obtain ⟨p,hp⟩ := charged_action (uniform_simplex (by omega)) hε hs ω hi
  exact ⟨p,fun a => hp a.val a.property.1⟩

theorem window_exact (hr : 1 ≤ r) (hn : Fintype.card I = r+m+1)
    (hε : 0 ≤ ε) (hρ : ρ ≤ 1) (b : ℕ)
    (hR : realOnly → ε < 1 / (2*(m : ℝ)+1))
    (hC : ¬ realOnly → ε ≤ 1 / (2*(m : ℝ)+1) ∨ m=0) :
    IsLeast (attainable I b r ε realOnly ρ)
      (ρ * (pairRate I * (((Fintype.card I).choose 2 - b : ℕ) : ℝ≥0∞))) := by
  have hh : IsLeast (Mixed.bounds I 0 b r ε True realOnly True ρ)
      (ρ * (pairRate I * Mixed.missCount I 0 b)) := by
    by_cases h : realOnly
    · exact Window.common_exact 0 b hr hn hε hρ (hR h) realOnly True
    · rw [eq_false h]
      exact Window.complex_exact 0 b hr hn hε hρ (hC h) True
  have hl := charged_least hr hn hε hρ realOnly b
  rw [(Mixed.least 0 b hr hn hε hρ True realOnly True).unique hh] at hl
  simpa [Mixed.missCount] using hl

/-- The natural ceiling clips negative answers at zero. -/
def required (M : ℕ) (ρ v : ℝ) : ℕ := ⌈(M : ℝ) * (1 - v/ρ)⌉₊

theorem required_le (M : ℕ) {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 ≤ v) :
    required M ρ v ≤ M := by
  apply Nat.ceil_le.mpr
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ (div_nonneg hv hρ.le))

theorem zero_risk (M : ℕ) (ρ : ℝ) : required M ρ 0 = M := by
  simp [required]

theorem free_risk (M : ℕ) {ρ v : ℝ} (hρ : 0 < ρ) (hv : ρ ≤ v) :
    required M ρ v = 0 :=
  Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (sub_nonpos.mpr ((one_le_div hρ).mpr hv)))

/-- Exact comparison even for a budget above capacity. The cost can
vanish for an allowed risk at least as large as the issue requirement. -/
theorem invert {M : ℕ} {ρ v : ℝ} (hM : 0 < M) (hρ : 0 < ρ) (hv : 0 ≤ v) (b : ℕ) :
    ENNReal.ofReal ρ * ((M : ℝ≥0∞)⁻¹ * ((M - b : ℕ) : ℝ≥0∞)) ≤ ENNReal.ofReal v ↔
      required M ρ v ≤ b := by
  rcases le_total M b with hb|hb
  · exact iff_of_true (by simp [Nat.sub_eq_zero_of_le hb]) ((required_le M hρ hv).trans hb)
  have hfin : (M : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hM.ne')
  rw [← ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,ENNReal.toReal_ofReal hρ.le,ENNReal.toReal_ofReal hv,
    Nat.cast_sub hb,required,Nat.ceil_le]
  have hp : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  field_simp
  constructor <;> intro h <;> linarith

/-- Least hard pair budget for a prescribed risk under contract (C).
The lower bound permits adaptive column and entry reads with repeats.
A terminating entry-only controller attains the same target. -/
theorem prescribed (hr : 1 ≤ r) (hn : Fintype.card I = r+m+1)
    (hε : 0 ≤ ε) {ρ v : ℝ} (hp : 0 < ρ) (hρ : ρ ≤ 1) (hv : 0 ≤ v)
    (hR : realOnly → ε < 1 / (2*(m : ℝ)+1))
    (hC : ¬ realOnly → ε ≤ 1 / (2*(m : ℝ)+1) ∨ m=0) :
    IsLeast {b : ℕ | ∃ x ∈ attainable I b r ε realOnly (ENNReal.ofReal ρ),
      x ≤ ENNReal.ofReal v} (required ((Fintype.card I).choose 2) ρ v) := by
  have hm : 0 < (Fintype.card I).choose 2 := Nat.choose_pos (by omega)
  have he := window_exact (realOnly := realOnly) hr hn hε (ENNReal.ofReal_le_one.mpr hρ)
  constructor
  · exact ⟨_,(he _ hR hC).1,(invert hm hp hv _).mpr le_rfl⟩
  · rintro b ⟨x,hx,hv'⟩
    exact (invert hm hp hv b).mp (((he b hR hC).2 hx).trans hv')

end P10.PairCost
