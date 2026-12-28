module

public import P10.GameGrid

@[expose] public section

/-! The finite input game is exactly a finite linear program, including
when some signatures coincide or a row has no bad action. Each column is
an attained Boolean signature. The section back to actions uses one
representative per column. -/
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal Classical
namespace P10.Game.LP

variable {X A : Type} [Fintype A]

def bits (B : A → Set X) (x : X) (a : A) : Bool := if x ∈ B a then true else false

abbrev Column (B : A → Set X) := ↥(Set.range (bits B))

def encode (B : A → Set X) (x : X) : Column B := ⟨bits B x,x,rfl⟩
def rep (B : A → Set X) (c : Column B) : X := Classical.choose c.property

omit [Fintype A] in
theorem rep_bad (B : A → Set X) (c : Column B) (a : A) :
    rep B c ∈ B a ↔ c.val a = true := by
  have h : bits B (rep B c) = c.val := Classical.choose_spec c.property
  rw [← h]
  simp [bits]

def row (B : A → Set X) (a : A) : Finset (Column B) :=
  Finset.univ.filter fun c => c.val a = true

def bound (B : A → Set X) (q : ℝ) : Prop :=
  0 ≤ q ∧ ∃ w : Column B → ℝ, (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧
    ∀ a, ∑ c ∈ row B a, w c ≤ q

variable [MeasurableSpace X]

omit [Fintype A] in
theorem encode_meas (B : A → Set X) (h : ∀ a, MeasurableSet (B a)) :
    Measurable (encode B) := by
  have hb : Measurable (bits B) := Measurable.of_eval fun a =>
    Measurable.ite (h a) measurable_const measurable_const
  exact hb.subtype_mk

theorem compress (B : A → Set X) (h : ∀ a, MeasurableSet (B a))
    (ν : ProbabilityMeasure X) :
    ∃ w : Column B → ℝ, (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧
      ∀ a, ∑ c ∈ row B a, w c = (cost B ν a).toReal := by
  let μ := (ν : Measure X)
  let w (c : Column B) := μ.real ((encode B) ⁻¹' {c})
  have hs (s : Finset (Column B)) : ∑ c ∈ s, w c = μ.real ((encode B) ⁻¹' (s : Set _)) :=
    sum_measureReal_preimage_singleton s (fun c _ => encode_meas B h (measurableSet_singleton c))
  refine ⟨w,fun _ => measureReal_nonneg,?_,?_⟩
  · rw [hs,Finset.coe_univ,preimage_univ,measureReal_def,measure_univ,ENNReal.toReal_one]
  · intro a
    have he : (encode B) ⁻¹' (↑(row B a) : Set (Column B)) = B a := by
      ext x
      simp [row,encode,bits]
    rw [hs,he]
    rfl

def expand (B : A → Set X) (w : Column B → ℝ) : Measure X :=
  Measure.sum (fun c => (ENNReal.ofReal (w c)) • Measure.dirac (rep B c))

theorem expand_prob (B : A → Set X) (w : Column B → ℝ)
    (hw : ∀ c, 0 ≤ w c) (hs : ∑ c, w c = 1) : IsProbabilityMeasure (expand B w) := by
  constructor
  rw [expand,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => hw c),hs,ENNReal.ofReal_one]

theorem expand_row (B : A → Set X) (h : ∀ a, MeasurableSet (B a))
    (w : Column B → ℝ) (hw : ∀ c, 0 ≤ w c) (a : A) :
    expand B w (B a) = ENNReal.ofReal (∑ c ∈ row B a, w c) := by
  rw [expand,Measure.sum_apply _ (h a),tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun c _ => hw c),row,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  rw [smul_apply,smul_eq_mul,Measure.dirac_apply' _ (h a),Set.indicator_apply,rep_bad]
  split <;> simp

theorem bound_iff (B : A → Set X) (h : ∀ a, MeasurableSet (B a)) (q : ℝ) :
    bound B q ↔ 0 ≤ q ∧ attainable B (ENNReal.ofReal q) := by
  constructor
  · rintro ⟨h₀,w,hw,hs,hrow⟩
    refine ⟨h₀,⟨expand B w,expand_prob B w hw hs⟩,fun a => ?_⟩
    change expand B w (B a) ≤ _
    rw [expand_row B h w hw]
    exact ENNReal.ofReal_le_ofReal (hrow a)
  · rintro ⟨h₀,ν,hν⟩
    obtain ⟨w,hw,hs,hr⟩ := compress B h ν
    refine ⟨h₀,w,hw,hs,fun a => ?_⟩
    rw [hr]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hν a)).trans_eq
      (ENNReal.toReal_ofReal h₀)

#print axioms bound_iff
end P10.Game.LP
