module

public import P10.GlobalPlan

@[expose] public section

/-! Finite support-mask hitting game. A maximum over all masks charges
zero for safe masks, so the game has value zero when no mask is dangerous.
An optimal distribution exists by compactness of the finite simplex. -/
noncomputable section
open Matrix Finset P10.Zero
open scoped Classical
namespace P10.Global

variable {Ω : Type} [Fintype Ω]

def Law (w : Ω → ℝ) : Prop := (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1

def mass (w : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  ∑ a, if P a then w a else 0

theorem mass_nn {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) (P : Ω → Prop) : 0 ≤ mass w P := by
  refine sum_nonneg fun i _ => ?_
  split
  · exact hw i
  · exact le_rfl

theorem mass_mono {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) {P R : Ω → Prop}
    (h : ∀ a, P a → R a) : mass w P ≤ mass w R := by
  refine sum_le_sum fun i _ => ?_
  by_cases h₁ : P i
  · simp [h₁,h i h₁]
  · simp only [ite_eq_right h₁]
    split
    · exact hw i
    · exact le_rfl

theorem mass_congr (w : Ω → ℝ) {P R : Ω → Prop} (h : ∀ a, P a ↔ R a) :
    mass w P = mass w R := congrArg (mass w) (funext fun a => propext (h a))

theorem continuous_mass (P : Ω → Prop) : Continuous (fun w : Ω → ℝ => mass w P) := by
  simp only [mass,← sum_filter]
  fun_prop

theorem compact_laws (Ω : Type) [Fintype Ω] : IsCompact {w : Ω → ℝ | Law w} := by
  have hc : IsClosed {w : Ω → ℝ | Law w} := by
    simp only [Law,Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)) ?_
    apply isClosed_eq _ continuous_const
    fun_prop
  have hb : {w : Ω → ℝ | Law w} ⊆ Set.Icc 0 1 := fun w hw =>
    ⟨hw.1,fun i => (single_le_sum (f := w) (fun _ _ => hw.1 _) (mem_univ i)).trans_eq hw.2⟩
  exact isCompact_Icc.of_isClosed_subset hc hb

def atom (x : Ω) (i : Ω) : ℝ := if i=x then 1 else 0

theorem law_atom (x : Ω) : Law (atom x) := by
  constructor
  · intro i
    unfold atom
    split <;> norm_num
  · simp [atom]

variable {I : Type} [Fintype I] [DecidableEq I] {k e : ℕ}

def avoid (w : Plan I k e → ℝ) (H : Mask I) := mass w (fun p => Miss p H)

def row (d : I → ℝ) (T : Finset I) (c : ℝ) (H : Mask I) (w : Plan I k e → ℝ) : ℝ :=
  if Dangerous d T c H then avoid w H else 0

def worst (d : I → ℝ) (T : Finset I) (c : ℝ) (w : Plan I k e → ℝ) : ℝ :=
  (univ : Finset (Mask I)).sup' univ_nonempty (fun H => row d T c H w)

def value (d : I → ℝ) (T : Finset I) (c : ℝ) (k e : ℕ) :=
  sInf {x : ℝ | ∃ w : Plan I k e → ℝ, Law w ∧ worst d T c w = x}

variable {d : I → ℝ} {T : Finset I} {c : ℝ}

theorem continuous_worst (d : I → ℝ) (T : Finset I) (c : ℝ) (k e : ℕ) :
    Continuous (fun w : Plan I k e → ℝ => worst d T c w) := by
  refine Continuous.finset_sup'_apply (s := univ) (f := fun H w => row d T c H w)
    univ_nonempty ?_
  intro H _
  by_cases h : Dangerous d T c H
  · simp only [row,ite_eq_left h]
    exact continuous_mass _
  · simp only [row,ite_eq_right h]
    exact continuous_const

theorem worst_nn (d : I → ℝ) (T : Finset I) (c : ℝ) {w : Plan I k e → ℝ} (hw : Law w) :
    0 ≤ worst d T c w := by
  apply le_sup'_of_le (fun H => row d T c H w) (mem_univ ∅)
  unfold row
  split
  · exact mass_nn hw.1 _
  · exact le_rfl

theorem avoid_le_worst (w : Plan I k e → ℝ) {H : Mask I} (hh : Dangerous d T c H) :
    avoid w H ≤ worst d T c w := by
  have h := le_sup' (fun H => row d T c H w) (mem_univ H)
  rwa [row,ite_eq_left hh] at h

theorem worst_le {w : Plan I k e → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ H, Dangerous d T c H → avoid w H ≤ b) : worst d T c w ≤ b := by
  refine Finset.sup'_le _ _ fun H _ => ?_
  unfold row
  split
  · exact h _ ‹_›
  · exact hb

/-- The infimum in the finite game is attained. -/
theorem optimal (d : I → ℝ) (T : Finset I) (c : ℝ) (k e : ℕ) :
    ∃ w : Plan I k e → ℝ, Law w ∧ worst d T c w = value d T c k e ∧
      ∀ u : Plan I k e → ℝ, Law u → value d T c k e ≤ worst d T c u := by
  obtain ⟨w,hw,hm⟩ := (compact_laws (Plan I k e)).exists_isMinOn
    ⟨atom (emptyPlan I k e),law_atom _⟩ (continuous_worst d T c k e).continuousOn
  have hl : IsLeast {x : ℝ | ∃ u : Plan I k e → ℝ, Law u ∧ worst d T c u = x}
      (worst d T c w) := by
    refine ⟨⟨w,hw,rfl⟩,?_⟩
    rintro x ⟨u,hu,rfl⟩
    exact hm hu
  have he : worst d T c w = value d T c k e := hl.csInf_eq.symm
  exact ⟨w,hw,he,fun _ hu => he.ge.trans (hm hu)⟩

theorem value_nonneg (d : I → ℝ) (T : Finset I) (c : ℝ) (k e : ℕ) :
    0 ≤ value d T c k e := by
  obtain ⟨w,hw,he,_⟩ := optimal d T c k e
  exact (worst_nn d T c hw).trans_eq he

end P10.Global
#print axioms P10.Global.compact_laws
#print axioms P10.Global.optimal
