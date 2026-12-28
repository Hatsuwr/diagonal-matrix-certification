module

public import P10.ArcBase

@[expose] public section

/-! A grid bound for closed arcs, including a chosen exceptional cap with one
fewer grid point. No regularity of a map of cap centers is required. -/
noncomputable section
open MeasureTheory Real Metric Finset
namespace P10.Arc
local instance : Fact (0 < 2*π) := ⟨two_pi_pos⟩

def grid (n : ℕ) (s : ℝ) (j : Fin n) : Θ := (s + j.val * (2*π/n) : ℝ)

variable {n m : ℕ} {a : ℝ}

def hits (n : ℕ) (s : ℝ) (v : Θ) (a : ℝ) : Finset (Fin n) := by
  classical
  exact univ.filter (fun j => grid n s j ∈ closedBall v a)

lemma hit_iff (s : ℝ) (v : Θ) (a : ℝ) (j : Fin n) :
    j ∈ hits n s v a ↔ grid n s j ∈ closedBall v a := by
  classical
  simp [hits]

lemma up (hn : 0 < n) (s : ℝ) (v : Θ) (a : ℝ) (j : Fin n)
    (hj : j ∈ hits n s v a) :
    ∃ b : ℤ, b % n = j.val ∧
      (lift v - a - s) * n / (2*π) ≤ (b : ℝ) ∧
      (b : ℝ) ≤ (lift v + a - s) * n / (2*π) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hv : s + j.val*(2*π/n) ∈
      ((↑) : ℝ → Θ) ⁻¹' closedBall (↑(lift v) : Θ) a := by
    rw [lift_coe]
    exact (hit_iff s v a j).mp hj
  rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion] at hv
  obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hv
  rw [Real.closedBall_eq_Icc,Set.mem_Icc,zsmul_eq_mul] at hz
  refine ⟨(j.val:ℤ) - z*n,?_,?_,?_⟩
  · rw [Int.sub_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]
  · rw [div_le_iff₀ two_pi_pos]
    push_cast
    have h := mul_le_mul_of_nonneg_right hz.1 hp.le
    field_simp at h
    linarith only [h]
  · rw [le_div_iff₀ two_pi_pos]
    push_cast
    have h := mul_le_mul_of_nonneg_right hz.2 hp.le
    field_simp at h
    linarith only [h]

lemma count_int (hn : 0 < n) (s : ℝ) (v : Θ) (a : ℝ) (T : Finset ℤ)
    (h : ∀ b : ℤ, (lift v - a - s) * n / (2*π) ≤ b →
      (b : ℝ) ≤ (lift v + a - s) * n / (2*π) → b ∈ T) :
    (hits n s v a).card ≤ T.card := by
  classical
  choose! f hf using up hn s v a
  refine card_le_card_of_injOn f (fun j hj => h _ (hf j hj).2.1 (hf j hj).2.2) ?_
  intro i hi j hj he
  have e := (hf i hi).1.symm.trans ((congrArg (fun z : ℤ => z % n) he).trans (hf j hj).1)
  exact Fin.ext (by exact_mod_cast e)

lemma count_all (hn : 0 < n) (hm : n*(a/π) < (m:ℝ)) (s : ℝ) (v : Θ) :
    (hits n s v a).card ≤ m := by
  let l := (lift v - a - s)*n/(2*π)
  let T : Finset ℤ := Ico ⌈l⌉ (⌈l⌉+m)
  refine (count_int hn s v a T ?_).trans_eq ?_
  · intro b hb hb'
    have hl : (lift v+a-s)*n/(2*π) = l+n*(a/π) := by
      unfold l
      ring
    rw [hl] at hb'
    refine mem_Ico.mpr ⟨Int.ceil_le.mpr hb,?_⟩
    apply (Int.cast_lt (R:=ℝ)).mp
    push_cast
    exact hb'.trans_lt (add_lt_add_of_le_of_lt (Int.le_ceil l) hm)
  · simp [T,Int.card_Ico]

lemma count_less (ha : 0 ≤ a) (hn : 0 < n) (hm : n*(a/π) < (m:ℝ)) (v : Θ) :
    ∃ s, (hits n s v a).card < m := by
  let b := (m - n*(a/π))/2
  let s := lift v - a - b*(2*π)/n
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have h₁ : (lift v-a-s)*n/(2*π) = b := by
    unfold s
    field_simp
    ring
  have h₂ : (lift v+a-s)*n/(2*π) = b+n*(a/π) := by
    rw [←h₁]
    ring
  refine ⟨s,(count_int hn s v a (Ioo (0:ℤ) m) ?_).trans_lt ?_⟩
  · intro z hz hz'
    rw [h₁] at hz
    rw [h₂] at hz'
    refine mem_Ioo.mpr ⟨?_,?_⟩
    · exact_mod_cast (show (0:ℝ) < z from lt_of_lt_of_le (by unfold b; linarith) hz)
    · exact_mod_cast (show (z:ℝ) < m from hz'.trans_lt (by unfold b; linarith))
  · rw [Int.card_Ioo]
    have hp : 0 < m := by
      by_contra! h
      have h' : 0 ≤ (n:ℝ)*(a/π) := by positivity
      exact h'.not_gt (by simpa [show m=0 by omega] using hm)
    omega

#print axioms count_all
#print axioms count_less
end P10.Arc
