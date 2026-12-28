module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import P10.GameLP

@[expose] public section

/-! Rational rigidity for finite probability games. The proof works over
real weights. It uses additive perturbations, with no rationality
assumption on the underlying action space or on the input rows. -/
noncomputable section
open Finset
open scoped Classical
namespace P10.Rational

theorem rat_of_rigid (x : ℝ) (h : ∀ φ : ℝ →+ ℝ, φ 1 = 0 → φ x = 0) :
    ∃ q : ℚ, (q:ℝ) = x := by
  let U := Submodule.span ℚ ({1} : Set ℝ)
  by_cases hx : x ∈ U
  · obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨q,by simpa [Rat.smul_def] using hq⟩
  obtain ⟨f,hf,hU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have h1 : f 1 = 0 := by
    have hh : (1:ℝ) ∈ U := Submodule.subset_span (by simp)
    have hg : f 1 ∈ U.map f := Submodule.mem_map_of_mem hh
    rwa [hU,Submodule.mem_bot] at hg
  let φ : ℝ →+ ℝ := {
    toFun := fun y => (f y : ℝ)
    map_zero' := by simp
    map_add' := by intros; simp }
  have he := h φ (by simp [φ,h1])
  exact (hf (Rat.cast_eq_zero.mp he)).elim

/-- All nonnegative slacks in a finite system remain nonnegative after
a common sufficiently small perturbation of either sign. -/
theorem small (φ : ℝ →+ ℝ) (S : Finset ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ u : ℝ, |u| ≤ t → ∀ s ∈ S, 0 ≤ s → 0 ≤ s + u * φ s := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a T _ ih =>
    obtain ⟨t,ht,hh⟩ := ih
    by_cases ha : 0 < a
    · have hd : 0 < |φ a| + 1 := by positivity
      refine ⟨min t (a/(|φ a|+1)),lt_min ht (div_pos ha hd),?_⟩
      intro u hu s hs hn
      obtain ⟨h₁,h₂⟩ := le_min_iff.mp hu
      rcases mem_insert.mp hs with rfl | hs
      · have hv := (le_div_iff₀ hd).mp h₂
        have hb := neg_le_abs (u * φ s)
        rw [abs_mul] at hb
        nlinarith [abs_nonneg u]
      · exact hh u h₁ s hs hn
    · refine ⟨t,ht,?_⟩
      intro u hu s hs hn
      rcases mem_insert.mp hs with rfl | hs
      · rw [le_antisymm (not_lt.mp ha) hn,map_zero]
        simp
      · exact hh u hu s hs hn
end P10.Rational
