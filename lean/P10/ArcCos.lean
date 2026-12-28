module

public import P10.ArcAverage

@[expose] public section

/-! Angular mass for arbitrary thresholds. -/
noncomputable section
open MeasureTheory Set Real Metric
open scoped ENNReal
namespace P10.Arc

theorem dot_arccos_iff {c : ℝ} (hc : -1 ≤ c) (hu : c ≤ 1) (x y : Θ) :
    c ≤ (phase x * star (phase y)).re ↔ dist x y ≤ arccos c := by
  rw [dot]
  constructor
  · intro h
    by_contra! hd
    have h₁ := cos_lt_cos_of_nonneg_of_le_pi (arccos_nonneg c) (dist_pi x y) hd
    rw [cos_arccos hc hu] at h₁
    exact h₁.not_ge h
  · intro h
    have h₁ := cos_le_cos_of_nonneg_of_le_pi dist_nonneg (arccos_le_pi c) h
    rwa [cos_arccos hc hu] at h₁

theorem dot_arccos' {c : ℝ} (hc : -1 ≤ c) (hu : c ≤ 1) {z : ℂ} (hn : ‖z‖ = 1) :
    law {u | c ≤ (z * star (phase u)).re} = ENNReal.ofReal (arccos c / π) := by
  obtain ⟨x,rfl⟩ := phase_onto z hn
  have heq : {u | c ≤ (phase x * star (phase u)).re} = closedBall x (arccos c) := by
    ext y
    rw [mem_closedBall,dist_comm]
    exact dot_arccos_iff hc hu x y
  rw [heq]
  exact ball_mass x (arccos_le_pi c)

theorem dot_arccos {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1) {z : ℂ} (hn : ‖z‖ = 1) :
    law {u | c ≤ (z * star (phase u)).re} = ENNReal.ofReal (arccos c / π) :=
  dot_arccos' (by linarith) hu hn

#print axioms dot_arccos
end P10.Arc
