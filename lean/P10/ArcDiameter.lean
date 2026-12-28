module

public import P10.ArcChord

@[expose] public section

/-! Any collection of unit phases of chordal diameter E < 1 fits in a
closed cap of normalized length arcsin(E/2)/π. The cap can be selected
without any compactness, measurability or endpoint-attainment assumption. -/
noncomputable section
open MeasureTheory Set Real Metric
open scoped ENNReal
namespace P10.Arc

theorem angle_cover (S : Set Θ) (a : ℝ) (ha : 0 ≤ a) (hu : 2 * a ≤ π)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ a) :
    ∃ c, S ⊆ closedBall c (a/2) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · exact ⟨0,empty_subset _⟩
  let t (x : Θ) := lift (x-p)
  have hproj (x : Θ) : (t x : Θ) = x-p := lift_coe _
  have hlen (x : Θ) (hx : x ∈ S) : |t x| ≤ a := by
    rw [show t x = lift (x-p) from rfl,lift_abs,← dist_eq_norm]
    exact hd x hx p hp
  have hxy (x : Θ) (hx : x ∈ S) (y : Θ) (hy : y ∈ S) : |t x - t y| ≤ a := by
    obtain ⟨hx₁,hx₂⟩ := abs_le.mp (hlen x hx)
    obtain ⟨hy₁,hy₂⟩ := abs_le.mp (hlen y hy)
    have hb : |t x - t y| ≤ π := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [← norm_coe hb,AddCircle.coe_sub,hproj,hproj,sub_sub_sub_cancel_right,← dist_eq_norm]
    exact hd x hx y hy
  let b := sInf (t '' S)
  have hbt : BddBelow (t '' S) := by
    refine ⟨-a,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (abs_le.mp (hlen x hx)).1
  let c := b + a/2
  refine ⟨(c : Θ) + p,?_⟩
  intro x hx
  have hb : b ≤ t x := csInf_le hbt ⟨x,hx,rfl⟩
  have hc : t x - a ≤ b := by
    refine le_csInf ⟨t p,p,hp,rfl⟩ ?_
    rintro _ ⟨y,hy,rfl⟩
    linarith [(abs_le.mp (hxy x hx y hy)).2]
  have hxc : |t x - c| ≤ a/2 := abs_le.mpr (by unfold c; constructor <;> linarith)
  have hpx : x - ((c:Θ) + p) = ((t x - c : ℝ) : Θ) := by
    rw [AddCircle.coe_sub,hproj]
    abel
  rw [mem_closedBall,dist_eq_norm,hpx,norm_coe (hxc.trans (by linarith))]
  exact hxc

theorem cover {E : ℝ} (he : 0 ≤ E) (ht : E < 1) (S : Set Θ)
    (hd : ∀ x ∈ S, ∀ y ∈ S, ‖phase x - phase y‖ ≤ E) :
    ∃ c, S ⊆ closedBall c (width E) := by
  obtain ⟨c,hc⟩ := angle_cover S (2 * width E) (by linarith [width_nonneg he])
    (by linarith [small he ht]) (fun x hx y hy => (chord_iff he ht x y).mp (hd x hx y hy))
  exact ⟨c,by simpa using hc⟩

theorem diameter_le {E : ℝ} (he : 0 ≤ E) (ht : E < 1) (S : Set Θ)
    (hd : ∀ x ∈ S, ∀ y ∈ S, ‖phase x - phase y‖ ≤ E) :
    law S ≤ portion E := by
  obtain ⟨c,hc⟩ := cover he ht S hd
  exact (measure_mono hc).trans_eq (ball_mass c (by linarith [small he ht,pi_pos]))

#print axioms cover
#print axioms diameter_le
end P10.Arc
