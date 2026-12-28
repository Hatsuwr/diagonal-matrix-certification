module

public import P10.ToleranceAverage
public import P10.ToleranceGame
public import P10.MixedRiskGuess

@[expose] public section

/-! Sharpness by a finite mixture of separating plans. Each plan is
symmetrized independently. In one term of this mixture, either a second
edge is detected or the law guessing the first edge has positive success.
This proves strict improvement without using a quantitative two-edge
conditional detection estimate. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder ENNReal
namespace P10.Window
open MeasureTheory UpperUnreadMatrix P10.Global P10.Two
open P10.Mixed (unread missCount Output)

set_option maxHeartbeats 450000
variable {I : Type} [Fintype I] [DecidableEq I] {k e r m : ℕ}
    {ε : ℝ} {realOnly : Prop} {ρ : ℝ≥0∞}

def nominate (P : Edge I → Edge I → Plan I k e) (j : Slot I)
    (b : Output I r ε) : Mixed.Plays I k e r ε True :=
  (⟨relabel (P j.1.1 j.1.2) j.2⟩,b)

theorem strict_game (hr : 1 ≤ r) (hn : Fintype.card I = r+m+1)
    (hε : 0 ≤ ε) (hR : realOnly → 1 ≤ 2*(ε*m)+ε)
    (hC : ¬ realOnly → 0 < m ∧ 1 < 2*(ε*m)+ε)
    (hpos : 0 < missCount I k e) (hpart : missCount I k e < (Fintype.card I).choose 2) :
    Game.value (Mixed.game I k e r ε True realOnly) < pairRate I * missCount I k e := by
  have hn' : 2 ≤ Fintype.card I := by omega
  have : Nonempty (Edge I) := edge_nonempty hn'
  have hi : Nonempty (↥(inputs I realOnly)) := by
    obtain ⟨E⟩ := edge_nonempty hn'
    exact ⟨⟨pair (left E) (right E) 0,pair_input (edge_ne E) (by simp),
      fun _ => pair_real (edge_ne E) rfl⟩⟩
  choose P hP using separating_plan hpos hpart
  obtain ⟨p,hp,hguess⟩ := Mixed.strict_guess hr hn hε hR hC
  choose ν hν using hguess
  let η (j : Slot I) := (ν j.1.1).map (nominate P j)
  have hm (j : Slot I) : Measurable (nominate P j (r:=r) (ε:=ε)) :=
    (show Continuous (nominate P j (r:=r) (ε:=ε)) from
      continuous_const.prodMk continuous_id).measurable
  have hη (j : Slot I) : IsProbabilityMeasure (η j) := by
    rw [isProbabilityMeasure_iff]
    unfold η
    rw [Measure.map_apply (hm j) MeasurableSet.univ,Set.preimage_univ]
    exact isProbabilityMeasure_iff.mp (hν j.1.1).1
  have hb : pairRate I * missCount I k e ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.choose_pos hn').ne'))
      (ENNReal.natCast_ne_top _)
  refine strict_average (Mixed.game I k e r ε True realOnly) (fun w => (Game.bad_open w.val).measurableSet) η hη hp hb ?_
  rintro ⟨A,hA,hreal⟩
  obtain ⟨E,hE⟩ := support_or_zero hn' hA
  have hspecial (F : Edge I) : envelope P E ((E,F),1) = 1 := by
    have hm' : E.val.image (1 : Equiv.Perm I) ∈ unread (P E F) := by
      rw [show ⇑(1 : Equiv.Perm I) = id from rfl,image_id]; exact (hP E F).2.1
    exact ite_eq_left hm'
  have hbad : MeasurableSet (Game.bad A : Set (Mixed.Plays I k e r ε True)) :=
    (Game.bad_open A).measurableSet
  refine ⟨envelope P E,envelope_bound hn' P (fun a b => (hP a b).1) E,?_,?_⟩
  · intro j
    change η j (Game.bad A) ≤ _
    by_cases h : E.val.image j.2 ∈ unread (P j.1.1 j.1.2)
    · have : IsProbabilityMeasure (η j) := hη j
      rw [envelope,marker,ite_eq_left h]
      exact prob_le_one
    have hnone : (nominate P j (r:=r) (ε:=ε)) ⁻¹' Game.bad A = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro b hfail
      rcases hE with href|⟨a,c,hac,hnz,he⟩
      · exact hfail.2 (href.symm ▸ b.property.2 trivial)
      apply h
      rw [he,image_insert,image_singleton]
      exact missed_relabel _ _ hac hnz hfail.1
    unfold η
    rw [Measure.map_apply (hm j) hbad,hnone,measure_empty]
    exact bot_le
  by_cases hsingle : Miss (mask E) (unorderedHits A)
  · refine ⟨((E,E),1),?_,hspecial E⟩
    obtain ⟨z,hz,hz',he⟩ := completion hA hsingle
    change η ((E,E),1) (Game.bad A) ≤ _
    unfold η
    rw [Measure.map_apply (hm _) hbad]
    refine le_trans (measure_mono ?_) ((hν E).2 z hz (fun h => hz' (hreal h)))
    intro b hfail
    change b.val ∉ Game.win (pair (left E) (right E) z) r ε
    rw [←he]
    exact hfail.2
  obtain ⟨F,hF,a,c,hac,hnz,hv⟩ := other_pair hA E hsingle
  refine ⟨((E,F),1),?_,hspecial F⟩
  have hnone : (nominate P ((E,F),1) (r:=r) (ε:=ε)) ⁻¹' Game.bad A = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro b hfail
    apply (hP E F).2.2 hF
    rw [hv]
    exact missed_relabel (P E F) 1 hac hnz hfail.1
  change η ((E,F),1) (Game.bad A) ≤ _
  unfold η
  rw [Measure.map_apply (hm _) hbad,hnone,measure_empty]
  exact bot_le

theorem strict_service (hr : 1 ≤ r) (hn : Fintype.card I = r+m+1)
    (hε : 0 ≤ ε) (hρ : ρ ≤ 1) (hρ' : 0 < ρ) (total : Prop)
    (hR : realOnly → 1 ≤ 2*(ε*m)+ε) (hC : ¬ realOnly → 0 < m ∧ 1 < 2*(ε*m)+ε)
    (hpos : 0 < missCount I k e) (hpart : missCount I k e < (Fintype.card I).choose 2) :
    ∃ b, IsLeast (Mixed.bounds I k e r ε True realOnly total ρ) b ∧
      b < ρ * (pairRate I * missCount I k e) := by
  refine ⟨_,Mixed.least k e hr hn hε hρ True realOnly total,?_⟩
  exact ENNReal.mul_lt_mul_right hρ'.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hρ)
    (strict_game hr hn hε hR hC hpos hpart)

/-- The stated universal risk bound, in the original controller class. -/
theorem universal_upper (k e : ℕ) (hr : 1 ≤ r) (hn : Fintype.card I = r+m+1)
    (hε : 0 ≤ ε) (hρ : ρ ≤ 1) (realOnly total : Prop) :
    ∃ b, IsLeast (Mixed.bounds I k e r ε True realOnly total ρ) b ∧
      b ≤ ρ * (pairRate I * missCount I k e) :=
  ⟨_,Mixed.least k e hr hn hε hρ True realOnly total,
    mul_le_mul' le_rfl (baseline k e hr hn hε realOnly)⟩

/-- With partial observation, the real equality interval is open
at the critical tolerance, even when the rank gap is one. -/
theorem real_iff (hr : 1 ≤ r) (hn : Fintype.card I = r+m+1)
    (hε : 0 ≤ ε) (hρ : ρ ≤ 1) (hρ' : 0 < ρ) (total : Prop)
    (hpos : 0 < missCount I k e) (hpart : missCount I k e < (Fintype.card I).choose 2) :
    IsLeast (Mixed.bounds I k e r ε True True total ρ) (ρ * (pairRate I * missCount I k e))
      ↔ ε < 1 / (2*(m : ℝ)+1) := by
  refine ⟨fun h => ?_,fun hs => common_exact k e hr hn hε hρ hs True total⟩
  by_contra! hs
  have hh := (div_le_iff₀ (by positivity : 0 < 2*(m : ℝ)+1)).mp hs
  obtain ⟨b,hb,hl⟩ := strict_service (realOnly:=True) hr hn hε hρ hρ' total
    (fun _ => by linarith) (fun hc => (hc trivial).elim) hpos hpart
  exact hl.not_ge (h.2 hb.1)

/-- With partial observation, the complex equality interval includes
the critical tolerance, and is unbounded in the rank-gap-one case. -/
theorem complex_iff (hr : 1 ≤ r) (hn : Fintype.card I = r+m+1)
    (hε : 0 ≤ ε) (hρ : ρ ≤ 1) (hρ' : 0 < ρ) (total : Prop)
    (hpos : 0 < missCount I k e) (hpart : missCount I k e < (Fintype.card I).choose 2) :
    IsLeast (Mixed.bounds I k e r ε True False total ρ) (ρ * (pairRate I * missCount I k e))
      ↔ ε ≤ 1 / (2*(m : ℝ)+1) ∨ m=0 := by
  refine ⟨fun h => ?_,fun hs => complex_exact k e hr hn hε hρ hs total⟩
  by_contra! hs
  have hh := (div_lt_iff₀ (by positivity : 0 < 2*(m : ℝ)+1)).mp hs.1
  obtain ⟨b,hb,hl⟩ := strict_service (realOnly:=False) hr hn hε hρ hρ' total
    (fun hc => hc.elim) (fun _ => ⟨Nat.pos_of_ne_zero hs.2,by linarith⟩) hpos hpart
  exact hl.not_ge (h.2 hb.1)

end P10.Window
