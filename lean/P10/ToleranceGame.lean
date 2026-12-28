module

public import P10.Tolerance
public import P10.TolerancePlan

@[expose] public section

/-! Arbitrary mixed-budget, equal-rank probability of failure for
correct reference service. The lower bounds cover adaptive strategies
and the upper bound is realized by symmetrizing an optimal plan. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder ENNReal
namespace P10.Window
open MeasureTheory UpperUnreadMatrix P10.Global P10.Two
open P10.Mixed (missCount unread)

set_option maxHeartbeats 850000
variable {I : Type} [Fintype I] [DecidableEq I] {k e r m : ℕ} {ε : ℝ}
    {ρ : ℝ≥0∞}

/-- Even with positive tolerance, the elementary symmetrized detector
provides a universal upper bound. -/
theorem baseline (k e : ℕ) (hr : 1 ≤ r) (hn : Fintype.card I = r+m+1)
    (hε : 0 ≤ ε) (realOnly : Prop) :
    Game.value (Mixed.game I k e r ε True realOnly) ≤ pairRate I * missCount I k e := by
  obtain ⟨p,hp⟩ := optimal_plan I k e
  obtain ⟨x⟩ := play_exists hr hn hε True
  let a (σ : Equiv.Perm I) : Mixed.Plays I k e r ε True := (⟨relabel p σ⟩,x.2)
  let v := (Fintype.card (Equiv.Perm I) : ℝ≥0∞)⁻¹
  have hv : v * Fintype.card (Equiv.Perm I) = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_pos.ne') (by finiteness)
  let ν := v • Measure.sum (fun σ => Measure.dirac (a σ))
  have hν : IsProbabilityMeasure ν := by
    rw [isProbabilityMeasure_iff]
    unfold ν
    rw [smul_apply,smul_eq_mul,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [measure_univ,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact hv
  refine iInf_le_of_le (⟨ν,hν⟩ : ProbabilityMeasure (Mixed.Plays I k e r ε True)) ?_
  apply iSup_le
  rintro ⟨A,hA,_⟩
  change ν (Game.bad A) ≤ _
  have hbad : MeasurableSet (Game.bad A : Set (Mixed.Plays I k e r ε True)) :=
    (Game.bad_open A).measurableSet
  unfold ν
  rw [smul_apply,smul_eq_mul,Measure.sum_apply _ hbad,tsum_fintype]
  by_cases ho : ∀ i j, i ≠ j → A i j = 0
  · have href : A = diagR (uniform I) := by
      ext i j
      by_cases hij : i=j
      · subst j
        simp [diagR,hA.diag]
      · simp [diagR,ho i j hij,hij]
    have hw (σ : Equiv.Perm I) : a σ ∉ Game.bad A :=
      fun h => h.2 (href.symm ▸ x.2.property.2 trivial)
    rw [sum_eq_zero (fun σ _ => by
      rw [Measure.dirac_apply' _ hbad,Set.indicator_of_notMem (hw σ)]),mul_zero]
    exact bot_le
  push Not at ho
  obtain ⟨i,j,hij,hne⟩ := ho
  let E : Edge I := ⟨{i,j},mem_powersetCard.mpr ⟨subset_univ _,card_pair hij⟩⟩
  have hmarker (σ : Equiv.Perm I) : Measure.dirac (a σ) (Game.bad A) ≤ marker (unread p) E σ := by
    rw [Measure.dirac_apply' _ hbad]
    by_cases h : a σ ∈ Game.bad A
    · have hh : E.val.image σ ∈ unread p := by
        change ({i,j} : Finset I).image σ ∈ unread p
        rw [image_insert,image_singleton]
        exact missed_relabel p σ hij hne h.1
      rw [Set.indicator_of_mem h,marker,ite_eq_left hh]
      exact le_rfl
    rw [Set.indicator_of_notMem h]
    exact bot_le
  refine (mul_le_mul' le_rfl ((sum_le_sum fun σ _ => hmarker σ).trans
    (symmetric_bound (by omega) (unread p) E))).trans_eq ?_
  rw [mul_left_comm v,←mul_assoc v,hv,one_mul,hp]

theorem common_lower (k e : ℕ) (hr : 1 ≤ r) (hn : Fintype.card I = r+m+1)
    (hs : 2*(ε*m)+ε < 1) (realOnly : Prop) :
    pairRate I * missCount I k e ≤ Game.value (Mixed.game I k e r ε True realOnly) := by
  apply le_iInf
  intro μ
  rw [←mul_one (missCount I k e : ℝ≥0∞)]
  refine Mixed.spread (by omega) (μ : Measure (Mixed.Plays I k e r ε True)) ?_
  intro E
  rw [mul_one]
  refine le_trans (measure_mono ?_) (Mixed.pair_cost_le (realOnly := realOnly) μ E
    (z:=1) (by simp) (by simp))
  intro x hx
  exact ⟨Mixed.miss_hidden hx _,incompatible (edge_ne E) hr hn x.2.property.1.1
    (x.2.property.2 trivial) hs norm_one⟩

theorem complex_lower (k e : ℕ) (hr : 1 ≤ r) (hn : Fintype.card I = r+m+1)
    (hε : 0 ≤ ε) (hs : 2*(ε*m)+ε ≤ 1 ∨ m=0) :
    pairRate I * missCount I k e ≤ Game.value (Mixed.game I k e r ε True False) := by
  apply le_iInf
  intro μ
  let ν : Measure (Mixed.Plays I k e r ε True) := μ
  have hν : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (μ : Measure (Mixed.Plays I k e r ε True)))
  rw [←mul_one (missCount I k e : ℝ≥0∞)]
  refine Mixed.spread (by omega) ν ?_
  intro E
  have hh (x : Mixed.Plays I k e r ε True) (hx : x ∈ Mixed.missed E) (u : Arc.Θ)
      (hu : (x,u) ∉ Mixed.angular E) :
      x.2.val ∈ Game.win (pair (left E) (right E) (Arc.phase u)) r ε :=
    Classical.byContradiction fun h => hu ⟨hx,h⟩
  have havg := Arc.average ν (Mixed.missed E) (Mixed.missed_open E).measurableSet
    (Mixed.angular E) (Mixed.angular_open E).measurableSet (le_refl 0) zero_lt_one
    (fun x hx u hu v hv => by
      rw [unique_phase (edge_ne E) hr hn x.2.property.1.1 (x.2.property.2 trivial) hε hs
        (Arc.norm_phase u) (Arc.norm_phase v) (hh x hx u hu) (hh x hx v hv),sub_self,norm_zero])
  rw [show Arc.portion 0 = 0 from by simp [Arc.portion,Arc.width],tsub_zero] at havg
  refine havg.trans (iSup_le fun u => ?_)
  refine le_trans ?_ (Mixed.pair_cost_le (realOnly := False) μ E (Arc.norm_phase u).le (by simp))
  apply measure_mono
  intro x hx
  exact ⟨Mixed.miss_hidden hx.1 _,hx.2⟩

/-- For the rank gap g = m + 1 the threshold is 1/(2m + 1).
The formula holds for all legal budgets, even at zero observations
or full observation. -/
theorem common_exact (k e : ℕ) (hr : 1 ≤ r) (hn : Fintype.card I = r+m+1)
    (hε : 0 ≤ ε) (hρ : ρ ≤ 1) (hs : ε < 1 / (2*(m : ℝ)+1)) (realOnly total : Prop) :
    IsLeast (Mixed.bounds I k e r ε True realOnly total ρ)
      (ρ * (pairRate I * missCount I k e)) := by
  have hs' := (lt_div_iff₀ (by positivity : 0 < 2*(m : ℝ)+1)).mp hs
  rw [←le_antisymm (baseline k e hr hn hε realOnly)
    (common_lower k e hr hn (by linarith) realOnly)]
  exact Mixed.least k e hr hn hε hρ True realOnly total

/-- Complex inputs include the critical tolerance. With rank gap one,
the equality holds at every nonnegative finite tolerance. -/
theorem complex_exact (k e : ℕ) (hr : 1 ≤ r) (hn : Fintype.card I = r+m+1)
    (hε : 0 ≤ ε) (hρ : ρ ≤ 1) (hs : ε ≤ 1 / (2*(m : ℝ)+1) ∨ m=0) (total : Prop) :
    IsLeast (Mixed.bounds I k e r ε True False total ρ)
      (ρ * (pairRate I * missCount I k e)) := by
  have hs' : 2*(ε*m)+ε ≤ 1 ∨ m=0 := hs.imp_left (fun h => by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(m : ℝ)+1)).mp h
    linarith)
  rw [←le_antisymm (baseline k e hr hn hε False) (complex_lower k e hr hn hε hs')]
  exact Mixed.least k e hr hn hε hρ True False total

end P10.Window
