module

public import P10.TwoDiagram

@[expose] public section

/-! Equality for every omitted pair in an optimal complex policy,
and an explicit Borel success relation for the angular argument. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two
open MeasureTheory UpperUnreadMatrix P10.Global
open scoped ENNReal
set_option maxHeartbeats 550000

variable {I : Type} [Fintype I] [DecidableEq I] {r q : ℕ} {ε a : ℝ}
    {correct : Prop}

omit [DecidableEq I] in
theorem pairRate_finite (hn : 2 ≤ Fintype.card I) : pairRate I ≠ ⊤ := by
  have h : ((Fintype.card I).choose 2 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  exact ENNReal.inv_ne_top.mpr h

omit [DecidableEq I] in
theorem pairRate_pos (I : Type) [Fintype I] : 0 < pairRate I :=
  ENNReal.inv_pos.mpr (by finiteness)

theorem equal_pairs (hn : 2 ≤ Fintype.card I) (μ : Measure (Plays I r ε correct))
    [IsProbabilityMeasure μ] (h : ∀ E : Edge I, μ (missed E) ≤ pairRate I) :
    ∀ E : Edge I, μ (missed E) = pairRate I := by
  intro E
  refine (h E).eq_of_not_lt ?_
  intro he
  have ht := measureReal_iUnion_fintype_le (μ := μ) (fun E : Edge I => missed E)
  rw [covering hn,probReal_univ] at ht
  have hu : (∑ F : Edge I, μ.real (missed F)) < ∑ _ : Edge I, (pairRate I).toReal := by
    refine sum_lt_sum (fun F _ => ENNReal.toReal_mono (pairRate_finite hn) (h F))
      ⟨E,mem_univ E,?_⟩
    exact (ENNReal.toReal_lt_toReal (measure_ne_top μ _) (pairRate_finite hn)).mpr he
  have hc := congrArg ENNReal.toReal (pairRate_cancel hn)
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_one] at hc
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,hc] at hu
  exact hu.not_ge ht

def covered (E : Edge I) : Set (Plays I r ε correct × Arc.Θ) :=
  {x | x.1 ∈ missed E ∧ x.1.2.val ∈ Game.win
    (pair (left E) (right E) (Arc.phase x.2)) r ε}

theorem covered_measurable (E : Edge I) :
    MeasurableSet (covered E : Set (Plays I r ε correct × Arc.Θ)) := by
  have he : (covered E : Set (Plays I r ε correct × Arc.Θ)) =
      (Prod.fst ⁻¹' missed E) \ angular E := by
    ext x
    simp only [covered,angular,Set.mem_ofPred,Set.mem_sdiff,Set.mem_preimage]
    exact ⟨fun h => ⟨h.1, fun hh => hh.2 h.2⟩,
      fun h => ⟨h.1,Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩⟩⟩
  rw [he]
  exact ((missed_open E).preimage continuous_fst).measurableSet.diff
    (angular_open E).measurableSet

def OptimalLaw (μ : Measure (Plays I r ε correct)) (p : ℝ≥0∞) : Prop :=
  ∀ A ∈ inputs I False, μ (Game.bad A) ≤ pairRate I * (1-p)

theorem angular_bound {μ : Measure (Plays I r ε correct)} {p : ℝ≥0∞}
    (hμ : OptimalLaw μ p) (E : Edge I) (u : Arc.Θ) :
    μ {x | (x,u) ∈ angular E} ≤ pairRate I * (1-p) := by
  refine le_trans (measure_mono ?_) (hμ (pair (left E) (right E) (Arc.phase u))
    ⟨pair_input (edge_ne E) (Arc.norm_phase u).le,by simp⟩)
  intro x hx
  exact ⟨miss_hidden hx.1 _,hx.2⟩

structure Coverage (μ : Measure (Plays I r ε correct)) (E : Edge I) (a : ℝ) : Prop where
  mass : μ (missed E) = pairRate I
  measurable : MeasurableSet (covered E : Set (Plays I r ε correct × Arc.Θ))
  subset : ∀ x : Plays I r ε correct, ∀ u, (x,u) ∈ covered E → x ∈ missed E
  cap : ∀ x : Plays I r ε correct, x ∈ missed E →
    ∃ z : Arc.Θ, {u | (x,u) ∈ covered E} ⊆ Metric.closedBall z a
  lower : ∀ u : Arc.Θ, μ (missed E) * ENNReal.ofReal (a/Real.pi) ≤
    μ {x | (x,u) ∈ covered E}

theorem optimal_cover (hn : 2 ≤ Fintype.card I) {μ : Measure (Plays I r ε correct)}
    [IsProbabilityMeasure μ] (ha' : a < Real.pi)
    (hμ : OptimalLaw μ (ENNReal.ofReal (a/Real.pi)))
    (hc : ∀ E : Edge I, ∀ x : Plays I r ε correct, x ∈ missed E →
      ∃ z : Arc.Θ, {u | (x,u) ∈ covered E} ⊆ Metric.closedBall z a)
    (E : Edge I) : Coverage μ E a := by
  let p := ENNReal.ofReal (a/Real.pi)
  have hp : p < 1 := ENNReal.ofReal_lt_one.mpr ((div_lt_iff₀ Real.pi_pos).mpr
    (by simpa using ha'))
  have he : μ (missed E) = pairRate I := by
    refine equal_pairs hn μ ?_ E
    intro F
    have hcap : ∀ x ∈ (missed F : Set (Plays I r ε correct)),
        Arc.law {u | (x,u) ∉ angular F} ≤ p := by
      intro x hx
      obtain ⟨z,hz⟩ := hc F x hx
      have hsub : {u | (x,u) ∉ angular F} ⊆ Metric.closedBall z a := by
        intro u hu
        exact hz ⟨hx,Classical.byContradiction fun hh => hu ⟨hx,hh⟩⟩
      exact (measure_mono hsub).trans_eq (Arc.ball_mass z ha'.le)
    have hh := Arc.average_bound μ (missed F) (missed_open F).measurableSet
      (angular F) (angular_open F).measurableSet hcap
    exact (ENNReal.mul_le_mul_iff_left (tsub_pos_of_lt hp).ne' (by finiteness)).mp
      (hh.trans (iSup_le fun u => angular_bound hμ F u))
  refine ⟨he,covered_measurable E,fun _ _ h => h.1,hc E,?_⟩
  intro u
  have hsplit : (missed E : Set (Plays I r ε correct)) ⊆
      {x | (x,u) ∈ covered E} ∪ {x | (x,u) ∈ angular E} := by
    intro x hx
    exact (em (x.2.val ∈ Game.win (pair (left E) (right E) (Arc.phase u)) r ε)).elim
      (fun h => .inl ⟨hx,h⟩) (fun h => .inr ⟨hx,h⟩)
  have h := ((measure_mono (μ := μ) hsplit).trans (measure_union_le _ _)).trans
    (add_le_add le_rfl (angular_bound hμ E u))
  rw [←he] at h
  have hpart : μ (missed E) * p + μ (missed E) * (1-p) = μ (missed E) := by
    rw [←mul_add,add_tsub_cancel_of_le hp.le,mul_one]
  by_contra! hbad
  exact (ENNReal.add_lt_add_right (by finiteness : μ (missed E) * (1-p) ≠ ⊤) hbad).not_ge
    (hpart.le.trans h)

end P10.Two
#print axioms P10.Two.equal_pairs
#print axioms P10.Two.optimal_cover
