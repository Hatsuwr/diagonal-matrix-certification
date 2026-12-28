module

public import P10.ArcIrrational
public import P10.ArcGrid
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-!
An irrational coverage constraint rules out a point mass. Fixing a point in
advance lets us place a finite phase grid adversely for just that one point.
No measurable assignment of arc centers is needed.
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal

namespace P10.Arc

variable {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} {M : Set X} {x : X} {n m : ℕ}

private theorem finite_deficit (H : Fin n → Set X)
    (hM : MeasurableSet M) (hx : x ∈ M)
    (hH : ∀ i, MeasurableSet (H i)) (hsub : ∀ i, H i ⊆ M)
    (hall : ∀ y ∈ M, (univ.filter fun i => y ∈ H i).card ≤ m)
    (hless : (univ.filter fun i => x ∈ H i).card < m) :
    μ {x} + ∑ i, μ (H i) ≤ (m : ℝ≥0∞) * μ M := by
  let f := fun (i : Fin n) => (H i).indicator (1 : X → ℝ≥0∞)
  have hf (i) (_ : i ∈ (univ : Finset (Fin n))) : Measurable (f i) :=
    measurable_const.indicator (hH i)
  have bound : ∀ y, ({x} : Set X).indicator (1 : X → ℝ≥0∞) y +
      ∑ i, f i y ≤ M.indicator (fun _ => (m : ℝ≥0∞)) y := by
    intro y
    by_cases hy : y ∈ M
    · rw [Set.indicator_of_mem hy]
      have hs : (∑ i, f i y) = ((univ.filter fun i => y ∈ H i).card : ℝ≥0∞) := by
        simp only [f,Set.indicator_apply,Pi.one_apply,Finset.sum_boole]
      rw [hs]
      by_cases hxy : y = x
      · subst y
        rw [Set.indicator_of_mem (Set.mem_singleton x),Pi.one_apply,add_comm]
        exact_mod_cast Nat.succ_le_of_lt hless
      · rw [Set.indicator_of_notMem (show y ∉ ({x} : Set X) from hxy),zero_add]
        exact_mod_cast hall y hy
    · have hno (i : Fin n) : y ∉ H i := fun h => hy (hsub i h)
      have hne : y ∉ ({x} : Set X) := fun h => hy ((Set.mem_singleton_iff.mp h).symm ▸ hx)
      simp [Set.indicator_of_notMem,hne,f,hno,hy]
  have hi := lintegral_mono (μ := μ) (f := fun y =>
    ({x} : Set X).indicator (1 : X → ℝ≥0∞) y + ∑ i, f i y)
    (g := M.indicator (fun _ => (m : ℝ≥0∞))) bound
  have hmeas : Measurable (({x} : Set X).indicator (1 : X → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_singleton x)
  rw [lintegral_add_left hmeas (fun y => ∑ i, f i y),
    lintegral_indicator_one (measurableSet_singleton x),lintegral_finsetSum univ hf,
    lintegral_indicator_const hM] at hi
  have he (i : Fin n) : ∫⁻ y, f i y ∂μ = μ (H i) := lintegral_indicator_one (hH i)
  simpa only [he] using hi

/-- Lower coverage at every phase and sufficiently short closed covering arcs
exclude all point masses among the actions in M when the arc fraction is irrational. -/
theorem null_of_irrational_cover [IsProbabilityMeasure μ] {a : ℝ}
    (ha : 0 ≤ a) (hi : Irrational (a/π)) (hM : MeasurableSet M)
    (H : Θ → Set X) (hH : ∀ u, MeasurableSet (H u))
    (hsub : ∀ u, H u ⊆ M)
    (hcap : ∀ y ∈ M, ∃ v : Θ, {u | y ∈ H u} ⊆ Metric.closedBall v a)
    (hlower : ∀ u, μ M * ENNReal.ofReal (a/π) ≤ μ (H u)) (hx : x ∈ M) :
    μ {x} = 0 := by
  by_contra hw
  have hw' : 0 < μ.real {x} :=
    ENNReal.toReal_pos hw (measure_ne_top μ _)
  have hp : 0 ≤ a/π := div_nonneg ha pi_pos.le
  obtain ⟨n,m,hn,hm,hgap⟩ := from_above hp hi hw'
  obtain ⟨v,hv⟩ := hcap x hx
  obtain ⟨s,hs⟩ := count_less ha hn hm v
  let B := fun i => H (grid n s i)
  have hbound (y : X) (z : Θ) (hz : {u | y ∈ H u} ⊆ Metric.closedBall z a) :
      (univ.filter fun i => y ∈ B i).card ≤ (hits n s z a).card := by
    apply card_le_card
    intro j hj
    exact (hit_iff s z a j).mpr (hz (mem_filter.mp hj).2)
  have h := finite_deficit (μ := μ) (m := m) B hM hx
    (fun i => hH _) (fun i => hsub _) (by
      intro y hy
      obtain ⟨z,hz⟩ := hcap y hy
      exact (hbound y z hz).trans (count_all hn hm s z)) ((hbound x v hv).trans_lt hs)
  have h' : μ {x} + ∑ _ : Fin n, μ M * ENNReal.ofReal (a/π) ≤ (m : ℝ≥0∞) * μ M :=
    le_trans (add_le_add le_rfl (sum_le_sum fun i _ => hlower (grid n s i))) h
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h'
  have hh := ENNReal.toReal_mono (by finiteness) h'
  rw [ENNReal.toReal_add (measure_ne_top μ _) (by finiteness)] at hh
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hp] at hh
  have hle : μ.real M ≤ 1 := measureReal_le_one
  have hmul := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hm.le)
  unfold Measure.real at hmul hgap
  linarith only [hh,hmul,hgap]

end P10.Arc

#print axioms P10.Arc.null_of_irrational_cover
