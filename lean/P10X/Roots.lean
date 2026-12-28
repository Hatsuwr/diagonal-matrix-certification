module

public import P10.ArcGrid
public import P10.ArcCos

@[expose] public section

/-! A rational phase fraction allows a uniform finite grid. The complement of
a closed success arc is an open arc. On the finite grid we may cover the
complementary hits by a strictly smaller closed cap at the antipode. -/

noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal

namespace P10.Arc
set_option maxHeartbeats 400000

theorem complementary_count {n m : ℕ} {c : ℝ} {z : ℂ} (hn : 0 < n)
    (hc : 0 ≤ c) (hu : c ≤ 1) (hz : ‖z‖ = 1)
    (hm : (n:ℝ) * (1-arccos c/π) = (m:ℝ)) :
    (univ.filter fun i => ¬ c ≤ (z * star (phase (grid n 0 i))).re).card ≤ m := by
  let F := univ.filter fun i => ¬ c ≤ (z * star (phase (grid n 0 i))).re
  change F.card ≤ m
  rcases F.eq_empty_or_nonempty with he|he
  · rw [he,card_empty]
    exact Nat.zero_le _
  obtain ⟨v,hv⟩ := phase_onto (-z) (by simp [hz])
  obtain ⟨j,hj,hmax⟩ := exists_max_image F (fun i => dist v (grid n 0 i)) he
  have hfail : (z * star (phase (grid n 0 j))).re < c :=
    lt_of_not_ge (mem_filter.mp hj).2
  let b := dist v (grid n 0 j)
  have hb : b < π - arccos c := by
    by_contra! h
    have ht := cos_le_cos_of_nonneg_of_le_pi
      (sub_nonneg.mpr (arccos_le_pi c)) (dist_pi v (grid n 0 j)) h
    rw [cos_pi_sub,cos_arccos (by linarith) hu,← dot,hv,neg_mul,Complex.neg_re] at ht
    linarith
  have hcount : (n:ℝ) * (b/π) < (m:ℝ) := by
    rw [← hm]
    apply mul_lt_mul_of_pos_left _ (by exact_mod_cast hn)
    rw [div_lt_iff₀ pi_pos,sub_mul,one_mul,div_mul_cancel₀ _ pi_ne_zero]
    exact hb
  refine le_trans (card_le_card ?_) (count_all hn hcount 0 v)
  intro i hi
  rw [hit_iff,Metric.mem_closedBall,dist_comm]
  exact hmax i hi

def equalLaw (n : ℕ) : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count

theorem equalLaw_apply {n : ℕ} (F : Finset (Fin n)) :
    equalLaw n (F : Set (Fin n)) = (n : ℝ≥0∞)⁻¹ * F.card := by
  rw [equalLaw,smul_apply,smul_eq_mul,Measure.count_apply_finset]

instance equalLaw_prob (n : ℕ) [NeZero n] : IsProbabilityMeasure (equalLaw n) := by
  constructor
  simpa only [coe_univ,card_univ,Fintype.card_fin,
    ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne n : (n : ℝ≥0∞) ≠ 0) (by finiteness)]
    using equalLaw_apply (n:=n) univ

theorem grid_cost {n m : ℕ} {c : ℝ} {z : ℂ} (hn : 0 < n)
    (hc : 0 ≤ c) (hu : c ≤ 1) (hz : ‖z‖ = 1)
    (hm : (n:ℝ) * (1-arccos c/π) = (m:ℝ)) :
    equalLaw n {i | ¬ c ≤ (z * star (phase (grid n 0 i))).re} ≤
      1-ENNReal.ofReal (arccos c / π) := by
  let F := univ.filter fun i => ¬ c ≤ (z * star (phase (grid n 0 i))).re
  have he : {i | ¬ c ≤ (z * star (phase (grid n 0 i))).re} =
      (F : Set (Fin n)) := by simp [F]
  rw [he,equalLaw_apply]
  have hd : 0 < (n:ℝ) := by exact_mod_cast hn
  have he' : (m:ℝ)/(n:ℝ) = 1-arccos c/π := (div_eq_iff hd.ne').mpr
    (hm.symm.trans (mul_comm _ _))
  calc
    _ ≤ (n:ℝ≥0∞)⁻¹ * (m:ℝ≥0∞) :=
      mul_le_mul' le_rfl (by exact_mod_cast complementary_count hn hc hu hz hm)
    _ = _ := by
      rw [← ENNReal.div_eq_inv_mul,← ENNReal.ofReal_natCast m,
        ← ENNReal.ofReal_natCast n,← ENNReal.ofReal_div_of_pos hd,he',
        ENNReal.ofReal_sub _ (div_nonneg (arccos_nonneg _) pi_pos.le),ENNReal.ofReal_one]

theorem rational_period {γ : ℝ} (hu : γ ≤ 1) (hr : ∃ t : ℚ, (t:ℝ) = γ) :
    ∃ n m : ℕ, 0 < n ∧ (n:ℝ)*(1-γ) = (m:ℝ) := by
  obtain ⟨t,ht⟩ := hr
  let q : ℚ := 1-t
  have he : (q:ℝ) = 1-γ := by simp [q,ht]
  have hz : 0 ≤ q.num := Rat.num_nonneg.mpr
    ((Rat.cast_nonneg (K:=ℝ)).mp (he.symm ▸ sub_nonneg.mpr hu))
  refine ⟨q.den,q.num.toNat,q.den_pos,?_⟩
  have hnum : (q.num.toNat:ℝ) = (q.num:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
  rw [hnum,← he,Rat.cast_def,mul_div_cancel₀ _ (by exact_mod_cast q.den_pos.ne')]

end P10.Arc
#print axioms P10.Arc.complementary_count
#print axioms P10.Arc.grid_cost
#print axioms P10.Arc.rational_period
