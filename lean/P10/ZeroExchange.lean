module

public import P10.ZeroUpper

@[expose] public section

/-! Removing an endpoint annihilated by a candidate projector. The
one-coordinate exchange works even if every diagonal entry ties and
also if T is the full index set. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge
open scoped ComplexOrder
namespace P10.Zero

variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : I → ℝ} {T : Finset I} {c : ℝ} {Q : Matrix I I ℂ}

theorem best_outsider (h : Top d T c) :
    ∃ L : Finset I, Disjoint T L ∧ L.card ≤ 1 ∧ gamma d L ≤ c ∧
      ∀ i ∉ T, d i ≤ gamma d L := by
  by_cases hn : (univ \ T).Nonempty
  · obtain ⟨j,hj,hm⟩ := exists_max_image _ d hn
    have hj' := (mem_sdiff.mp hj).2
    refine ⟨{j},by simp [hj'],by simp,?_,?_⟩
    · simpa [gamma] using h.outside j hj'
    · intro i hi
      simpa [gamma] using hm i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
  · refine ⟨∅,by simp,by simp,by simpa [gamma] using h.c_nn,?_⟩
    intro i hi
    exact False.elim (hn ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩)

theorem erased_capture (h : Top d T c) (hq : Proj T.card Q) {j : I}
    (hj : j ∈ T) (hz : Q j j = 0) {u : ℝ} (hu : 0 ≤ u) (huc : u ≤ c)
    (hmax : ∀ i ∉ T, d i ≤ u) :
    (Q*diagR d).trace.re ≤ gamma d (T.erase j) + u := by
  have hcard : ((T.erase j).card : ℝ) + 1 = T.card := by
    exact_mod_cast card_erase_add_one hj
  have htr : (∑ i, (Q i i).re) ≤ T.card := by
    have ht := Capture.trace_rank Q hq.idem
    rw [Matrix.trace,Complex.re_sum] at ht
    exact ht.le.trans (Nat.cast_le.mpr hq.rk)
  rw [trace_diag,Capture.diagMass]
  calc
    _ ≤ ∑ i, (u*(Q i i).re + if i ∈ T.erase j then d i-u else 0) := by
      refine sum_le_sum fun i _ => ?_
      have hi := Capture.qinterval Q hq.herm hq.idem i
      by_cases he : i = j
      · subst i
        simp [hz]
      by_cases ht : i ∈ T
      · rw [ite_eq_left (mem_erase.mpr ⟨he,ht⟩)]
        nlinarith [mul_nonneg (sub_nonneg.mpr (huc.trans (h.inside i ht))) (sub_nonneg.mpr hi.2)]
      · rw [ite_eq_right (by simp [ht]),add_zero]
        exact mul_le_mul_of_nonneg_right (hmax i ht) hi.1
    _ = u*(∑ i,(Q i i).re) + gamma d (T.erase j) - ((T.erase j).card:ℝ)*u := by
      rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,gamma]
      simp [sum_sub_distrib]
      ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left htr hu,congrArg (fun v : ℝ => v*u) hcard]

theorem avoiding_coordinates (h : Top d T c) (hq : Proj T.card Q)
    {i j : I} (hi : i ∈ T) (hne : i ≠ j) (hz : Q j j = 0) :
    ∃ S : Finset I, i ∉ S ∧ j ∉ S ∧ S.card+1 ≤ T.card ∧
      (Q*diagR d).trace.re ≤ gamma d S + d i := by
  have hx : ∃ R : Finset I, i ∈ R ∧ j ∉ R ∧ R.card ≤ T.card ∧
      (Q*diagR d).trace.re ≤ gamma d R := by
    by_cases hj : j ∈ T
    · obtain ⟨L,hd,hl,hc,hu⟩ := best_outsider h
      have hd' : Disjoint (T.erase j) L := hd.mono_left (erase_subset _ _)
      have hj' : j ∉ L := disjoint_left.mp hd hj
      refine ⟨T.erase j ∪ L,mem_union.mpr (.inl (mem_erase.mpr ⟨hne,hi⟩)),by simp [hj'],?_,?_⟩
      · rw [card_union_of_disjoint hd']
        have hc' := card_erase_add_one hj
        omega
      · rw [gamma,sum_union hd']
        exact erased_capture h hq hj hz (sum_nonneg fun i _ => h.nn i) hc hu
    · exact ⟨T,hi,hj,le_rfl,ref_upper h hq⟩
  obtain ⟨R,hi,hj,hc,hh⟩ := hx
  exact ⟨R.erase i,notMem_erase _ _,fun h => hj (mem_of_mem_erase h),
    (card_erase_add_one hi).le.trans hc,by rw [gamma,sum_erase_add _ _ hi]; exact hh⟩

end P10.Zero
#print axioms P10.Zero.avoiding_coordinates
