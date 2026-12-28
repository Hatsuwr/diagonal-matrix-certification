module

public import P10.TwoExact

@[expose] public section

/-! At and above the tolerance saturation threshold a single fixed
schedule and a verified diagonal output give zero risk. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two
open MeasureTheory UpperUnreadMatrix P10.Global
open scoped ENNReal
set_option maxHeartbeats 550000

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {T : Finset I}
    {r q : ℕ} {ε : ℝ} {ρ : ℝ≥0∞}

theorem axes_rank (T : Finset I) : (level I • axes T).rank ≤ T.card := by
  have ht := Capture.trace_rank _ (axes_idem T)
  rw [axes_trace] at ht
  exact (rank_smul _ _).trans (Nat.cast_le (α := ℝ) |>.mp ht.ge)

theorem verified_loss (hij : i ≠ j) (hi : i ∉ T) (hj : j ∉ T)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    traceNorm (raw (plane i j) z - axes T) = (Fintype.card I : ℝ) - T.card := by
  have hJ := plane_iso hij
  have he := combine_mul hJ (axes_zero hi hj) 1 1
  rw [Matrix.one_mul] at he
  obtain ⟨hh,hp⟩ := comp_proj _ (combine_herm _ _ (by rw [IsHermitian,conjTranspose_one])) he
  have h := (proj_psd _ hh hp).add ((swing_psd hz).mul_mul_conjTranspose_same (plane i j))
  have hres : (raw (plane i j) z-axes T).PosSemidef := by
    convert h using 1
    unfold raw combine
    rw [Matrix.mul_add,Matrix.add_mul]
    abel
  rw [norm_psd _ hres,Matrix.trace_sub,Complex.sub_re,raw_trace hJ,axes_trace]

theorem verified_win (hij : i ≠ j) (hi : i ∉ T) (hj : j ∉ T) (ht : T.card=r)
    (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε) (hE : 1 ≤ ε*q)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    level I • axes T ∈ Game.win (pair i j z) r ε := by
  change traceNorm _ ≤ _
  rw [pair_tail hij hr hn hz,pair,←smul_sub,trace_smul (level_pos hij).le,
    verified_loss hij hi hj hz,mul_left_comm (1+ε)]
  apply mul_le_mul_of_nonneg_left _ (level_pos hij).le
  rw [ht,hn]
  push_cast
  nlinarith

theorem verified_value (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (hE : 1 ≤ ε*q) (correct realOnly : Prop) :
    Game.value (game I r ε correct realOnly) = 0 := by
  have hq : q ≠ 0 := by intro h; norm_num [h] at hE
  obtain ⟨E⟩ := edge_nonempty (I:=I) (by omega)
  have hc : r ≤ E.valᶜ.card := by rw [card_compl,edge_size,hn]; omega
  obtain ⟨T,hs,ht⟩ := exists_subset_card_eq hc
  have hi : left E ∉ T := fun h => (mem_compl.mp (hs h)) (by rw [edge_eq]; simp)
  have hj : right E ∉ T := fun h => (mem_compl.mp (hs h)) (by rw [edge_eq]; simp)
  have hw := verified_win (edge_ne E) hi hj ht hr hn hε hE (z := 0) (by simp)
  have hb := Game.win_bounded (pair_norm (edge_ne E) (z := 0) (by simp)).le hε hw
  rw [pair_zero] at hw
  let a : Plays I r ε correct :=
    (⟨mask E⟩,⟨level I • axes T,⟨(axes_rank T).trans_eq ht,hb⟩,fun _ => hw⟩)
  let μ : ProbabilityMeasure (Plays I r ε correct) := ⟨Measure.dirac a,inferInstance⟩
  refine le_antisymm (iInf_le_of_le μ (iSup_le fun A => ?_)) bot_le
  have ha : a ∉ Game.bad A.val := by
    intro hh
    obtain ⟨z,hz,_,he⟩ := completion A.property.1 (E := E) hh.1
    apply hh.2
    rw [he]
    exact verified_win (edge_ne E) hi hj ht hr hn hε hE hz
  change Measure.dirac a (Game.bad A.val) ≤ 0
  rw [Measure.dirac_apply' _ (Game.bad_open A.val).measurableSet,Set.indicator_of_notMem ha]

theorem verified_exact (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε)
    (hρ : ρ ≤ 1) (hE : 1 ≤ ε*q) (correct realOnly total : Prop) :
    IsLeast (bounds I r ε correct realOnly total ρ) 0 := by
  have h := least hr hn hε hρ correct realOnly total
  rwa [verified_value hr hn hε hE,mul_zero] at h

end P10.Two
#print axioms P10.Two.verified_loss
#print axioms P10.Two.verified_exact
