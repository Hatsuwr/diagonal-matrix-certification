module

public import P10.TwoRay

@[expose] public section

/-! The rank tail on a pair interpolant is affine in its amplitude.
This also fixes the scale in the phase-diameter conclusion. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {T : Finset I}
    {J : Matrix I Pair ℂ} {r q : ℕ}

theorem psd_trace_mul {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  obtain ⟨S,hS,hSS⟩ := root_psd B hb
  have h := psd_trace _ (ha.conjTranspose_mul_mul_same S)
  rwa [hS,Matrix.trace_mul_cycle,hSS,Matrix.trace_mul_comm] at h

theorem one_gain {Q : Matrix I I ℂ} (hQ : Proj r Q) (hJ : Jᴴ*J=1)
    {u : ℂ} (hu : ‖u‖=1) : (Jᴴ*Q*J*swing u).trace.re ≤ 1 := by
  have hX := (proj_psd _ hQ.herm hQ.idem).conjTranspose_mul_mul_same J
  obtain ⟨hh,hp⟩ := comp_proj Q hQ.herm hQ.idem
  have hY := (proj_psd _ hh hp).conjTranspose_mul_mul_same J
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hJ] at hY
  have hm := psd_trace_mul hX (swing_compl hu.le)
  have hp' := psd_trace_mul hY (swing_psd hu.le)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re] at hm
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.trace_sub,
    Matrix.trace_add,Matrix.trace_add,swing_trace,add_zero,Complex.sub_re,trace_I,
    Complex.add_re] at hp'
  norm_num [Pair] at hp'
  linarith

theorem gain_bound {Q : Matrix I I ℂ} (hQ : Proj r Q) (hJ : Jᴴ*J=1) (z : ℂ) :
    (Q * raw J z).trace.re ≤ (r : ℝ) + ‖z‖ := by
  obtain ⟨u,hu,he⟩ := unit_factor z
  rw [raw_test,Complex.add_re,Capture.trace_rank Q hQ.idem]
  apply add_le_add (Nat.cast_le.mpr hQ.rk)
  conv_lhs => rw [he,swing_smul,Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (one_gain hQ hJ hu)

theorem gain_sharp (hJ : Jᴴ*J=1) (hT : axes T * J = 0) (hr : T.card+1=r) (z : ℂ) :
    ∃ Q : Matrix I I ℂ, Proj r Q ∧
      (Q * raw J z).trace.re = (r : ℝ) + ‖z‖ := by
  obtain ⟨u,hu,he⟩ := unit_factor z
  let Q := combine J T (ray u)
  have hq : Proj r Q := by rw [←hr]; exact combine_proj hJ hT hu
  have hq' : Jᴴ*Q*J = ray u := by
    rw [Matrix.mul_assoc,combine_plane hJ hT,←Matrix.mul_assoc,hJ,Matrix.one_mul]
  refine ⟨Q,hq,?_⟩
  rw [raw_test,Complex.add_re,combine_trace hJ,ray_trace,hq',←hr,Nat.cast_add,Nat.cast_one]
  conv_lhs => rw [he,swing_smul,Matrix.mul_smul,ray_score hu,Matrix.trace_smul,
    Complex.smul_re,smul_eq_mul,ray_trace,mul_one]

theorem scaled_tail (hJ : Jᴴ*J=1) (hT : axes T * J = 0) (hr : T.card+1=r)
    {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    conventionalRankTail r (a • raw J z) =
      a * ((Fintype.card I : ℝ) - r - ‖z‖) := by
  let A := a • raw J z
  have hA : A.PosSemidef := (raw_pos hJ hz).smul ha
  have htr : A.trace.re = a * Fintype.card I := by
    rw [show A=a • raw J z from rfl,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,raw_trace hJ]
  have ht (Q : Matrix I I ℂ) : (Q*A).trace.re = a * (Q*raw J z).trace.re := by
    rw [show A=a • raw J z from rfl,Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul]
  have he : a * ((Fintype.card I : ℝ) - r - ‖z‖) = A.trace.re - a * ((r : ℝ)+‖z‖) :=
    by rw [htr]; ring
  rw [he]
  apply le_antisymm
  · obtain ⟨Q,hq,hg⟩ := gain_sharp hJ hT hr z
    have hu := upper_by_projector A Q hA hq
    rwa [ht,hg] at hu
  · rw [capture_test A hA]
    intro Q hq
    rw [ht]
    exact mul_le_mul_of_nonneg_left (gain_bound hq hJ z) ha

theorem outside_exists (hij : i ≠ j) (hr : 1 ≤ r) (hn : Fintype.card I = r+q+1) :
    ∃ T : Finset I, i ∉ T ∧ j ∉ T ∧ T.card+1=r := by
  have hh : r-1 ≤ ({i,j}ᶜ : Finset I).card := by
    rw [card_compl,card_pair hij,hn]
    omega
  obtain ⟨T,hs,ht⟩ := exists_subset_card_eq hh
  exact ⟨T,fun h => (mem_compl.mp (hs h)) (by simp),
    fun h => (mem_compl.mp (hs h)) (by simp),by omega⟩

theorem pair_tail (hij : i ≠ j) (hr : 1 ≤ r) (hn : Fintype.card I = r+q+1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    conventionalRankTail r (pair i j z) = level I * ((q : ℝ)+1-‖z‖) := by
  obtain ⟨T,hi,hj,ht⟩ := outside_exists hij hr hn
  rw [pair,scaled_tail (plane_iso hij) (axes_zero hi hj) ht (level_pos hij).le hz]
  rw [hn]
  push_cast
  ring

end P10.Two
#print axioms P10.Two.gain_sharp
#print axioms P10.Two.pair_tail
