module

public import P10.TwoBlock

@[expose] public section

/-! Rank and trace norm of the orbit of guessed outputs. The residual
is a sum of an isolated-coordinate projector and a two-dimensional
difference. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {T : Finset I}
    {J : Matrix I Pair ℂ} {r q : ℕ} {s t b : ℝ} {z u : ℂ}

def guess (J : Matrix I Pair ℂ) (T : Finset I) (s : ℝ) (u : ℂ) :=
  combine J T (s • ray u)

def answer (i j : I) (T : Finset I) (s : ℝ) (u : ℂ) := level I • guess (plane i j) T s u

theorem guess_rank (hJ : Jᴴ*J=1) (hT : axes T * J=0) (s : ℝ) (hu : ‖u‖=1) :
    (guess J T s u).rank ≤ T.card+1 := by
  have hp := combine_proj hJ hT hu
  have he := combine_mul hJ hT (ray u) (s • ray u)
  rw [Matrix.mul_smul,ray_idem hu] at he
  have h := Matrix.rank_mul_le_left (combine J T (ray u)) (combine J T (s • ray u))
  rw [he] at h
  exact h.trans hp.rk

theorem answer_rank (hij : i ≠ j) (hi : i ∉ T) (hj : j ∉ T) (hr : T.card+1=r)
    (s : ℝ) (hu : ‖u‖=1) : (answer i j T s u).rank ≤ r :=
  (rank_smul _ _).trans ((guess_rank (plane_iso hij) (axes_zero hi hj) s hu).trans_eq hr)

theorem answer_psd (i j : I) (T : Finset I) (hs : 0 ≤ s) (hu : ‖u‖ = 1) :
    (answer i j T s u).PosSemidef := by
  have hp := proj_psd _ (ray_herm _) (ray_idem hu)
  have ha := proj_psd _ (axes_herm T) (axes_idem T)
  exact (ha.add ((hp.smul hs).mul_mul_conjTranspose_same (plane i j))).smul
    (show 0 ≤ level I by unfold level; positivity)

theorem outside_norm (hJ : Jᴴ*J=1) (hT : axes T * J=0)
    (hr : T.card+1=r) (hn : Fintype.card I=r+q+1) :
    traceNorm (1-combine J T 1) = (q : ℝ) := by
  have he := combine_mul hJ hT 1 1
  rw [Matrix.one_mul] at he
  obtain ⟨hh,hp⟩ := comp_proj _ (combine_herm _ _ (by rw [IsHermitian,conjTranspose_one])) he
  rw [norm_psd _ (proj_psd _ hh hp),Matrix.trace_sub,Complex.sub_re,trace_I,
    combine_trace hJ,trace_I,hn,←hr]
  norm_num [Pair]
  ring

theorem guess_loss (hJ : Jᴴ*J=1) (hT : axes T * J=0) (hr : T.card+1=r)
    (hn : Fintype.card I=r+q+1) (ha : |1-s/2| ≤ b) (hz : ‖z-(s/2) • u‖ ≤ b) :
    traceNorm (raw J z-guess J T s u) ≤ (q : ℝ) + 2*b := by
  let M := (1-s/2) • (1 : Block) + swing (z-(s/2) • u)
  have he : M = (1 : Block) + swing z - s • ray u := by
    rw [show M = (1-s/2) • (1 : Block) + swing (z-(s/2) • u) from rfl,ray,smul_smul,
      ←div_eq_mul_inv,smul_add,swing_sub,swing_smul,sub_smul,one_smul]
    abel
  have he' : raw J z - guess J T s u = 1-combine J T 1 + J*M*Jᴴ := by
    unfold raw guess combine
    rw [he,Matrix.mul_sub,Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul]
    abel
  rw [he']
  exact (Game.trace_add _ _).trans
    (add_le_add (outside_norm hJ hT hr hn).le (block_norm hJ ha hz))

theorem segment_loss (A B C : Matrix I I ℂ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    traceNorm (((1-t) • A + t • B) - C) ≤
      (1-t)*traceNorm (A-C) + t*traceNorm (B-C) := by
  have he : ((1-t) • A + t • B)-C = (1-t) • (A-C) + t • (B-C) := by
    rw [smul_sub,smul_sub,sub_smul (1:ℝ) t C,one_smul]
    abel
  rw [he]
  refine (Game.trace_add _ _).trans_eq ?_
  rw [trace_smul (sub_nonneg.mpr ht'),trace_smul ht]

omit [Fintype I] in
theorem raw_segment (J : Matrix I Pair ℂ) (z : ℂ) (t : ℝ) :
    raw J (t • z) = (1-t) • raw J 0 + t • raw J z := by
  rw [raw,raw,raw,swing_zero,Matrix.mul_zero,Matrix.zero_mul,add_zero,swing_smul,
    Matrix.mul_smul,Matrix.smul_mul,smul_add,←add_assoc,←add_smul,sub_add_cancel,one_smul]

end P10.Two
#print axioms P10.Two.answer_rank
#print axioms P10.Two.guess_loss
#print axioms P10.Two.segment_loss
