module

public import P10.TwoSmall
public import P10.TwoClipAngle

@[expose] public section

/-! Joint trace obstruction for the uniform reference and a second
matrix of the same real trace. At the complex boundary a feasible answer
can capture at most one unit phase per pair. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero P10.Two
open scoped Classical ComplexOrder
namespace P10.Window

set_option maxHeartbeats 650000
variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {r m : ℕ}
    {B : Matrix I I ℂ} {ε : ℝ}

/-- The reflection on the orthogonal complement of the range of B
works for arbitrary complex B. The alternative A needs only the real
trace condition. -/
theorem joint_trace (A : Matrix I I ℂ) (hA : A.trace.re = Fintype.card I)
    (hb : B.rank ≤ r) :
    2 * ((Fintype.card I : ℝ) - r) ≤ traceNorm (1 - B) + traceNorm (A - B) := by
  obtain ⟨Q,hQ,hB⟩ := range_exists B hb
  have hpos := proj_psd Q hQ.herm hQ.idem
  obtain ⟨hh,hp⟩ := comp_proj Q hQ.herm hQ.idem
  have hc := proj_psd _ hh hp
  have h₁ := Two.dual (1 - (Q + Q)) (1-B)
    (by rw [sub_sub_cancel]; exact hpos.add hpos)
    (by convert hc.add hc using 1; abel)
  have h₂ := Two.dual 1 (A-B) (by rw [sub_self]; exact PosSemidef.zero)
    (PosSemidef.one.add PosSemidef.one)
  simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,Matrix.mul_sub,
    Matrix.mul_one,hB,Matrix.trace_sub,Matrix.trace_add,Complex.sub_re,Complex.add_re,
    trace_I,Capture.trace_rank Q hQ.idem,hA] at h₁ h₂
  linarith [Nat.cast_le (α := ℝ) |>.mpr hQ.rk]

/-- Trace-one normalization of the obstruction, with no assumption
on the amplitude of the alternative entry. -/
theorem pair_obstruction (hij : i ≠ j) (hn : Fintype.card I = r + m + 1)
    (hb : B.rank ≤ r) (z : ℂ) :
    level I * (2 * ((m : ℝ) + 1)) ≤
      traceNorm (diagR (uniform I) - B) + traceNorm (pair i j z - B) := by
  have hl := level_pos hij
  have h := joint_trace _ (raw_trace (plane_iso hij) z)
    ((rank_smul (level I)⁻¹ B).trans hb)
  have hc : (Fintype.card I : ℝ) - r = m + 1 := by rw [hn]; push_cast; ring
  rw [hc] at h
  have hh := mul_le_mul_of_nonneg_left h hl.le
  rw [mul_add _ (traceNorm _) _,←Two.trace_smul hl.le,←Two.trace_smul hl.le,smul_sub,smul_sub,smul_smul,
    mul_inv_cancel₀ hl.ne',one_smul,←pair] at hh
  have hzero : level I • (1 : Matrix I I ℂ) = diagR (uniform I) := by
    rw [←pair_zero i j]; simp [pair,raw,swing_zero]
  rwa [hzero] at hh

theorem incompatible (hij : i ≠ j) (hr : 1 ≤ r) (hn : Fintype.card I = r + m + 1)
    (hb : B.rank ≤ r) (hwin : B ∈ Game.win (diagR (uniform I)) r ε)
    (hs : 2*(ε*m)+ε < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    B ∉ Game.win (pair i j z) r ε := by
  intro hw
  have h := (pair_obstruction hij hn hb z).trans (add_le_add hwin hw)
  rw [←pair_zero i j,pair_tail hij hr hn (by simp),pair_tail hij hr hn hz.le,
    norm_zero,hz] at h
  have hp := mul_lt_mul_of_pos_left hs (level_pos hij)
  linarith

theorem unique_phase (hij : i ≠ j) (hr : 1 ≤ r) (hn : Fintype.card I = r + m + 1)
    (hb : B.rank ≤ r) (hwin : B ∈ Game.win (diagR (uniform I)) r ε)
    (hε : 0 ≤ ε) (hs : 2*(ε*m)+ε ≤ 1 ∨ m = 0)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hz' : B ∈ Game.win (pair i j z) r ε) (hw' : B ∈ Game.win (pair i j w) r ε) :
    z = w := by
  rcases hs with hs|rfl
  · rcases hs.eq_or_lt with hs|hs
    · have hE : 0 ≤ ε*m := by positivity
      have hE' : ε*m < 1 := by linarith
      have hs' : limit (ε*m) ε = 2 - ε*m := by unfold limit; linarith
      have hc : limit (ε*m) ε ≤ Real.sqrt (4-(ε*m)^2) := by
        rw [hs']; apply Real.le_sqrt_of_sq_le; nlinarith
      have he : cutoff (ε*m) (limit (ε*m) ε) = 1 := by
        rw [hs',cutoff,div_eq_iff (by linarith : 4*(2-ε*m) ≠ 0)]
        ring
      obtain ⟨u,hu,ha⟩ := phase_cap hij hr hn hε hE' hs.ge hc hb hwin
      rw [he] at ha
      have hj (v : ℂ) (hv : ‖v‖ = 1) (hv' : B ∈ Game.win (pair i j v) r ε) :
          v = u := by
        have hh := chord_sq hv hu 2
        rw [show (2:ℝ)/2=1 from by norm_num,one_smul] at hh
        apply sub_eq_zero.mp
        apply norm_eq_zero.mp
        nlinarith [ha v hv hv', norm_nonneg (v-u)]
      exact (hj z hz hz').trans (hj w hw hw').symm
    · exact (incompatible hij hr hn hb hwin hs hz hz').elim
  · have h := Two.diameter (q:=0) (ε:=ε) hij hr hn (by simp) hb hz hw hz' hw'
    simpa [sub_eq_zero] using h

end P10.Window
