module

public import P10.TwoSlack
public import P10.TwoSwing

@[expose] public section

/-! Two-point trace-norm lower bound. No positivity, phase, or
Hermitian hypothesis is required on the arbitrary low-rank answer. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

variable {I : Type} [Fintype I] [DecidableEq I] {J : Matrix I Pair ℂ}

def raw (J : Matrix I Pair ℂ) (z : ℂ) := (1 : Matrix I I ℂ) + J*swing z*Jᴴ

theorem raw_test (J : Matrix I Pair ℂ) (M : Matrix I I ℂ) (z : ℂ) :
    (M*raw J z).trace = M.trace + (Jᴴ*M*J*swing z).trace := by
  rw [raw,Matrix.mul_add,Matrix.mul_one,Matrix.trace_add,←Matrix.mul_assoc,
    ←Matrix.mul_assoc,Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem common_score {B X : Matrix I I ℂ} {q b : ℝ} (hx : Balanced J B q b X)
    (z : ℂ) : (X*raw J z).trace.re = X.trace.re := by
  rw [raw_test,hx.pair,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,
    swing_trace,smul_zero,add_zero]

theorem difference_score {Y : Matrix I I ℂ} {h : ℝ} {S : Block} (he : Jᴴ*Y*J=h • S)
    (z w : ℂ) : (Y*raw J z).trace.re - (Y*raw J w).trace.re =
      h * (S*(swing z - swing w)).trace.re := by
  rw [raw_test,raw_test,he,Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_smul,
    Matrix.trace_smul,Complex.add_re,Complex.add_re,Complex.smul_re,Complex.smul_re,
    smul_eq_mul,smul_eq_mul,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  ring

theorem weighted_lower {B X : Matrix I I ℂ} {q b : ℝ}
    (hJ : Jᴴ*J=1) (hx : Balanced J B q b X) (z w : ℂ) :
    2 * (q + b + (1-b)*‖z-w‖) ≤ traceNorm (raw J z-B) + traceNorm (raw J w-B) := by
  obtain ⟨S,hs₁,hs₂,hs⟩ := swing_sign z w
  obtain ⟨Y,hy,h⟩ := tests hJ hx hs₁ hs₂
  have hY := difference_score hy z w
  rw [hs] at hY
  have ht := h (raw J z) (raw J w)
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,hx.kill,Matrix.trace_zero,Complex.zero_re,Matrix.trace_add,
    Matrix.trace_sub,Complex.add_re,Complex.sub_re,common_score hx] at ht
  linarith [hx.cost]

theorem two_point {B : Matrix I I ℂ} {r q : ℕ}
    (hJ : Jᴴ*J=1) (hr : B.rank ≤ r) (hn : Fintype.card I = r+q+1) (z w : ℂ) :
    2 * ((q : ℝ) + min 1 ‖z-w‖) ≤ traceNorm (raw J z-B) + traceNorm (raw J w-B) := by
  obtain ⟨b,X,hx⟩ := balance hJ hr hn
  refine le_trans ?_ (weighted_lower hJ hx z w)
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) ‖z-w‖) hx.nonneg
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) ‖z-w‖)
    (sub_nonneg.mpr hx.le_one)
  linarith

theorem diameter_raw {B : Matrix I I ℂ} {r q : ℕ}
    (hJ : Jᴴ*J=1) (hr : B.rank ≤ r) (hn : Fintype.card I = r+q+1)
    {E : ℝ} (hE : E < 1) {z w : ℂ} (hz : traceNorm (raw J z-B) ≤ q+E)
    (hw : traceNorm (raw J w-B) ≤ q+E) : ‖z-w‖ ≤ E := by
  have h := two_point hJ hr hn z w
  have hh : min 1 ‖z-w‖ ≤ E := by linarith
  exact (min_le_iff.mp hh).resolve_left hE.not_ge

end P10.Two
#print axioms P10.Two.weighted_lower
#print axioms P10.Two.two_point
#print axioms P10.Two.diameter_raw
