module

public import P10.TwoTail

@[expose] public section

/-! A fixed arbitrary rank-capped answer can succeed only on a small
set of hidden unit phases. Real signs cannot both succeed. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {r q : ℕ}
    {B : Matrix I I ℂ} {ε : ℝ} {z w : ℂ}

theorem rank_smul (a : ℝ) (B : Matrix I I ℂ) : (a • B).rank ≤ B.rank := by
  have h := Matrix.rank_mul_le_right (a • (1 : Matrix I I ℂ)) B
  rwa [Matrix.smul_mul,Matrix.one_mul] at h

theorem win_loss (hij : i ≠ j) (hr : 1 ≤ r) (hn : Fintype.card I = r+q+1)
    (hz : ‖z‖ = 1) (hs : B ∈ Game.win (pair i j z) r ε) :
    traceNorm (raw (plane i j) z - (level I)⁻¹ • B) ≤ q + ε * q := by
  change traceNorm _ ≤ _ at hs
  rw [pair_tail hij hr hn hz.le,hz,add_sub_cancel_right] at hs
  apply (mul_le_mul_iff_right₀ (level_pos hij)).mp
  rw [←trace_smul (level_pos hij).le,smul_sub,smul_smul,mul_inv_cancel₀ (level_pos hij).ne',
    one_smul,←pair]
  exact hs.trans_eq (by ring)

theorem diameter (hij : i ≠ j) (hr : 1 ≤ r) (hn : Fintype.card I = r+q+1)
    (hE : ε * q < 1) (hb : B.rank ≤ r) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hs : B ∈ Game.win (pair i j z) r ε) (ht : B ∈ Game.win (pair i j w) r ε) :
    ‖z-w‖ ≤ ε*q :=
  diameter_raw (plane_iso hij) ((rank_smul _ B).trans hb) hn hE
    (win_loss hij hr hn hz hs) (win_loss hij hr hn hw ht)

theorem two_signs (hij : i ≠ j) (hr : 1 ≤ r) (hn : Fintype.card I = r+q+1)
    (hE : ε * q < 1) (hb : B.rank ≤ r) :
    B ∉ Game.win (pair i j 1) r ε ∨ B ∉ Game.win (pair i j (-1)) r ε := by
  by_contra! h
  have he := diameter hij hr hn hE hb norm_one (by simp) h.1 h.2
  norm_num at he
  linarith

end P10.Two
#print axioms P10.Two.diameter
#print axioms P10.Two.two_signs
