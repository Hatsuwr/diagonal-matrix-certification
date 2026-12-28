module

public import P10.TwoDisk
public import P10.TwoOrbit

@[expose] public section

/-! Translating the common dual disk to the trace-one convention
and imposing the correct-reference requirement. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {r q : ℕ}
    {B : Matrix I I ℂ} {ε : ℝ}

theorem normalized_disk (hij : i ≠ j) (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hb : B.rank ≤ r) (ε : ℝ) :
    ∃ (b : ℝ) (c : ℂ), 0 ≤ b ∧ b ≤ 1 ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      B ∈ Game.win (pair i j z) r ε →
      b + ‖(2*(1-b)) • z-c‖ ≤ 1+ε*q+ε-(1+ε)*‖z‖ := by
  obtain ⟨b,c,hb₀,hb₁,hd⟩ :=
    common_disk (plane_iso hij) ((rank_smul (level I)⁻¹ B).trans hb) hn
  refine ⟨b,c,hb₀,hb₁,?_⟩
  intro z hz hwin
  have hl := level_pos hij
  have ht := mul_le_mul_of_nonneg_left (hd z) hl.le
  rw [←trace_smul hl.le,smul_sub,smul_smul,mul_inv_cancel₀ hl.ne',one_smul,←pair] at ht
  change traceNorm _ ≤ _ at hwin
  rw [pair_tail hij hr hn hz,mul_left_comm (1+ε)] at hwin
  have h := (mul_le_mul_iff_right₀ hl).mp (ht.trans hwin)
  linarith

theorem reference_disk (hij : i ≠ j) (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hb : B.rank ≤ r) (hwin : B ∈ Game.win (diagR (uniform I)) r ε) :
    ∃ (b : ℝ) (c : ℂ), 0 ≤ b ∧ b ≤ 1 ∧ ‖c‖ ≤ 1+ε*q+ε-b ∧
      ∀ z : ℂ, ‖z‖ = 1 → B ∈ Game.win (pair i j z) r ε →
        ‖(2*(1-b)) • z-c‖ ≤ ε*q-b := by
  obtain ⟨b,c,hb₀,hb₁,hd⟩ := normalized_disk hij hr hn hb ε
  rw [←pair_zero i j] at hwin
  have ht := hd 0 (by simp) hwin
  rw [smul_zero,zero_sub,norm_neg,norm_zero,mul_zero,sub_zero] at ht
  refine ⟨b,c,hb₀,hb₁,by linarith,?_⟩
  intro z hz hw
  have h := hd z hz.le hw
  rw [hz] at h
  linarith

theorem no_phase (hij : i ≠ j) (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hs : 2*(ε*q)+ε < 1) (hb : B.rank ≤ r)
    (hwin : B ∈ Game.win (diagR (uniform I)) r ε) {z : ℂ} (hz : ‖z‖=1) :
    B ∉ Game.win (pair i j z) r ε := by
  intro hw
  obtain ⟨b,c,_,hb₁,hc,hd⟩ := reference_disk hij hr hn hb hwin
  have h := norm_sub_norm_le ((2*(1-b)) • z) c
  rw [norm_smul,hz,mul_one,Real.norm_eq_abs,abs_of_nonneg (by linarith)] at h
  linarith [hd z hz hw]

end P10.Two
#print axioms P10.Two.normalized_disk
#print axioms P10.Two.reference_disk
#print axioms P10.Two.no_phase
