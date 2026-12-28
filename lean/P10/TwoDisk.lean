module

public import P10.TwoDiameter

@[expose] public section

/-! Strengthen the two-point obstruction to a single supporting disk
for every amplitude, with no assumption on the answer beyond rank. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

variable {I : Type} [Fintype I] [DecidableEq I] {J : Matrix I Pair ℂ}
    {B X : Matrix I I ℂ} {q b : ℝ}

def center (M : Block) := M 0 1 + star (M 1 0)

theorem swing_center (u : ℂ) (M : Block) :
    (swing u*M).trace.re = (center M * star u).re := by
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,Matrix.mul_apply]
  simp [center,swing,Complex.mul_re]
  ring

theorem center_shift (M : Block) (h : ℝ) (z : ℂ) :
    center (h • swing z-M) = (2*h) • z-center M := by
  simp [center,swing,Complex.real_smul]
  ring

theorem supporting_test {D : Matrix I I ℂ} (hD : D.PosSemidef) {h : ℝ} (hh : 0 < h)
    (hc : Jᴴ*D*J = h • (1 : Block)) {S : Block}
    (hm : (1-S).PosSemidef) (hp : (1+S).PosSemidef) :
    let Y := h⁻¹ • (D*J*S*(D*J)ᴴ)
    (D-Y).PosSemidef ∧ (D+Y).PosSemidef ∧ Jᴴ*Y*J = h • S := by
  let L := D*J
  have hd := slack_projection hD hh hc
  change (D - h⁻¹ • (L*Lᴴ)).PosSemidef at hd
  refine ⟨?_,?_,?_⟩
  · have ht := hd.add ((hm.mul_mul_conjTranspose_same L).smul (inv_nonneg.mpr hh.le))
    rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,smul_sub,sub_add_sub_cancel] at ht
  · have ht := hd.add ((hp.mul_mul_conjTranspose_same L).smul (inv_nonneg.mpr hh.le))
    rwa [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,smul_add,←add_assoc,sub_add_cancel] at ht
  · have hl : Jᴴ*L = h • (1 : Block) := by rw [show L=D*J from rfl,←Matrix.mul_assoc,hc]
    have hr : Lᴴ*J = h • (1 : Block) := by
      rw [show L=D*J from rfl,conjTranspose_mul,hD.isHermitian.eq,hc]
    change Jᴴ * (h⁻¹ • (L*S*Lᴴ)) * J = h • S
    rw [Matrix.mul_smul,Matrix.smul_mul,←Matrix.mul_assoc Jᴴ,←Matrix.mul_assoc Jᴴ,
      hl,Matrix.mul_assoc _ Lᴴ J,hr,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,
      smul_smul,inv_mul_cancel₀ hh.ne',one_smul]

omit [DecidableEq I] in
theorem lifted_trace (L : Matrix I Pair ℂ) (S : Block) (h : ℝ) (A : Matrix I I ℂ) :
    ((h • (L*S*Lᴴ))*A).trace = (S*(h • (Lᴴ*A*L))).trace := by
  rw [Matrix.smul_mul,Matrix.trace_smul,Matrix.mul_smul,Matrix.trace_smul]
  congr 1
  calc
    _ = (L*(S*(Lᴴ*A))).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

def correction (J : Matrix I Pair ℂ) (B X : Matrix I I ℂ) (b : ℝ) :=
  let L := (1-X)*J
  (1-b)⁻¹ • (Lᴴ*(B-1)*L)

set_option maxHeartbeats 550000 in
theorem direction_bound (hJ : Jᴴ*J=1) (hx : Balanced J B q b X) (hb : b < 1)
    (z u : ℂ) (hu : ‖u‖=1) :
    q+b + (swing u*((1-b) • swing z - correction J B X b)).trace.re ≤
      traceNorm (raw J z-B) := by
  let D := 1-X
  let L := D*J
  let Y := (1-b)⁻¹ • (L*swing u*Lᴴ)
  have hd : Jᴴ*D*J = (1-b) • (1 : Block) := by
    rw [show D=1-X from rfl,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hJ,hx.pair,
      sub_smul,one_smul]
  obtain ⟨hm,hp,he⟩ := supporting_test hx.compl (sub_pos.mpr hb) hd
    (swing_compl hu.le) (swing_psd hu.le)
  change Jᴴ*Y*J = (1-b) • swing u at he
  have h₁ : (1-(X+Y)).PosSemidef := by rw [←sub_sub]; exact hm
  have h₂ : (1+(X+Y)).PosSemidef := by
    change (1-X+Y).PosSemidef at hp
    convert hp.add (hx.pos.add hx.pos) using 1
    abel
  have ht := dual (X+Y) (raw J z-B) h₁ h₂
  have hX : (X*(raw J z-B)).trace.re = X.trace.re := by
    rw [Matrix.mul_sub,hx.kill,sub_zero,common_score hx]
  have hY : (Y*(raw J z-B)).trace =
      (swing u*((1-b) • swing z - correction J B X b)).trace := by
    have hB : (Y*(B-1)).trace = (swing u*correction J B X b).trace :=
      lifted_trace L _ _ _
    rw [show raw J z-B = J*swing z*Jᴴ-(B-1) by unfold raw; abel,
      Matrix.mul_sub,Matrix.trace_sub,hB,Matrix.mul_sub (swing u),Matrix.trace_sub]
    apply congrArg (fun v : ℂ => v-(swing u*correction J B X b).trace)
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.trace_mul_cycle,
      ←Matrix.mul_assoc,he,Matrix.smul_mul,Matrix.mul_smul]
  rw [Matrix.add_mul,Matrix.trace_add,Complex.add_re,hX,hY] at ht
  exact (add_le_add_left hx.cost _).trans ht

theorem common_disk (hJ : Jᴴ*J=1) {r q : ℕ} (hr : B.rank ≤ r)
    (hn : Fintype.card I=r+q+1) :
    ∃ (b : ℝ) (c : ℂ), 0 ≤ b ∧ b ≤ 1 ∧
      ∀ z : ℂ, q+b + ‖(2*(1-b)) • z-c‖ ≤ traceNorm (raw J z-B) := by
  obtain ⟨b,X,hx⟩ := balance hJ hr hn
  rcases hx.le_one.eq_or_lt with he | hb
  · subst b
    refine ⟨1,0,zero_le_one,le_rfl,fun z => ?_⟩
    have ht := dual _ (raw J z-B) hx.compl (PosSemidef.one.add hx.pos)
    rw [Matrix.mul_sub,hx.kill,sub_zero,common_score hx] at ht
    simpa using hx.cost.trans ht
  · let c := center (correction J B X b)
    refine ⟨b,c,hx.nonneg,hb.le,fun z => ?_⟩
    obtain ⟨u,hu,hz⟩ := unit_factor ((2*(1-b)) • z-c)
    have ht := direction_bound hJ hx hb z u hu
    rw [swing_center,center_shift] at ht
    change q+b + (((2*(1-b)) • z-c)*star u).re ≤ _ at ht
    conv_lhs at ht => rw [hz,smul_mul_assoc,Complex.star_def,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one,Complex.smul_re,
      Complex.one_re,smul_eq_mul,mul_one]
    exact ht

end P10.Two
#print axioms P10.Two.direction_bound
#print axioms P10.Two.common_disk
