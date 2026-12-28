module

public import P10.TwoBalance

@[expose] public section

/-! Lifting any Hermitian contraction on the hidden pair to two
simultaneous dual tests, while keeping a common isotropic score. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

variable {I : Type} [Fintype I] [DecidableEq I] {J : Matrix I Pair ℂ}

theorem slack_projection {D : Matrix I I ℂ} (hd : D.PosSemidef)
    {h : ℝ} (hh : 0 < h) (hc : Jᴴ*D*J = h • (1 : Block)) :
    (D - h⁻¹ • ((D*J)*(D*J)ᴴ)).PosSemidef := by
  let K := D*J*Jᴴ
  let N := 1-h⁻¹ • K
  have hKD : K*D = (D*J)*(D*J)ᴴ := by
    rw [conjTranspose_mul,hd.isHermitian.eq,← Matrix.mul_assoc]
  have hNJ : N*D*J = 0 := by
    have hkk : K*D*J = h • (D*J) := by
      calc
        K*D*J = D*J*(Jᴴ*D*J) := by simp only [K,Matrix.mul_assoc]
        _ = h • (D*J) := by rw [hc,Matrix.mul_smul,Matrix.mul_one]
    unfold N
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.sub_mul,Matrix.smul_mul,hkk,smul_smul,
      inv_mul_cancel₀ hh.ne',one_smul,sub_self]
  have hNK : N*D*Kᴴ = 0 := by
    rw [show K=D*J*Jᴴ from rfl,conjTranspose_mul,conjTranspose_conjTranspose,
      ←Matrix.mul_assoc,hNJ,Matrix.zero_mul]
  have he : N*D*Nᴴ = D - h⁻¹ • (K*D) := by
    rw [show Nᴴ = 1-h⁻¹ • Kᴴ by
      rw [show N=1-h⁻¹ • K from rfl,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,
        star_trivial],Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,hNK,smul_zero,sub_zero]
    unfold N
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul]
  rw [←hKD,←he]
  exact hd.mul_mul_conjTranspose_same _

theorem slack_tests {D : Matrix I I ℂ} (hd : D.PosSemidef)
    {h : ℝ} (hh : 0 ≤ h) (hc : Jᴴ*D*J = h • (1 : Block))
    {S : Block} (hs₁ : (1-S).PosSemidef) (hs₂ : (1+S).PosSemidef) :
    ∃ Y : Matrix I I ℂ, (D-Y).PosSemidef ∧ (D+Y).PosSemidef ∧ Jᴴ*Y*J = h • S := by
  rcases hh.eq_or_lt with he | hh
  · refine ⟨0,by simpa using hd,by simpa using hd,?_⟩
    simp [←he]
  let L := D*J
  have hp := slack_projection hd hh hc
  change (D - h⁻¹ • (L*Lᴴ)).PosSemidef at hp
  refine ⟨h⁻¹ • (L*S*Lᴴ),?_,?_,?_⟩
  · have ht := hp.add ((hs₁.mul_mul_conjTranspose_same L).smul (inv_nonneg.mpr hh.le))
    rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,smul_sub,sub_add_sub_cancel] at ht
  · have ht := hp.add ((hs₂.mul_mul_conjTranspose_same L).smul (inv_nonneg.mpr hh.le))
    rwa [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,smul_add,←add_assoc,sub_add_cancel] at ht
  · have hl : Jᴴ*L = h • (1 : Block) := by rw [show L=D*J from rfl,← Matrix.mul_assoc,hc]
    have hr : Lᴴ*J = h • (1 : Block) := by
      rw [show L=D*J from rfl,conjTranspose_mul,hd.isHermitian.eq,hc]
    rw [Matrix.mul_smul,Matrix.smul_mul,←Matrix.mul_assoc Jᴴ,←Matrix.mul_assoc Jᴴ,
      hl,Matrix.mul_assoc _ Lᴴ J,hr,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,
      smul_smul,inv_mul_cancel₀ hh.ne',one_smul]

theorem tests {B X : Matrix I I ℂ} {q b : ℝ} (hJ : Jᴴ*J = 1) (hx : Balanced J B q b X)
    {S : Block} (hs₁ : (1-S).PosSemidef) (hs₂ : (1+S).PosSemidef) :
    ∃ Y : Matrix I I ℂ, Jᴴ*Y*J = (1-b) • S ∧ ∀ A C : Matrix I I ℂ,
      ((X+Y)*(A-B)).trace.re + ((X-Y)*(C-B)).trace.re ≤
        traceNorm (A-B) + traceNorm (C-B) := by
  have hd : Jᴴ*(1-X)*J = (1-b) • (1 : Block) := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hJ,hx.pair,sub_smul,one_smul]
  obtain ⟨Y,hm,hp,he⟩ := slack_tests hx.compl (sub_nonneg.mpr hx.le_one) hd hs₁ hs₂
  have hm₁ : (1-(X+Y)).PosSemidef := by rwa [←sub_sub]
  have hm₂ : (1-(X-Y)).PosSemidef := by
    convert hp using 1
    abel
  have hp₁ : (1+(X+Y)).PosSemidef := by
    have h := hp.add (hx.pos.add hx.pos)
    convert h using 1
    abel
  have hp₂ : (1+(X-Y)).PosSemidef := by
    have h := hm.add (hx.pos.add hx.pos)
    convert h using 1
    abel
  exact ⟨Y,he,fun A C => add_le_add (dual _ _ hm₁ hp₁) (dual _ _ hm₂ hp₂)⟩

end P10.Two
#print axioms P10.Two.slack_projection
#print axioms P10.Two.tests
