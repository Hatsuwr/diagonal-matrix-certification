module
public import RPC.Segment
@[expose] public section
/-! A global affine minorant after the 3/4 power. Only the positive
part of the line needs checking. Each block may have a different slope. -/
namespace RPC.Block
open Real
noncomputable section
variable {r j : ℕ} {q₁ q₂ q₃ q₄ d₁ d₂ d₃ d₄ D z : ℝ}

def four (r j : ℕ) (q₁ q₂ q₃ q₄ : ℝ) := q₁^r*q₂^r*q₃^r*q₄^j

def factor (q d z : ℝ) := max 0 (q*(1+d*z))

theorem support (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hq₃ : 0 < q₃) (hq₄ : 0 < q₄)
    (hd₁ : d₁ ∈ Set.Icc 0 D) (hd₂ : d₂ ∈ Set.Icc 0 D)
    (hd₃ : d₃ ∈ Set.Icc 0 D) (hd₄ : d₄ ∈ Set.Icc 0 D)
    (hD : 0 < D) (hdef : D = 3/4*((d₁+d₂+d₃)*r+d₄*j)) (hx : 0 < 1+D*z) :
    (1+D*z)^4 * (four r j q₁ q₂ q₃ q₄)^3 ≤
      (four r j (factor q₁ d₁ z) (factor q₂ d₂ z) (factor q₃ d₃ z) (factor q₄ d₄ z))^3 := by
  let X := 1+D*z
  have hp : 0 < X := hx
  have h {q d : ℝ} (hq : 0 < q) (hd : d ∈ Set.Icc 0 D) :
      X ^ (d/D) * q ≤ factor q d z := by
    have ht := rpow_one_add_le_one_add_mul_self (s:=D*z) (by linarith)
      (div_nonneg hd.1 hD.le) ((div_le_one hD).mpr hd.2)
    rw [← mul_assoc,div_mul_cancel₀ _ hD.ne'] at ht
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ht hq.le).trans (le_max_right _ _)
  have he : ((X^(d₁/D))^r * (X^(d₂/D))^r * (X^(d₃/D))^r * (X^(d₄/D))^j)^3 = X^4 := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,
      ← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le,
      show (d₁/D*(r:ℝ)+d₂/D*r+d₃/D*r+d₄/D*j)*↑(3:ℕ) = (↑(4:ℕ):ℝ) by
        push_cast
        field_simp
        linarith only [hdef],Real.rpow_natCast]
  change X^4 * _ ≤ _
  rw [← he]
  unfold four
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ 3
  rw [show ((X^(d₁/D))^r * (X^(d₂/D))^r * (X^(d₃/D))^r * (X^(d₄/D))^j) *
      (q₁^r*q₂^r*q₃^r*q₄^j) =
      (X^(d₁/D) * q₁)^r * (X^(d₂/D) * q₂)^r * (X^(d₃/D) * q₃)^r *
        (X^(d₄/D) * q₄)^j by simp only [mul_pow]; ring]
  gcongr <;> try (unfold factor; positivity)
  · exact h hq₁ hd₁
  · exact h hq₂ hd₂
  · exact h hq₃ hd₃
  · exact h hq₄ hd₄
end
end RPC.Block
