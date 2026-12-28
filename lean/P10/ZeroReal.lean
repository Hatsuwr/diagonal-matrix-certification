module

public import P10.ZeroRay

@[expose] public section

/-! The residual test is independent of the field. Rotate a witnessing
vector into the nonnegative orthant one coordinate at a time, then take
the real part of the matrix. The Rayleigh quotient is unchanged and no
new off-diagonal position is introduced. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge UpperUnreadMatrix
open scoped ComplexOrder
namespace P10.Zero
variable {I : Type} [Fintype I] [DecidableEq I]

def phase (z : ℂ) := if z = 0 then (1 : ℂ) else z / (‖z‖ : ℂ)

theorem phase_mul (z : ℂ) : phase z * (‖z‖ : ℂ) = z := by
  by_cases h : z = 0
  · simp [h]
  rw [phase,ite_eq_right h,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]

theorem phase_unit (z : ℂ) : star (phase z) * phase z = 1 := by
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  have hn : ‖phase z‖ = 1 := by
    by_cases h : z = 0
    · simp [phase,h]
    rw [phase,ite_eq_right h,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]
  rw [hn,one_pow,Complex.ofReal_one]

def rotate (x : I → ℂ) := Matrix.diagonal fun i => phase (x i)
def modulus (x : I → ℂ) (i : I) : ℂ := (‖x i‖ : ℂ)
def realPart (A : Matrix I I ℂ) : Matrix I I ℂ := (↑(1/2 : ℝ) : ℂ) • (A+Aᵀ)

theorem rotate_mod (x : I → ℂ) : rotate x *ᵥ modulus x = x := by
  funext i
  rw [rotate,Matrix.mulVec_diagonal,modulus,phase_mul]

omit [DecidableEq I] in
theorem modulus_sq (x : I → ℂ) : sq (modulus x) = sq x := by
  rw [sq_sum,sq_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [modulus,Complex.normSq_eq_norm_sq]

omit [Fintype I] [DecidableEq I] in
theorem modulus_real (x : I → ℂ) : star (modulus x) = modulus x := by
  funext i
  simp [modulus]

theorem rotate_entry (A : Matrix I I ℂ) (x : I → ℂ) (i j : I) :
    ((rotate x)ᴴ*A*rotate x) i j = star (phase (x i)) * A i j * phase (x j) := by
  rw [rotate,Matrix.mul_diagonal,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul]
  rfl

theorem rotate_high {A : Matrix I I ℂ} {c : ℝ} {x : I → ℂ} (hx : High A c x) :
    High ((rotate x)ᴴ*A*rotate x) c (modulus x) := by
  have h : star (modulus x) ⬝ᵥ ((rotate x)ᴴ*A*rotate x) *ᵥ (modulus x) =
      star x ⬝ᵥ A *ᵥ x := by
    rw [← mulVec_mulVec,rotate_mod,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec,rotate_mod]
  rw [High,h,← sq,modulus_sq]
  exact hx

omit [DecidableEq I] in
theorem realPart_high {A : Matrix I I ℂ} {c : ℝ} {x : I → ℂ}
    (hx : High A c x) (hr : star x = x) : High (realPart A) c x := by
  have he : star x ⬝ᵥ (realPart A) *ᵥ x = star x ⬝ᵥ A *ᵥ x := by
    rw [realPart,hr,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,Matrix.add_mulVec,
      dotProduct_add,Matrix.dotProduct_transpose_mulVec,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  rwa [High,he]

variable {d : I → ℝ} {T : Finset I} {c : ℝ} {H : Mask I}

theorem real_residual (h : ResidualHit d T c H) :
    ∃ A : Matrix I I ℂ, Input d A ∧ IsReal A ∧ Isolated A T ∧ Within A H ∧
      ∃ x : I → ℂ, (∀ i ∈ T, x i = 0) ∧ High A c x := by
  obtain ⟨A,hA,hi,hs,x,hz,hx⟩ := h
  let B := (rotate x)ᴴ * A * rotate x
  have hB : B.PosSemidef := hA.psd.conjTranspose_mul_mul_same _
  have hdiag (i : I) : B i i = (d i : ℂ) := by
    rw [show B = (rotate x)ᴴ * A * rotate x by rfl,rotate_entry,hA.diag,mul_comm _ (d i : ℂ),
      mul_assoc,phase_unit,mul_one]
  have hzero (i j : I) (hj : A i j = 0) : realPart B i j = 0 := by
    have hj' := hermitian_zero_swap A hA.psd.isHermitian i j hj
    rw [realPart,Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply]
    simp [B,rotate_entry,hj,hj']
  refine ⟨realPart B,⟨(hB.add hB.transpose).smul
    (Complex.zero_le_real.mpr (by norm_num : (0:ℝ) ≤ 1/2)),?_⟩,?_,?_,?_,
    modulus x,?_,realPart_high (rotate_high hx) (modulus_real x)⟩
  · intro i
    simp only [realPart,Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,hdiag,
      smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  · intro i j
    have hij : B j i = star (B i j) := (hB.isHermitian.apply j i).symm
    simp [realPart,hij,Complex.mul_im]
  · exact fun j hj i hij => hzero i j (hi j hj i hij)
  · exact fun i j hij hn => hs i j hij fun h => hn (hzero i j h)
  · intro i hi
    simp [modulus,hz i hi]

end P10.Zero
#print axioms P10.Zero.real_residual
