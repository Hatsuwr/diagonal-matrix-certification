module
public import RPC.Best
@[expose] public section
/-! Rank extension in the precision matrix. The ambient types are kept explicit.
    Repeated rows are scaled, and surplus coordinates use zero rows. -/
namespace RPC.Lift
open Matrix
open scoped ComplexOrder
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m e t : ℕ}

abbrev Labels (ι : Type) (m e : ℕ) := (Fin m × ι) ⊕ Fin e

def Q (ι : Type) [DecidableEq ι] (m e : ℕ) : Matrix (Labels ι m e) ι ℂ :=
  Matrix.of fun a j => match a with
  | .inl i => if i.2 = j then (Real.sqrt m : ℂ)⁻¹ else 0
  | .inr _ => 0

lemma scale (_hm : 0 < m) :
    (Real.sqrt m : ℂ)⁻¹ * (Real.sqrt m : ℂ)⁻¹ = (m:ℂ)⁻¹ := by
  rw [← mul_inv,← sq,← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

lemma isometry (ι : Type) [Fintype ι] [DecidableEq ι] (e : ℕ) (hm : 0 < m) :
    (Q ι m e)ᴴ * Q ι m e = 1 := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type]
  by_cases h : i = j
  · subst j
    simp [Q,ite_mul,mul_ite,scale hm,hn]
  simp [Q,ite_mul,mul_ite,h,Ne.symm h]

def embed (m e : ℕ) (A : Matrix ι ι ℂ) := Q ι m e * A * (Q ι m e)ᴴ

lemma original_entry (hm : 0 < m) (A : Matrix ι ι ℂ) (a b : Fin m × ι) :
    embed m e A (.inl a) (.inl b) = (m:ℂ)⁻¹ * A a.2 b.2 := by
  simp [embed,Matrix.mul_apply,Q,ite_mul,mul_ite]
  rw [← scale hm]
  ring

lemma filler_entry (A : Matrix ι ι ℂ) (i : Fin e) (b : Labels ι m e) :
    embed m e A (.inr i) b = 0 := by
  simp [embed,Matrix.mul_apply,Q]

def Strong (A : Matrix ι ι ℂ) (t : ℕ) (L : ℝ) : Prop :=
  ∀ f : Fin t → ι, (A.submatrix f f).det ≠ 0 → L ≤ (trace (A.submatrix f f)⁻¹).re

lemma lift_restrict (hm : 0 < m) (A : Matrix ι ι ℂ) (f : Fin t → Labels ι m e)
    (hn : ((embed m e A).submatrix f f).det ≠ 0) :
    ∃ g : Fin t → ι, (A.submatrix g g).det ≠ 0 ∧
    (embed m e A).submatrix f f = (m:ℂ)⁻¹ • (A.submatrix g g) := by
  have ha (i : Fin t) : ∃ a : Fin m × ι, f i = .inl a := by
    cases h : f i with
    | inl a => exact ⟨a,rfl⟩
    | inr y =>
      exfalso
      apply hn
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      simp only [submatrix_apply,h,filler_entry]
  choose a he using ha
  let g := fun i => (a i).2
  have hmat : (embed m e A).submatrix f f = (m:ℂ)⁻¹ • (A.submatrix g g) := by
    ext i j
    simp only [submatrix_apply,he,original_entry hm,Matrix.smul_apply,smul_eq_mul,g]
  exact ⟨g, fun h => hn (by rw [hmat,det_smul,h,mul_zero]),hmat⟩

/-- A hard instance remains hard at greater ambient dimension. In the precision
limit, every nonsingular omitted minor has exactly m times its original cost. -/
theorem amplify {A : Matrix ι ι ℂ} {L : ℝ} (hA : Strong A t L) (hm : 0 < m) (e : ℕ) :
    Strong (embed m e A) t (m*L) := by
  intro f hn
  obtain ⟨g,hg,he⟩ := lift_restrict hm A f hn
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hi : ((embed m e A).submatrix f f)⁻¹ = (m:ℂ) • (A.submatrix g g)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [he, Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hm',one_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg)]
  rw [hi,trace_smul,smul_eq_mul,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (hA g hg) (Nat.cast_nonneg _)

/-- Finite covariance and precision, with the large eigenvalue L on the complement. -/
def complete (m e : ℕ) (A : Matrix ι ι ℂ) (L : ℂ) :=
  embed m e A + L • (1 - embed m e (1 : Matrix ι ι ℂ))

lemma embed_mul (A B : Matrix ι ι ℂ) (hm : 0 < m) :
    embed m e A * embed m e B = embed m e (A*B) := by
  unfold embed
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q ι m e)ᴴ,isometry ι e hm,Matrix.one_mul]

theorem precision (A : Matrix ι ι ℂ) (hA : IsUnit A.det) (hm : 0 < m)
    (e : ℕ) {L : ℂ} (hL : L ≠ 0) :
    (complete m e A L)⁻¹ = complete m e A⁻¹ L⁻¹ := by
  apply Matrix.inv_eq_left_inv
  unfold complete
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,
    Matrix.one_mul,Matrix.mul_one,embed_mul _ _ hm,Matrix.nonsing_inv_mul _ hA,
    smul_smul,mul_inv_cancel₀ hL,one_smul,sub_self,smul_zero,sub_zero,add_zero,zero_add]
  abel

lemma embed_psd {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (m e : ℕ) :
    (embed m e A).PosSemidef := hA.mul_mul_conjTranspose_same _

lemma complement_psd (ι : Type) [Fintype ι] [DecidableEq ι] (hm : 0 < m) (e : ℕ) :
    (1-embed m e (1 : Matrix ι ι ℂ)).PosSemidef := by
  let P := embed m e (1 : Matrix ι ι ℂ)
  have hh : (1-P)ᴴ = 1-P := by
    rw [conjTranspose_sub,conjTranspose_one, (embed_psd (A:=(1 : Matrix ι ι ℂ)) PosSemidef.one m e).1.eq]
  have hp : P*P=P := by unfold P; rw [embed_mul _ _ hm,Matrix.one_mul]
  have hz := posSemidef_self_mul_conjTranspose (1-P)
  rw [hh,sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,hp,sub_self,sub_zero] at hz
  exact hz

lemma complete_psd {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hm : 0 < m) (e : ℕ)
    {L : ℂ} (hL : 0 ≤ L) : (complete m e A L).PosSemidef :=
  (embed_psd hA _ _).add ((complement_psd ι hm e).smul hL)

lemma same_trace (A : Matrix ι ι ℂ) (hm : 0 < m) (e : ℕ) :
    trace (embed m e A) = trace A := by
  unfold embed
  rw [trace_mul_comm,← Matrix.mul_assoc,isometry ι e hm, Matrix.one_mul]
end
end RPC.Lift
