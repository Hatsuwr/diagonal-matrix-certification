module

public import P10.ZeroUpper

@[expose] public section

/-! A single high-Rayleigh-quotient vector can replace one selected
diagonal coordinate. No simple eigenvalue or spectral gap is required. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge
open scoped ComplexOrder
namespace P10.Zero

variable {I : Type} [Fintype I] [DecidableEq I]

def sq (x : I → ℂ) : ℝ := (star x ⬝ᵥ x).re

omit [DecidableEq I] in
theorem dot_sq (x : I → ℂ) : star x ⬝ᵥ x = ↑(∑ i, Complex.normSq (x i)) := by
  rw [dotProduct,Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => by rw [Pi.star_apply,Complex.star_def,Complex.normSq_eq_conj_mul_self]

omit [DecidableEq I] in
theorem dot_real (x : I → ℂ) : star x ⬝ᵥ x = (sq x : ℂ) := by
  rw [sq,dot_sq,Complex.ofReal_re]

omit [DecidableEq I] in
theorem sq_sum (x : I → ℂ) : sq x = ∑ i, Complex.normSq (x i) := by
  rw [sq,dot_sq,Complex.ofReal_re]

omit [DecidableEq I] in
theorem High.pos {A : Matrix I I ℂ} {c : ℝ} {x : I → ℂ} (hx : High A c x) : 0 < sq x := by
  have hn : x ≠ 0 := by
    rintro rfl
    simp [High] at hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  rw [sq_sum]
  exact sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨i,mem_univ _,
    (Complex.normSq_nonneg _).lt_of_ne (fun h => hi (Complex.normSq_eq_zero.mp h.symm))⟩

def ray (x : I → ℂ) : Matrix I I ℂ :=
  Matrix.vecMulVec ((sq x : ℂ)⁻¹ • x) (star x)

omit [DecidableEq I] in
theorem ray_herm (x : I → ℂ) : (ray x).IsHermitian := by
  change (ray x)ᴴ = _
  ext i j
  simp only [ray,Matrix.conjTranspose_apply,Matrix.vecMulVec_apply,Pi.smul_apply,
    Pi.star_apply,smul_eq_mul,star_mul,star_star,star_inv₀,show star (sq x : ℂ) = ↑(sq x) by simp]
  ring

omit [DecidableEq I] in
theorem ray_idem (x : I → ℂ) (hx : 0 < sq x) : ray x * ray x = ray x := by
  rw [ray,Matrix.vecMulVec_mul_vecMulVec,dotProduct_smul,dot_real,smul_eq_mul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne'),one_smul]

omit [DecidableEq I] in
theorem ray_trace (x : I → ℂ) (hx : 0 < sq x) : (ray x).trace.re = 1 := by
  rw [ray,Matrix.trace_vecMulVec,dotProduct_comm,dotProduct_smul,dot_real,smul_eq_mul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne'),Complex.one_re]

omit [DecidableEq I] in
theorem ray_gain (A : Matrix I I ℂ) {c : ℝ} {x : I → ℂ} (hx : High A c x) :
    c < (ray x * A).trace.re := by
  rw [Matrix.trace_mul_comm,ray,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,
    dotProduct_comm,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,
    ← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,inv_mul_eq_div]
  exact (lt_div_iff₀ hx.pos).mpr hx

def coord (S : Finset I) : Matrix I I ℂ :=
  Matrix.diagonal fun i => if i ∈ S then 1 else 0

omit [Fintype I] in
theorem coord_herm (S : Finset I) : (coord S).IsHermitian := by
  change (coord S)ᴴ = _
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i ∈ S <;> simp [coord,hi]
  · simp [coord,h,Ne.symm h]

theorem coord_idem (S : Finset I) : coord S * coord S = coord S := by
  rw [coord,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [hi]

theorem coord_trace (S : Finset I) : (coord S).trace.re = S.card := by
  simp [coord,Matrix.trace]

theorem coord_score {d : I → ℝ} {A : Matrix I I ℂ} (hA : Input d A) (S : Finset I) :
    (coord S * A).trace.re = gamma d S := by
  rw [Matrix.trace,Complex.re_sum,gamma]
  simp only [Matrix.diag_apply,coord,Matrix.diagonal_mul,hA.diag,ite_mul,zero_mul,one_mul]
  rw [← Complex.re_sum,← sum_filter]
  simp [Complex.re_sum]

omit [DecidableEq I] in
theorem Proj.of_trace {Q : Matrix I I ℂ} (hh : Q.IsHermitian) (hp : Q*Q=Q)
    {r : ℕ} (htr : Q.trace.re ≤ (r : ℝ)) : Proj r Q := by
  rw [Capture.trace_rank Q hp] at htr
  exact ⟨hh,hp,Nat.cast_le.mp htr⟩

theorem coord_proj (S : Finset I) : Proj S.card (coord S) :=
  Proj.of_trace (coord_herm S) (coord_idem S) (coord_trace S).le

theorem gain_proj {d : I → ℝ} {A : Matrix I I ℂ} (hA : Input d A) (S : Finset I)
    {c : ℝ} {x : I → ℂ} (hz : ∀ i ∈ S, x i = 0) (hx : High A c x) {r : ℕ}
    (hr : S.card+1 ≤ r) :
    ∃ P : Matrix I I ℂ, Proj r P ∧ gamma d S+c < (P*A).trace.re := by
  have h0 : coord S * ray x = 0 := by
    ext i j
    by_cases hi : i ∈ S
    · simp [coord,Matrix.diagonal_mul,hi,ray,Matrix.vecMulVec_apply,hz i hi]
    · simp [coord,Matrix.diagonal_mul,hi]
  have h1 : ray x * coord S = 0 := by
    have h := congrArg Matrix.conjTranspose h0
    rwa [Matrix.conjTranspose_mul,(coord_herm _).eq,(ray_herm _).eq,Matrix.conjTranspose_zero] at h
  refine ⟨coord S + ray x,Proj.of_trace ((coord_herm S).add (ray_herm x)) ?_ ?_,?_⟩
  · rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,coord_idem,h0,h1,ray_idem x hx.pos,
      add_zero,zero_add]
  · rw [Matrix.trace_add,Complex.add_re,coord_trace,ray_trace x hx.pos]
    exact_mod_cast hr
  · rw [Matrix.add_mul,Matrix.trace_add,Complex.add_re,coord_score hA]
    exact add_lt_add_right (ray_gain A hx) _

theorem high_replacement {d : I → ℝ} {T : Finset I} {c : ℝ} {A : Matrix I I ℂ}
    (h : Top d T c) (hA : Input d A) {x : I → ℂ} (hz : ∀ i ∈ T, x i = 0) (hx : High A c x) :
    ∃ P : Matrix I I ℂ, Proj T.card P ∧ gamma d T < (P*A).trace.re := by
  obtain ⟨i,hi,hc⟩ := h.attained
  obtain ⟨P,hp,hgain⟩ := gain_proj hA (T.erase i) (fun j hj => hz j (mem_of_mem_erase hj)) hx
    (card_erase_add_one hi).le
  refine ⟨P,hp,?_⟩
  have he : gamma d (T.erase i) + c = gamma d T := by
    rw [← hc,gamma,gamma,sum_erase_add _ _ hi]
  rwa [he] at hgain

end P10.Zero
#print axioms P10.Zero.gain_proj
#print axioms P10.Zero.high_replacement
