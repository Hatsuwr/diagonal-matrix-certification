module

public import P10.ZeroResidual

@[expose] public section

/-! A real rank-one pair plus a nonnegative diagonal. The pair ray has
strictly higher Rayleigh score than the first endpoint for every positive
coupling. The family has no zero endpoint and requires no eigenvalue
formula. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge
open scoped ComplexOrder
namespace P10.Zero
variable {I : Type} [Fintype I] [DecidableEq I]

def pairVec (d : I → ℝ) (i j : I) (t : ℝ) (l : I) : ℂ :=
  ↑(if l = i then Real.sqrt (d i) else if l = j then t * Real.sqrt (d j) else (0:ℝ))

def pairRest (d : I → ℝ) (i j : I) (t : ℝ) (l : I) : ℝ :=
  if l = i then 0 else if l = j then (1-t^2)*d j else d l

def pulse (d : I → ℝ) (i j : I) (t : ℝ) : Matrix I I ℂ :=
  vecMulVec (pairVec d i j t) (star (pairVec d i j t)) + diagR (pairRest d i j t)

def edgeWeight (d : I → ℝ) (i j : I) (t : ℝ) : ℝ := t*(Real.sqrt (d i)*Real.sqrt (d j))

variable {d : I → ℝ} {i j : I} {t : ℝ}

omit [Fintype I] in
theorem rest_nn (hd : ∀ i, 0 ≤ d i) (i j : I) (ht : 0 < t) (ht' : t < 1) (l : I) :
    0 ≤ pairRest d i j t l := by
  unfold pairRest
  split
  · exact le_rfl
  split
  · exact mul_nonneg (by nlinarith) (hd j)
  · exact hd l

omit [Fintype I] in
theorem pulse_diag (hd : ∀ i, 0 ≤ d i) (i j : I) (t : ℝ) (l : I) :
    pulse d i j t l l = (d l : ℂ) := by
  simp only [pulse,Matrix.add_apply,Matrix.vecMulVec_apply,Pi.star_apply,pairVec,Complex.star_def,
    Complex.conj_ofReal,diagR,Matrix.diagonal_apply_eq,pairRest,← Complex.ofReal_mul,← Complex.ofReal_add]
  congr 1
  by_cases hi : l = i
  · rw [ite_eq_left hi,ite_eq_left hi,add_zero,← pow_two,Real.sq_sqrt (hd i),hi]
  rw [ite_eq_right hi,ite_eq_right hi]
  by_cases hj : l = j
  · rw [ite_eq_left hj,ite_eq_left hj,← pow_two,mul_pow,Real.sq_sqrt (hd j),hj]
    ring
  · rw [ite_eq_right hj,ite_eq_right hj,zero_mul,zero_add]

omit [Fintype I] in
theorem pulse_off (d : I → ℝ) (i j : I) (t : ℝ) (hne : i ≠ j)
    (l p : I) (hlp : l ≠ p) :
    pulse d i j t l p =
      if l=i ∧ p=j ∨ l=j ∧ p=i then (edgeWeight d i j t : ℂ) else 0 := by
  simp only [pulse,Matrix.add_apply,Matrix.vecMulVec_apply,Pi.star_apply,pairVec,Complex.star_def,
    Complex.conj_ofReal,diagR,Matrix.diagonal_apply_ne _ hlp,add_zero,edgeWeight]
  by_cases hli : l=i
  · subst l
    by_cases hpj : p=j
    · subst p
      simp [hne,Ne.symm hne]
      ring
    · simp [hpj,Ne.symm hlp,hne]
  by_cases hlj : l=j
  · subst l
    by_cases hpi : p=i
    · subst p
      simp [hne,Ne.symm hne]
      ring
    · simp [hpi,Ne.symm hlp,hli]
  · simp [hli,hlj]

omit [Fintype I] in
theorem pulse_data (hd : ∀ i, 0 ≤ d i) (hne : i ≠ j)
    {H : Mask I} (he : ({i,j} : Finset I) ∈ H) (ht : 0 < t) (ht' : t < 1) :
    Input d (pulse d i j t) ∧ IsReal (pulse d i j t) ∧ Within (pulse d i j t) H := by
  have hp : (diagR (pairRest d i j t)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun l => Complex.zero_le_real.mpr (rest_nn hd i j ht ht' l)
  refine ⟨⟨(Matrix.posSemidef_vecMulVec_self_star _).add hp,pulse_diag hd i j t⟩,?_,?_⟩
  · intro l p
    by_cases hlp : l = p
    · subst p
      rw [pulse_diag hd,Complex.ofReal_im]
    · rw [pulse_off d i j t hne l p hlp]
      split <;> simp
  · intro l p hlp h
    rw [pulse_off d i j t hne l p hlp] at h
    split at h
    · rename_i h'
      rcases h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact he
      · rwa [Finset.pair_comm]
    · exact False.elim (h rfl)

theorem pair_size (hd : ∀ i, 0 ≤ d i) (hne : i ≠ j) (t : ℝ) :
    sq (pairVec d i j t) = d i + t^2*d j := by
  rw [sq_sum]
  have h : ∑ l, Complex.normSq (pairVec d i j t l) =
      ∑ l ∈ ({i,j} : Finset I), Complex.normSq (pairVec d i j t l) := by
    symm
    refine sum_subset (subset_univ _) fun l _ hl => ?_
    simp only [mem_insert,mem_singleton,not_or] at hl
    simp [pairVec,hl.1,hl.2]
  rw [h,sum_pair hne]
  simp only [pairVec,ite_true,ite_eq_right hne.symm,Complex.normSq_ofReal,← pow_two,
    Real.sq_sqrt (hd i),mul_pow,Real.sq_sqrt (hd j)]

omit [DecidableEq I] in
theorem high_of_factor {A : Matrix I I ℂ} (x : I → ℂ) {c : ℝ}
    (hc : 0 ≤ c) (hs : c < sq x) (hp : (A-vecMulVec x (star x)).PosSemidef) : High A c x := by
  have hq := (Complex.le_def.mp (hp.dotProduct_mulVec_nonneg x)).1
  rw [Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re,Complex.zero_re] at hq
  have he : (star x ⬝ᵥ vecMulVec x (star x) *ᵥ x).re = sq x * sq x := by
    rw [dotProduct_mulVec,Matrix.vecMul_vecMulVec,smul_dotProduct,smul_eq_mul,
      dot_real,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [High,← sq]
  exact (mul_lt_mul_of_pos_right hs (hc.trans_lt hs)).trans_le (he.ge.trans (sub_nonneg.mp hq))

theorem pulse_high (hd : ∀ i, 0 ≤ d i) (hne : i ≠ j)
    (hj : 0 < d j) (ht : 0 < t) (ht' : t < 1) :
    High (pulse d i j t) (d i) (pairVec d i j t) := by
  apply high_of_factor _ (hd i)
  · rw [pair_size hd hne]
    exact lt_add_of_pos_right _ (mul_pos (sq_pos_of_pos ht) hj)
  · rw [pulse,add_sub_cancel_left]
    exact Matrix.PosSemidef.diagonal fun l => Complex.zero_le_real.mpr (rest_nn hd i j ht ht' l)

end P10.Zero
#print axioms P10.Zero.pulse_data
#print axioms P10.Zero.pulse_high
