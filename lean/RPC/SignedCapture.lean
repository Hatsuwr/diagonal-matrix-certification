module

public import RPC.Stop
public import RPC.Nystrom
public import Mathlib.LinearAlgebra.Trace
public import RPC.Start111

@[expose] public section
/- Exact Rademacher polynomials and finite signed matrix capture.
   The sums below are unnormalized, including zero-probability events. -/
open Matrix Finset Function
open scoped ComplexOrder
noncomputable section
namespace Capture
variable {I : Type} [Fintype I] [DecidableEq I]

def sgn (s : I → Bool) (i : I) : ℝ := if s i then 1 else -1

omit [Fintype I] [DecidableEq I] in
theorem sign_sq (s : I → Bool) (i : I) : sgn s i ^ 2 = 1 := by
  unfold sgn; split <;> norm_num

def flip (i : I) (s : I → Bool) := update s i (!(s i))

omit [Fintype I] in
theorem at_flip (i : I) (s : I → Bool) : sgn (flip i s) i = -sgn s i := by
  cases h : s i <;> simp [sgn,flip,h]

omit [Fintype I] in
theorem away {i j : I} (s : I → Bool) (h : j ≠ i) :
    sgn (flip i s) j = sgn s j := by simp [sgn,flip,h]

theorem odd_sum (i : I) (f : (I → Bool) → ℝ) (h : ∀ s, f (flip i s) = -f s) :
    ∑ s, f s = 0 := by
  have inv : Involutive (flip i) := by intro s; simp [flip,update_idem]
  let e : (I → Bool) ≃ (I → Bool) := ⟨flip i,flip i,inv,inv⟩
  have he := e.sum_comp f
  change ∑ s,f (flip i s) = ∑ s,f s at he
  simp_rw [h,Finset.sum_neg_distrib] at he
  linarith

theorem four (i j k l : I) (hi : i ≠ j) (hk : k ≠ l) :
    (∑ s : I → Bool,sgn s i*sgn s j*(sgn s k*sgn s l)) =
     (if i=k ∧ j=l then (Fintype.card (I → Bool):ℝ) else 0)+
     (if i=l ∧ j=k then (Fintype.card (I → Bool):ℝ) else 0) := by
  have hsame (s : I → Bool) : sgn s i*sgn s j*(sgn s i*sgn s j) = 1 := by
    rw [← sq,mul_pow,sign_sq,sign_sq,mul_one]
  by_cases ha : i=k
  · subst k
    by_cases hb : j=l
    · subst l; simp [hsame,hi]
    simp only [hb,hi.symm,and_false,ite_false,add_zero]
    apply odd_sum j
    intro s
    rw [at_flip,away s hi,away s (Ne.symm hb)]
    ring
  by_cases hb : i=l
  · subst l
    by_cases hc : j=k
    · subst k
      have hs (s : I → Bool) : sgn s i*sgn s j*(sgn s j*sgn s i) = 1 := by
        rw [mul_comm (sgn s j) (sgn s i),hsame]
      simp [hs,hi]
    simp only [ha,hc,and_false,false_and,ite_false,add_zero]
    apply odd_sum j
    intro s
    rw [at_flip,away s hi,away s (Ne.symm hc)]
    ring
  simp only [ha,hb,false_and,ite_false,add_zero]
  apply odd_sum i
  intro s
  rw [at_flip,away s hi.symm,away s (Ne.symm ha),away s (Ne.symm hb)]
  ring

def poly (c : I → I → ℝ) (s : I → Bool) := ∑ i,∑ j,c i j*(sgn s i*sgn s j)

theorem center (c : I → I → ℝ) (hz : ∀ i,c i i = 0) :
    (∑ s,poly c s) = 0 := by
  unfold poly
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  by_cases h : i=j
  · subst j; simp [hz]
  apply odd_sum i
  intro s
  rw [at_flip,away s (Ne.symm h)]
  ring

theorem correlate (c : I → I → ℝ) (hz : ∀ i,c i i = 0) (i j : I) (hi : i ≠ j) :
    (∑ s,sgn s i*sgn s j*poly c s) =
      (Fintype.card (I → Bool):ℝ)*(c i j+c j i) := by
  have h (k l : I) : (∑ s : I → Bool,sgn s i*sgn s j*(c k l*(sgn s k*sgn s l))) =
      (if i=k ∧ j=l then (Fintype.card (I → Bool):ℝ)*c i j else 0)+
      (if j=k ∧ i=l then (Fintype.card (I → Bool):ℝ)*c j i else 0) := by
    by_cases he : k=l
    · subst l
      have hn : ¬(i=k ∧ j=k) := fun h => hi (h.1.trans h.2.symm)
      simp [hz,hn,show ¬(j=k ∧ i=k) from fun hh => hn hh.symm]
    simp_rw [mul_left_comm (sgn _ i*sgn _ j) (c k l),← Finset.mul_sum,four i j k l hi he]
    by_cases e : i=k ∧ j=l
    · obtain ⟨rfl,rfl⟩ := e; simp [hi,mul_comm]
    by_cases e' : j=k ∧ i=l
    · obtain ⟨rfl,rfl⟩ := e'; simp [hi,mul_comm]
    simp [e,e',show ¬(i=l ∧ j=k) from fun hh => e' hh.symm]
  unfold poly
  simp only [Finset.mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext k
    rw [sum_comm]
  simp only [h,Finset.sum_add_distrib]
  simp [ite_and,mul_add]

theorem second (c : I → I → ℝ) (hz : ∀ i,c i i = 0) (hs : ∀ i j,c i j = c j i) :
    (∑ s,poly c s ^ 2) =
      (Fintype.card (I → Bool):ℝ)*(2*∑ i,∑ j,c i j ^ 2) := by
  have eq (s : I → Bool) : poly c s ^ 2 =
      ∑ i,∑ j,c i j*(sgn s i*sgn s j*poly c s) := by
    rw [sq]
    conv_lhs => lhs; unfold poly
    simp only [Finset.sum_mul,mul_assoc]
  simp_rw [eq]
  rw [sum_comm]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  by_cases he : i=j
  · subst j; simp [hz]
  rw [correlate c hz i j he,hs j i]
  ring

variable {C : Type} [DecidableEq C]
def amp (d : I → ℝ) (s : I → Bool) (i : I) := Real.sqrt (d i)*sgn s i

def gram (d : I → ℝ) (L : I → C) (s : I → Bool) : Matrix I I ℂ :=
  Matrix.of fun i j => if L i = L j then ((amp d s i * amp d s j : ℝ) : ℂ) else 0

omit [Fintype I] [DecidableEq I] in
theorem positive [Fintype C] (d : I → ℝ) (L : I → C) (s : I → Bool) :
    (gram d L s).PosSemidef := by
  let M : Matrix C I ℂ := Matrix.of fun c i => if c = L i then (amp d s i : ℂ) else 0
  have eq : gram d L s = Mᴴ * M := by
    ext i j
    by_cases h : L i = L j
    · simp [gram,M,Matrix.mul_apply,apply_ite,ite_mul,h]
    · simp [gram,M,Matrix.mul_apply,apply_ite,ite_mul,h,Ne.symm h]
  rw [eq]
  exact Matrix.posSemidef_conjTranspose_mul_self M

omit [Fintype I] [DecidableEq I] in
theorem fixed_diag (d : I → ℝ) (hd : ∀ i,0 ≤ d i) (L : I → C) (s : I → Bool) (i : I) :
    gram d L s i i = d i := by
  have eq : amp d s i * amp d s i = d i := by
    rw [← sq,amp,mul_pow,Real.sq_sqrt (hd i),sign_sq,mul_one]
  simp only [gram,Matrix.of_apply,ite_true,eq]

def coeff (Q : Matrix I I ℂ) (d : I → ℝ) (L : I → C) (i j : I) :=
  if i ≠ j ∧ L i=L j then (Q i j).re*Real.sqrt (d i)*Real.sqrt (d j) else 0

omit [Fintype I] in
theorem symm (Q : Matrix I I ℂ) (hh : Q.IsHermitian) (d : I → ℝ) (L : I → C) (i j : I) :
    coeff Q d L i j = coeff Q d L j i := by
  have hr := congrArg Complex.re (hh.apply i j)
  simp at hr
  unfold coeff
  simp only [ne_comm (a:=j) (b:=i),eq_comm (a:=L j) (b:=L i),hr]
  split <;> ring

def diagMass (Q : Matrix I I ℂ) (d : I → ℝ) := ∑ i, d i * (Q i i).re

theorem expand (Q : Matrix I I ℂ) (d : I → ℝ) (hd : ∀ i,0 ≤ d i) (L : I → C)
    (s : I → Bool) :
    (Q * gram d L s).trace.re = diagMass Q d + poly (coeff Q d L) s := by
  unfold diagMass poly
  rw [Matrix.trace, Complex.re_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  have eq (j : I) : (Q i j * gram d L s j i).re =
      (if i=j then d i * (Q i i).re else 0) + coeff Q d L i j * (sgn s i * sgn s j) := by
    by_cases h : i=j
    · subst j
      simp [fixed_diag d hd L,coeff,mul_comm]
    by_cases e : L i=L j
    · simp [gram,coeff,amp,h,e]
      ring
    · simp [gram,coeff,h,e,Ne.symm e]
  simp_rw [eq,sum_add_distrib]
  simp

omit [DecidableEq I] in
theorem row_energy (Q : Matrix I I ℂ) (hh : Q.IsHermitian) (hp : Q * Q = Q) (i : I) :
    (∑ j,Complex.normSq (Q i j)) = (Q i i).re := by
  have h := congrArg (fun M : Matrix I I ℂ => (M i i).re) hp
  rw [Matrix.mul_apply,Complex.re_sum] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro j _
  rw [← hh.apply j i,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]

theorem energy (Q : Matrix I I ℂ) (hh : Q.IsHermitian) (hp : Q * Q = Q)
    (d : I → ℝ) (hd : ∀ i,0 ≤ d i) (L : I → C) {η : ℝ} (he : ∀ i,d i ≤ η) :
    (∑ i,∑ j,coeff Q d L i j ^ 2) ≤ η * diagMass Q d := by
  unfold diagMass
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← row_energy Q hh hp i,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have hq : (Q i j).re^2 ≤ Complex.normSq (Q i j) := by
    rw [Complex.normSq_apply];nlinarith [sq_nonneg (Q i j).im]
  have hz := (hd j).trans (he j)
  unfold coeff
  split
  · rw [mul_pow,mul_pow,Real.sq_sqrt (hd i),Real.sq_sqrt (hd j)]
    calc
      _ ≤ Complex.normSq (Q i j)*d i*η :=
          mul_le_mul (mul_le_mul_of_nonneg_right hq (hd i)) (he j) (hd j)
            (mul_nonneg (Complex.normSq_nonneg _) (hd i))
      _ = _ := by ring
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hz (mul_nonneg (hd i) (Complex.normSq_nonneg _))

/-- Mean and second moment of the actual captured trace, conditional on
    the entire coloring. Each unmarked site may be given a private color. -/
theorem moments (Q : Matrix I I ℂ) (hh : Q.IsHermitian) (hp : Q * Q = Q)
    (d : I → ℝ) (hd : ∀ i,0 ≤ d i) (L : I → C) {η : ℝ} (he : ∀ i,d i ≤ η) :
    (∑ s,(Q * gram d L s).trace.re) = (Fintype.card (I → Bool):ℝ)*diagMass Q d ∧
    (∑ s,((Q * gram d L s).trace.re-diagMass Q d)^2) ≤
      (Fintype.card (I → Bool):ℝ)*(2*(η*diagMass Q d)) := by
  have hz (i : I) : coeff Q d L i i = 0 := by simp [coeff]
  simp_rw [expand Q d hd L,add_sub_cancel_left]
  constructor
  · rw [sum_add_distrib,center _ hz,add_zero,sum_const,card_univ,nsmul_eq_mul]
  · rw [second _ hz (symm Q hh d L)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (energy Q hh hp d hd L he) (by norm_num)) (by positivity)

/-- One-sided second moment estimate, including the strict boundary. -/
theorem one_side {Ω : Type} [Fintype Ω]
    (X : Ω → ℝ) {v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t) (hX : ∑ s,X s = 0)
    (h2 : ∑ s,(X s)^2 ≤ (Fintype.card Ω:ℝ)*v) :
    (∑ s,if t ≤ X s then (1:ℝ) else 0) * (v+t^2) ≤ (Fintype.card Ω:ℝ)*v := by
  have ha : 0 < v+t^2 := by positivity
  apply (mul_le_mul_iff_left₀ ha).mp
  rw [mul_assoc,← sq,Finset.sum_mul]
  calc
    _ ≤ ∑ s,(t^2*(X s)^2 + 2*t*v*X s + v^2) := by
      apply sum_le_sum
      intro s _
      split
      next h =>
        rw [one_mul]
        have hx : v+t^2 ≤ t*X s+v := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ t*X s+v+(v+t^2) by linarith)]
      next => rw [zero_mul]; nlinarith [sq_nonneg (t*X s+v)]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hX,
        sum_const,card_univ,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]

theorem conditional_tail (Q : Matrix I I ℂ) (hh : Q.IsHermitian) (hp : Q * Q = Q)
    (d : I → ℝ) (hd : ∀ i,0 ≤ d i) (L : I → C) {η t : ℝ} (he : ∀ i,d i ≤ η)
    (ht : 0 < t) :
    (∑ s,if t ≤ (Q * gram d L s).trace.re-diagMass Q d then (1:ℝ) else 0) *
      (2*(η*diagMass Q d)+t^2) ≤ (Fintype.card (I → Bool):ℝ)*(2*(η*diagMass Q d)) := by
  obtain ⟨h1,h2⟩ := moments Q hh hp d hd L he
  have hn := le_trans (sum_nonneg (s:=univ) (fun i _ =>
      sum_nonneg (s:=univ) fun j _ => sq_nonneg (coeff Q d L i j))) (energy Q hh hp d hd L he)
  refine one_side _ (by positivity) ht ?_ h2
  rw [sum_sub_distrib,h1,sum_const,card_univ,nsmul_eq_mul,sub_self]

/-- Variational nuclear norm, via the sum of the factor energies.
    Square factors suffice, even for singular and non-Hermitian inputs. -/
def energyCost (U V : Matrix I I ℂ) : ℝ :=
  ((Uᴴ*U).trace.re + (Vᴴ*V).trace.re)/2

def nuclear (X : Matrix I I ℂ) : ℝ :=
  sInf {x | ∃ U V : Matrix I I ℂ, X = U * Vᴴ ∧ x = energyCost U V}

omit [DecidableEq I] in
theorem nn (U : Matrix I I ℂ) : 0 ≤ (Uᴴ*U).trace.re := by
  simpa using (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self U).trace_nonneg).1

omit [DecidableEq I] in
theorem cross (U V : Matrix I I ℂ) : (U * Vᴴ).trace.re ≤ energyCost U V := by
  have hh := nn (U-V)
  rw [conjTranspose_sub,sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub] at hh
  have h : (Uᴴ*V).trace.re = (Vᴴ*U).trace.re := by
    rw [← conjTranspose_conjTranspose (Uᴴ*V)]
    simp only [trace_conjTranspose,Complex.star_def,Complex.conj_re]
    rw [← show (Uᴴ*V)ᴴ = Vᴴ*U by simp,trace_conjTranspose,Complex.star_def,Complex.conj_re]
  rw [trace_mul_comm]
  unfold energyCost
  simp only [Complex.sub_re] at hh
  linarith

theorem contract (Q U : Matrix I I ℂ) (hh : Q.IsHermitian) (hp : Q*Q = Q) :
    (((1-Q)*U)ᴴ*((1-Q)*U)).trace.re ≤ (Uᴴ*U).trace.re := by
  have h := nn (Q*U)
  rw [conjTranspose_mul,hh.eq,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ Q Q,hp] at h
  have hi : (1-Q)ᴴ*(1-Q) = 1-Q := by
    rw [conjTranspose_sub,conjTranspose_one,hh.eq,sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero]
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ _ _,hi,mul_sub,mul_one,
      sub_mul,trace_sub,Complex.sub_re]
  linarith

theorem dual (A B Q : Matrix I I ℂ) (hh : Q.IsHermitian) (hp : Q*Q = Q) (hk : Q*B = B) :
    A.trace.re - (Q*A).trace.re ≤ nuclear (A-B) := by
  apply le_csInf
  · exact ⟨energyCost (A-B) 1,A-B,1,by simp,rfl⟩
  rintro x ⟨U,V,hX,rfl⟩
  have h := cross ((1-Q)*U) V
  rw [Matrix.mul_assoc,← hX,mul_sub,sub_mul,sub_mul,one_mul,one_mul,hk,sub_self,sub_zero,
      trace_sub,Complex.sub_re] at h
  exact h.trans (div_le_div_of_nonneg_right (add_le_add_left (contract Q U hh hp) _) (by norm_num))

omit [DecidableEq I] in
theorem trace_rank (Q : Matrix I I ℂ) (hp : Q*Q=Q) : Q.trace.re = Q.rank := by
  have h : IsIdempotentElem Q.mulVecLin := by
    change Q.mulVecLin.comp Q.mulVecLin = _
    rw [← Matrix.mulVecLin_mul,hp]
  have hh := (LinearMap.IsIdempotentElem.isProj_range _ h).trace
  rw [Matrix.trace_mulVecLin_eq] at hh
  rw [hh,Complex.natCast_re,Matrix.finrank_range_mulVecLin]

omit [DecidableEq I] in
theorem qinterval (Q : Matrix I I ℂ) (hh : Q.IsHermitian) (hp : Q*Q=Q)
    (i : I) : 0 ≤ (Q i i).re ∧ (Q i i).re ≤ 1 := by
  have h := row_energy Q hh hp i
  have ht := single_le_sum (f:=fun j => Complex.normSq (Q i j)) (s:=univ)
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)
  rw [h,Complex.normSq_apply] at ht
  constructor <;> nlinarith [sq_nonneg (Q i i).im]

theorem top_mass (Q : Matrix I I ℂ) (hh : Q.IsHermitian) (hp : Q*Q=Q)
    (d : I → ℝ) (S : Finset I) (hk : Q.rank ≤ S.card)
    (t : ℝ) (ht : 0 ≤ t) (hi : ∀ i ∈ S, t ≤ d i) (ho : ∀ i ∉ S,d i ≤ t) :
    diagMass Q d ≤ ∑ i ∈ S,d i := by
  have htr : (∑ i,(Q i i).re) ≤ (S.card:ℝ) := by
    have h := trace_rank Q hp
    rw [Matrix.trace,Complex.re_sum] at h
    simp only [Matrix.diag_apply] at h
    rw [h]
    exact Nat.cast_le.mpr hk
  calc
    _ ≤ ∑ i, (t*(Q i i).re+(if i ∈ S then d i-t else 0)) := by
      apply sum_le_sum
      intro i _
      have hq := qinterval Q hh hp i
      split
      next h => nlinarith [hi i h]
      next h => nlinarith [ho i h]
    _ = t*(∑ i,(Q i i).re)+(∑ i ∈ S,d i)-(S.card:ℝ)*t := by
      rw [sum_add_distrib,← Finset.mul_sum,← sum_filter]
      simp [sum_sub_distrib]
      ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left htr ht]

theorem joint (A B Q : Matrix I I ℂ) (hh : Q.IsHermitian) (hp : Q*Q=Q) (hk : Q*B=B)
    (tr : A.trace.re=1) (d : I → ℝ) (S : Finset I) (hr : Q.rank ≤ S.card)
    (t : ℝ) (ht : 0 ≤ t) (hi : ∀ i ∈ S, t ≤ d i) (ho : ∀ i ∉ S,d i ≤ t) :
    1-(Q*A).trace.re ≤ nuclear (A-B) ∧ diagMass Q d ≤ ∑ i ∈ S,d i := by
  exact ⟨by simpa [tr] using dual A B Q hh hp hk,top_mass Q hh hp d S hr t ht hi ho⟩

open RPC.Application in
theorem projector (B : Matrix I I ℂ) :
    ∃ Q : Matrix I I ℂ, Q.IsHermitian ∧ Q*Q=Q ∧ Q*B=B ∧ Q.rank ≤ B.rank := by
  have h := Matrix.posSemidef_conjTranspose_mul_self B
  let T := dagger h
  let Q := B*T*Bᴴ
  have hb : Q*B=B := by
    unfold Q
    rw [Matrix.mul_assoc]
    exact RPC.Application.span B T (penrose h).1
  refine ⟨Q,?_,?_,hb,?_⟩
  · exact ((dagger_psd h).mul_mul_conjTranspose_same B).1
  · change Q * (B*T*Bᴴ) = Q
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hb]
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)

omit [DecidableEq I] in
theorem trace_one (d : I → ℝ) (hd : ∀ i,0 ≤ d i) (h1 : ∑ i,d i = 1)
    (L : I → C) (s : I → Bool) : (gram d L s).trace.re = 1 := by
  rw [Matrix.trace,Complex.re_sum]
  simpa only [Matrix.diag_apply,fixed_diag d hd L,Complex.ofReal_re] using h1

/-- Actual finite signed Gram matrix, arbitrary complex reconstruction.
    No assumptions of Hermitian or positive output. Ties count as success. -/
theorem arbitrary (B : Matrix I I ℂ) (d : I → ℝ) (hd : ∀ i,0 ≤ d i)
    (h1 : ∑ i,d i = 1) (L : I → C) (S : Finset I) (hr : B.rank ≤ S.card)
    (q : ℝ) (hq : 0 ≤ q) (hi : ∀ i ∈ S, q ≤ d i) (ho : ∀ i ∉ S,d i ≤ q)
    {η t : ℝ} (hη : 0 ≤ η) (he : ∀ i,d i ≤ η) (ht : 0 < t) :
    (∑ s : I → Bool, if nuclear (gram d L s-B) ≤ 1-(∑ i ∈ S,d i)-t then (1:ℝ) else 0) *
      (2*(η*(∑ i ∈ S,d i))+t^2) ≤ (Fintype.card (I → Bool):ℝ)*(2*(η*(∑ i ∈ S,d i))) := by
  obtain ⟨Q,hh,hp,hb,hs⟩ := projector B
  have hc := top_mass Q hh hp d S (hs.trans hr) q hq hi ho
  let X := fun s : I → Bool => (Q * gram d L s).trace.re - diagMass Q d
  let v := 2*(η*(∑ i ∈ S,d i))
  have hv : 0 ≤ v := mul_nonneg (by norm_num) (mul_nonneg hη (sum_nonneg fun i _ => hd i))
  obtain ⟨hx,h2⟩ := moments Q hh hp d hd L he
  have hx0 : ∑ s,X s = 0 := by
    unfold X
    rw [sum_sub_distrib,hx,sum_const,card_univ,nsmul_eq_mul,sub_self]
  refine le_trans ?_ (one_side X hv ht hx0 (h2.trans ?_))
  · apply mul_le_mul_of_nonneg_right _ (add_nonneg hv (sq_nonneg t))
    apply sum_le_sum
    intro s _
    split
    next h =>
      have hd' := dual (gram d L s) B Q hh hp hb
      rw [trace_one d hd h1 L s] at hd'
      have hh' : t ≤ X s := by unfold X; linarith
      rw [ite_eq_left hh']
    next => split <;> norm_num
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hη) (by norm_num)

end Capture
#print axioms Capture.projector
#print axioms Capture.trace_one
#print axioms Capture.arbitrary
#print axioms Capture.cross
#print axioms Capture.contract
#print axioms Capture.dual
#print axioms Capture.trace_rank
#print axioms Capture.qinterval
#print axioms Capture.top_mass
#print axioms Capture.joint
#print axioms Capture.positive
#print axioms Capture.fixed_diag
#print axioms Capture.four
#print axioms Capture.center
#print axioms Capture.second
#print axioms Capture.expand
#print axioms Capture.row_energy
#print axioms Capture.energy
#print axioms Capture.moments
#print axioms Capture.one_side
#print axioms Capture.conditional_tail
