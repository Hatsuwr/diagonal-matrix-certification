module

public import P10.TwoEqualize

@[expose] public section

/-! A compression-equalizing dual certificate supported in the left
nullspace of an arbitrary, possibly non-Hermitian answer. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

variable {I : Type} [Fintype I] [DecidableEq I] {J : Matrix I Pair ℂ}

structure Balanced (J : Matrix I Pair ℂ) (B : Matrix I I ℂ) (q b : ℝ)
    (X : Matrix I I ℂ) : Prop where
  nonneg : 0 ≤ b
  le_one : b ≤ 1
  pos : X.PosSemidef
  compl : (1-X).PosSemidef
  kill : X*B = 0
  pair : Jᴴ*X*J = b • (1 : Block)
  cost : q+b ≤ X.trace.re

theorem balance_projector (hJ : Jᴴ*J = 1) {B P : Matrix I I ℂ} (hh : P.IsHermitian)
    (hp : P*P=P) (hk : P*B=0) {q : ℝ} (htr : q+1 ≤ P.trace.re) :
    ∃ (b : ℝ) (X : Matrix I I ℂ), Balanced J B q b X := by
  have hP := proj_psd P hh hp
  obtain ⟨hh',hp'⟩ := comp_proj P hh hp
  have hP' := proj_psd _ hh' hp'
  let C := Jᴴ*P*J
  have hC := hP.conjTranspose_mul_mul_same J
  have hC' := hP'.conjTranspose_mul_mul_same J
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hJ] at hC'
  obtain ⟨b,M,hb₀,hb₁,hM,hy,he,ht⟩ := block_adjust hC hC'
  let R := P*J
  have hr : Rᴴ*R = C := by
    rw [show R = P*J from rfl,conjTranspose_mul,hh.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc Jᴴ P P,hp]
  have hpr : P*R=R := by rw [show R=P*J from rfl,← Matrix.mul_assoc,hp]
  let W := R*M*Rᴴ
  have hw : W.PosSemidef := hM.mul_mul_conjTranspose_same R
  have hpw : P*W = W := by
    unfold W
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hpr]
  have hwp : W*P = W := by
    have h := congrArg Matrix.conjTranspose hpw
    rwa [conjTranspose_mul,hw.isHermitian.eq,hh.eq] at h
  have hdef : (W-W*W).PosSemidef := by
    have he' : W-W*W = R*(M-M*C*M)*Rᴴ := by
      rw [Matrix.mul_sub,Matrix.sub_mul]
      congr 1
      unfold W
      rw [←hr]
      simp only [Matrix.mul_assoc]
    rw [he']
    exact hy.mul_mul_conjTranspose_same _
  refine ⟨b,P-W,hb₀,hb₁,?_,?_,?_,?_,?_⟩
  · have hc := (Matrix.posSemidef_conjTranspose_mul_self (P-W)).add hdef
    rw [conjTranspose_sub,hh.eq,hw.isHermitian.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      hp,hpw,hwp,sub_add_cancel] at hc
    exact hc
  · convert hP'.add hw using 1
    abel
  · have hwb : W*B = 0 := by rw [←hwp,Matrix.mul_assoc,hk,Matrix.mul_zero]
    rw [Matrix.sub_mul,hk,hwb,sub_zero]
  · rw [Matrix.mul_sub,Matrix.sub_mul]
    have hL : Jᴴ*R = C := (Matrix.mul_assoc Jᴴ P J).symm
    have hR : Rᴴ*J = C := by rw [show R=P*J from rfl,conjTranspose_mul,hh.eq]
    rw [show W = R*M*Rᴴ from rfl,← Matrix.mul_assoc Jᴴ,← Matrix.mul_assoc Jᴴ,
      hL,Matrix.mul_assoc _ Rᴴ J,hR]
    exact he
  · have ht' : W.trace = (M*C).trace := by
      rw [show W = R*M*Rᴴ from rfl,Matrix.trace_mul_cycle,hr,Matrix.trace_mul_comm]
    rw [Matrix.trace_sub,ht',Complex.sub_re]
    change (M*C).trace.re ≤ 1-b at ht
    linarith

theorem balance (hJ : Jᴴ*J = 1) {B : Matrix I I ℂ} {r q : ℕ}
    (hr : B.rank ≤ r) (hn : Fintype.card I = r+q+1) :
    ∃ (b : ℝ) (X : Matrix I I ℂ), Balanced J B q b X := by
  obtain ⟨Q,hQ,hB⟩ := range_exists B hr
  obtain ⟨hh,hp⟩ := comp_proj Q hQ.herm hQ.idem
  refine balance_projector hJ hh hp (by rw [Matrix.sub_mul,Matrix.one_mul,hB,sub_self]) ?_
  rw [Matrix.trace_sub,Complex.sub_re,trace_I,Capture.trace_rank Q hQ.idem,hn]
  push_cast
  linarith [Nat.cast_le (α := ℝ) |>.mpr hQ.rk]

end P10.Two
#print axioms P10.Two.balance_projector
#print axioms P10.Two.balance
