module

public import RPC.TraceNormEndpointAdapters

@[expose] public section

/-! Exactness of the projection dual for arbitrary complex outputs.
A finite factorization attains the trace norm. The dual gap splits
as two squared Frobenius norms. This gives the equality case without
any simple-eigenvalue or rank-exactly-r assumptions. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge
open scoped ComplexOrder
namespace P10.Zero

variable {I : Type} [Fintype I] [DecidableEq I]

theorem norm_nn (X : Matrix I I ℂ) : 0 ≤ traceNorm X :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem tail_le_loss (A B : Matrix I I ℂ) {r : ℕ} (hr : B.rank ≤ r) :
    conventionalRankTail r A ≤ traceNorm (A-B) := by
  unfold conventionalRankTail
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨X,_,rfl⟩
    exact norm_nn _
  · exact ⟨B,hr,rfl⟩

theorem norm_psd (A : Matrix I I ℂ) (hA : A.PosSemidef) :
    traceNorm A = A.trace.re := by
  rw [← nuclear_eq_traceNorm,UpperResidual.nuclear_eq_trace_psd A hA]

theorem factors (X : Matrix I I ℂ) :
    ∃ U V : Matrix I I ℂ, X = U*Vᴴ ∧ energyCost U V = traceNorm X := by
  obtain ⟨Y,W,a,ha,htr,hY,_,hW,_,hX⟩ := exists_partial_svd X
  let D := diagR (fun i => Real.sqrt (a i))
  have hD : Dᴴ = D := diagR_star _
  have hDD : D*D = diagR a := diagR_sqrt_sq a ha
  have hPD : supportDiag a*D = D := supportDiag_mul_sqrt a
  have hE1 : (Y*D)ᴴ*(Y*D) = diagR a := by
    calc
      _ = D*(Yᴴ*Y)*D := by simp only [Matrix.conjTranspose_mul,hD,Matrix.mul_assoc]
      _ = _ := by rw [hY,Matrix.mul_assoc,hPD,hDD]
  have hE2 : (W*D)ᴴ*(W*D) = diagR a := by
    calc
      _ = D*(Wᴴ*W)*D := by simp only [Matrix.conjTranspose_mul,hD,Matrix.mul_assoc]
      _ = _ := by rw [hW,mul_one,hDD]
  refine ⟨Y*D,W*D,?_,?_⟩
  · rw [hX,Matrix.conjTranspose_mul,hD,← hDD]
    simp only [Matrix.mul_assoc]
  · rw [energyCost,hE1,hE2,diagR_trace,htr]
    ring

omit [DecidableEq I] in
theorem frob_zero (U : Matrix I I ℂ) (h : (Uᴴ*U).trace.re = 0) : U = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  have hi := (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self U).trace_nonneg).2
  exact Complex.ext h hi.symm

theorem frob_split (Q U : Matrix I I ℂ) (hh : Q.IsHermitian) (hp : Q*Q=Q) :
    (((1-Q)*U)ᴴ*((1-Q)*U)).trace.re + ((Q*U)ᴴ*(Q*U)).trace.re = (Uᴴ*U).trace.re := by
  have hi : (1-Q)ᴴ*(1-Q) = 1-Q := by
    rw [conjTranspose_sub,conjTranspose_one,hh.eq,sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero]
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ _ _,hi,mul_sub,mul_one,
      sub_mul,trace_sub,Complex.sub_re,conjTranspose_mul,hh.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc Uᴴ Q Q,hp,sub_add_cancel]

omit [DecidableEq I] in
theorem cross_exact (U V : Matrix I I ℂ) (he : (U*Vᴴ).trace.re = energyCost U V) :
    U = V := by
  have h : (Uᴴ*V).trace.re = (Vᴴ*U).trace.re := by
    rw [← conjTranspose_conjTranspose (Uᴴ*V)]
    simp only [trace_conjTranspose,Complex.star_def,Complex.conj_re]
    rw [← show (Uᴴ*V)ᴴ = Vᴴ*U by simp,trace_conjTranspose,Complex.star_def,Complex.conj_re]
  rw [trace_mul_comm,energyCost] at he
  apply sub_eq_zero.mp
  apply frob_zero
  rw [conjTranspose_sub,sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub]
  simp only [Complex.sub_re]
  linarith

theorem dual_exact (A B Q : Matrix I I ℂ) (hh : Q.IsHermitian) (hp : Q*Q=Q) (hk : Q*B=B)
    (he : A.trace.re-(Q*A).trace.re = traceNorm (A-B)) :
    Q*A = B ∧ (A-B).PosSemidef := by
  obtain ⟨U,V,hX,hcost⟩ := factors (A-B)
  have h := Capture.cross ((1-Q)*U) V
  have hex : ((1-Q)*U*Vᴴ).trace.re = traceNorm (A-B) := by
    rw [Matrix.mul_assoc,← hX,mul_sub,sub_mul,sub_mul,one_mul,one_mul,hk,sub_self,sub_zero,
      trace_sub,Complex.sub_re,he]
  have hs := frob_split Q U hh hp
  have hn := Capture.nn (Q*U)
  have hz : Q*U = 0 := by
    apply frob_zero
    unfold energyCost at hcost h
    linarith
  have hu : (1-Q)*U = U := by rw [sub_mul,one_mul,hz,sub_zero]
  have hv := cross_exact U V (by rwa [hu,← hcost] at hex)
  constructor
  · have hzero : Q*(A-B) = 0 := by rw [hX,← Matrix.mul_assoc,hz,zero_mul]
    rwa [mul_sub,hk,sub_eq_zero] at hzero
  · rw [hX,hv]
    exact Matrix.posSemidef_self_mul_conjTranspose _

end P10.Zero
#print axioms P10.Zero.factors
#print axioms P10.Zero.dual_exact
