module

public import RPC.SignedCapture
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

open Matrix Finset
open scoped ComplexOrder BigOperators
noncomputable section
namespace Capture
namespace TraceNormBridge

variable {I : Type} [Fintype I] [DecidableEq I]

def diagR (a : I → ℝ) : Matrix I I ℂ :=
  Matrix.diagonal fun i => (a i : ℂ)

omit [Fintype I] in
theorem diagR_star (a : I → ℝ) : (diagR a)ᴴ = diagR a := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [diagR,Matrix.conjTranspose_apply]
  · simp [diagR,Matrix.conjTranspose_apply,hij,Ne.symm hij]

theorem diagR_mul (a b : I → ℝ) :
    diagR a * diagR b = diagR (fun i => a i*b i) := by
  unfold diagR
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp

theorem diagR_trace (a : I → ℝ) : (diagR a).trace.re = ∑ i,a i := by
  rw [Matrix.trace,Complex.re_sum]
  simp [diagR,Matrix.diag_apply]

def supportDiag (a : I → ℝ) : Matrix I I ℂ :=
  diagR (fun i => if a i = 0 then 0 else 1)

theorem supportDiag_mul_self (a : I → ℝ) :
    supportDiag a * supportDiag a = supportDiag a := by
  unfold supportDiag
  rw [diagR_mul]
  congr 1
  funext i
  by_cases h : a i = 0 <;> simp [h]

theorem supportDiag_mul_sigma (a : I → ℝ) :
    supportDiag a * diagR a = diagR a := by
  unfold supportDiag
  rw [diagR_mul]
  congr 1
  funext i
  by_cases h : a i = 0 <;> simp [h]

theorem supportDiag_mul_sqrt (a : I → ℝ) :
    supportDiag a * diagR (fun i => Real.sqrt (a i)) =
      diagR (fun i => Real.sqrt (a i)) := by
  unfold supportDiag
  rw [diagR_mul]
  congr 1
  funext i
  by_cases h : a i = 0 <;> simp [h]

theorem diagR_sqrt_sq (a : I → ℝ) (ha : ∀ i,0 ≤ a i) :
    diagR (fun i => Real.sqrt (a i)) * diagR (fun i => Real.sqrt (a i)) =
      diagR a := by
  rw [diagR_mul]
  congr 1
  funext i
  nlinarith only [Real.sq_sqrt (ha i)]

/-- Partial isometry contraction deduced from actual Capture.contract
    through the range projection, rather than new operator norm APIs. -/
theorem partial_star_contract (Y U P : Matrix I I ℂ)
    (hY : Yᴴ*Y = P) (hYP : Y*P = Y) :
    (((Yᴴ*U)ᴴ)*(Yᴴ*U)).trace.re ≤ (Uᴴ*U).trace.re := by
  let Q := Y*Yᴴ
  have hQh : Qᴴ = Q := by
    simp [Q,Matrix.conjTranspose_mul]
  have hQi : Q*Q = Q := by
    calc
      _ = Y*(Yᴴ*Y)*Yᴴ := by simp [Q,Matrix.mul_assoc]
      _ = Q := by rw [hY,hYP]
  have hch : (1-Q).IsHermitian := by
    change (1-Q)ᴴ = 1-Q
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hQh]
  have hci : (1-Q)*(1-Q) = 1-Q := by
    rw [sub_mul,one_mul,mul_sub,mul_one,hQi,sub_self,sub_zero]
  have hc : (((Q*U)ᴴ)*(Q*U)).trace.re ≤ (Uᴴ*U).trace.re := by
    simpa only [sub_sub_cancel] using Capture.contract (1-Q) U hch hci
  have hE : (Q*U)ᴴ*(Q*U) = (Yᴴ*U)ᴴ*(Yᴴ*U) := by
    calc
      _ = Uᴴ*Q*U := by
        rw [Matrix.conjTranspose_mul,hQh,← Matrix.mul_assoc,
          Matrix.mul_assoc Uᴴ Q Q,hQi]
      _ = _ := by simp [Q,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rwa [hE] at hc

theorem unitary_star_energy (V W : Matrix I I ℂ) (hV : V*Vᴴ = 1) :
    ((Vᴴ*W)ᴴ*(Vᴴ*W)).trace.re = (Wᴴ*W).trace.re := by
  have h : (Vᴴ*W)ᴴ*(Vᴴ*W) = Wᴴ*W := by
    calc
      _ = Wᴴ*(V*Vᴴ)*W := by
        simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = _ := by rw [hV,mul_one]
  rw [h]

/-- The smallest spectral certificate needed for equality with the
    literal variational definition. Y may be nonunitary: only its
    nonzero singular directions need orthonormal columns. -/
theorem nuclear_eq_sum_of_partial_svd (X Y V : Matrix I I ℂ)
    (a : I → ℝ) (ha : ∀ i,0 ≤ a i)
    (hY : Yᴴ*Y = supportDiag a) (hYP : Y*supportDiag a = Y)
    (hVL : Vᴴ*V = 1) (hVR : V*Vᴴ = 1)
    (hX : X = Y*diagR a*Vᴴ) :
    Capture.nuclear X = ∑ i,a i := by
  let D := diagR (fun i => Real.sqrt (a i))
  let S := diagR a
  have hD : Dᴴ = D := diagR_star _
  have hDD : D*D = S := diagR_sqrt_sq a ha
  have hPD : supportDiag a*D = D := supportDiag_mul_sqrt a
  have hPS : supportDiag a*S = S := supportDiag_mul_sigma a
  have hF : X = (Y*D)*(V*D)ᴴ := by
    rw [hX,Matrix.conjTranspose_mul,hD]
    change Y*S*Vᴴ = _
    rw [← hDD]
    simp only [Matrix.mul_assoc]
  have hE1 : (Y*D)ᴴ*(Y*D) = S := by
    calc
      _ = D*(Yᴴ*Y)*D := by
        simp only [Matrix.conjTranspose_mul,hD,Matrix.mul_assoc]
      _ = _ := by rw [hY,Matrix.mul_assoc,hPD,hDD]
  have hE2 : (V*D)ᴴ*(V*D) = S := by
    calc
      _ = D*(Vᴴ*V)*D := by
        simp only [Matrix.conjTranspose_mul,hD,Matrix.mul_assoc]
      _ = _ := by rw [hVL,mul_one,hDD]
  have hCost : Capture.energyCost (Y*D) (V*D) = ∑ i,a i := by
    unfold Capture.energyCost
    have hstr : S.trace.re = ∑ i,a i := diagR_trace a
    rw [hE1,hE2,hstr]
    ring
  have hTrace : (Yᴴ*X*V).trace.re = ∑ i,a i := by
    have he : Yᴴ*X*V = S := by
      calc
        _ = (Yᴴ*Y)*S*(Vᴴ*V) := by
          rw [hX]
          simp [S,Matrix.mul_assoc]
        _ = _ := by rw [hY,hPS,hVL,mul_one]
    rw [he]
    exact diagR_trace _
  apply le_antisymm
  · rw [← hCost]
    unfold Capture.nuclear
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro x ⟨U,W,_,rfl⟩
      unfold Capture.energyCost
      exact div_nonneg (add_nonneg (Capture.nn U) (Capture.nn W)) (by norm_num)
    · exact ⟨Y*D,V*D,hF,rfl⟩
  · unfold Capture.nuclear
    apply le_csInf
    · exact ⟨Capture.energyCost (Y*D) (V*D),Y*D,V*D,hF,rfl⟩
    rintro x ⟨U,W,hUW,rfl⟩
    have h := Capture.cross (Yᴴ*U) (Vᴴ*W)
    have hTr : ((Yᴴ*U)*(Vᴴ*W)ᴴ).trace.re = ∑ i,a i := by
      have he : (Yᴴ*U)*(Vᴴ*W)ᴴ = Yᴴ*X*V := by
        rw [hUW]
        simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      rw [he]
      exact hTrace
    rw [hTr] at h
    have hEU := partial_star_contract Y U (supportDiag a) hY hYP
    have hEW := unitary_star_energy V W hVR
    unfold Capture.energyCost at h ⊢
    linarith

/-- Exact conventional trace/nuclear norm, using only the Hermitian
    spectrum of XᴴX. The eigenvalue order is immaterial to the sum. -/
def traceNorm (X : Matrix I I ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self X).isHermitian.eigenvalues i)

/-- Actual spectral construction; inverse at zero is zero in ℝ.
    No square-root matrix existence or SVD API is assumed. -/
theorem exists_partial_svd (X : Matrix I I ℂ) :
    ∃ (Y V : Matrix I I ℂ) (a : I → ℝ),
      (∀ i,0 ≤ a i) ∧ (∑ i,a i)=traceNorm X ∧
      Yᴴ*Y=supportDiag a ∧ Y*supportDiag a=Y ∧
      Vᴴ*V=1 ∧ V*Vᴴ=1 ∧ X=Y*diagR a*Vᴴ := by
  classical
  let hG := Matrix.posSemidef_conjTranspose_mul_self X
  let h := hG.isHermitian
  let V : Matrix I I ℂ := h.eigenvectorUnitary
  let a : I → ℝ := fun i => Real.sqrt (h.eigenvalues i)
  let S := diagR a
  let T := diagR (fun i => (a i)⁻¹)
  let P := supportDiag a
  let B := X*V
  let Y := B*T
  have ha (i : I) : 0 ≤ a i := Real.sqrt_nonneg _
  have hVL : Vᴴ*V = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hVR : V*Vᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hS2 : S*S = diagR h.eigenvalues := by
    unfold S
    rw [diagR_mul]
    congr 1
    funext i
    dsimp [a]
    nlinarith only [Real.sq_sqrt (hG.eigenvalues_nonneg i)]
  have he : Xᴴ*X = V*(S*S)*Vᴴ := by
    rw [hS2]
    simpa [V,diagR,Unitary.conjStarAlgAut_apply,Function.comp_def,
      Matrix.star_eq_conjTranspose] using h.spectral_theorem
  have hB : Bᴴ*B = S*S := by
    calc
      _ = Vᴴ*(Xᴴ*X)*V := by simp [B,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = (Vᴴ*V)*(S*S)*(Vᴴ*V) := by
        rw [he]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVL,one_mul,mul_one]
  have hTS : T*S = P := by
    unfold T S P supportDiag
    rw [diagR_mul]
    congr 1
    funext i
    by_cases hi : a i = 0 <;> simp [hi]
  have hST : S*T = P := by
    unfold T S P supportDiag
    rw [diagR_mul]
    congr 1
    funext i
    by_cases hi : a i = 0 <;> simp [hi]
  have hTP : T*P = T := by
    unfold T P supportDiag
    rw [diagR_mul]
    congr 1
    funext i
    by_cases hi : a i = 0 <;> simp [hi]
  have hPP : P*P = P := supportDiag_mul_self a
  have hY : Yᴴ*Y = P := by
    calc
      _ = T*(Bᴴ*B)*T := by
        unfold Y
        simp only [Matrix.conjTranspose_mul,show Tᴴ=T from diagR_star _,Matrix.mul_assoc]
      _ = (T*S)*(S*T) := by rw [hB]; simp only [Matrix.mul_assoc]
      _ = P := by rw [hTS,hST,hPP]
  have hYP : Y*P = Y := by
    unfold Y
    rw [Matrix.mul_assoc,hTP]
  have hzero (i : I) (hi : a i = 0) (j : I) : B j i = 0 := by
    have hs : (∑ j,Complex.normSq (B j i)) = 0 := by
      calc
        _ = ((Bᴴ*B) i i).re := by
          rw [Matrix.mul_apply,Complex.re_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [Matrix.conjTranspose_apply,mul_comm,Complex.star_def,
            Complex.mul_conj,Complex.ofReal_re]
        _ = 0 := by
          rw [hB]
          change ((diagR a*diagR a) i i).re = 0
          rw [diagR_mul]
          simp [diagR,hi]
    have hle := Finset.single_le_sum
      (s := Finset.univ) (f := fun k => Complex.normSq (B k i))
      (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    rw [hs] at hle
    have hz := le_antisymm hle (Complex.normSq_nonneg (B j i))
    exact Complex.normSq_eq_zero.mp hz
  have hBP : B*P = B := by
    ext i j
    unfold P supportDiag diagR
    rw [Matrix.mul_diagonal]
    by_cases hj : a j = 0
    · simp [hj,hzero j hj i]
    · simp [hj]
  have hX : X = Y*S*Vᴴ := by
    calc
      X = B*Vᴴ := by unfold B; rw [Matrix.mul_assoc,hVR,mul_one]
      _ = (B*P)*Vᴴ := by rw [hBP]
      _ = (Y*S)*Vᴴ := by unfold Y; rw [Matrix.mul_assoc B T S,hTS]
  exact ⟨Y,V,a,ha,rfl,hY,hYP,hVL,hVR,hX⟩

theorem nuclear_eq_traceNorm (X : Matrix I I ℂ) :
    Capture.nuclear X = traceNorm X := by
  obtain ⟨Y,V,a,ha,hs,hY,hYP,hVL,hVR,hX⟩ := exists_partial_svd X
  rw [nuclear_eq_sum_of_partial_svd X Y V a ha hY hYP hVL hVR hX,hs]

end TraceNormBridge
end Capture

#print axioms Capture.TraceNormBridge.nuclear_eq_sum_of_partial_svd
#print axioms Capture.TraceNormBridge.exists_partial_svd
#print axioms Capture.TraceNormBridge.nuclear_eq_traceNorm
