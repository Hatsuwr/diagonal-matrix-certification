module

public import P10.ZeroDual

@[expose] public section

/-! Projection control of the variational rank tail, with its exact
equality conditions. The capture test needs no choice of a maximizing
eigenbasis and no spectral gap. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge
open scoped ComplexOrder
namespace P10.Zero

variable {I : Type} [Fintype I] [DecidableEq I]

structure Proj (r : ℕ) (Q : Matrix I I ℂ) : Prop where
  herm : Q.IsHermitian
  idem : Q*Q=Q
  rk : Q.rank ≤ r

def Success (r : ℕ) (A B : Matrix I I ℂ) : Prop :=
  traceNorm (A-B) ≤ conventionalRankTail r A

theorem root_psd (A : Matrix I I ℂ) (hA : A.PosSemidef) :
    ∃ S : Matrix I I ℂ, Sᴴ = S ∧ S*S = A := by
  let h := hA.isHermitian
  let V : Matrix I I ℂ := h.eigenvectorUnitary
  let D := diagR (fun i => Real.sqrt (h.eigenvalues i))
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hD : Dᴴ = D := diagR_star _
  have hDD : D * D = diagR h.eigenvalues :=
    diagR_sqrt_sq h.eigenvalues (fun j => hA.eigenvalues_nonneg j)
  have he : A = V * diagR h.eigenvalues * Vᴴ := by
    simpa [V,diagR,Unitary.conjStarAlgAut_apply,Function.comp_def,
      Matrix.star_eq_conjTranspose] using h.spectral_theorem
  refine ⟨V*D*Vᴴ,?_,?_⟩
  · simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hD,Matrix.mul_assoc]
  · calc
      _ = V*D*(Vᴴ*V)*D*Vᴴ := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hV,mul_one,Matrix.mul_assoc V D D,hDD,← he]

theorem upper_by_projector (A Q : Matrix I I ℂ) (hA : A.PosSemidef)
    {r : ℕ} (hq : Proj r Q) :
    conventionalRankTail r A ≤ A.trace.re - (Q*A).trace.re := by
  obtain ⟨S,hS,hSS⟩ := root_psd A hA
  let B := S*Q*Sᴴ
  have hB : B.rank ≤ r :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hq.rk)
  have hq' : (1-Q)ᴴ*(1-Q) = 1-Q := by
    rw [conjTranspose_sub,conjTranspose_one,hq.herm.eq,sub_mul,one_mul,mul_sub,mul_one,
      hq.idem,sub_self,sub_zero]
  have hres : (A-B).PosSemidef := by
    have hl : (1-Q).PosSemidef := hq' ▸ (Matrix.posSemidef_conjTranspose_mul_self (1-Q))
    have he : A-B = S*(1-Q)*Sᴴ := by rw [mul_sub,mul_one,sub_mul,hS,hSS]; simp [B,hS]
    rw [he]
    exact hl.mul_mul_conjTranspose_same S
  have htr : B.trace = (Q*A).trace := by
    rw [show B = S*(Q*Sᴴ) from Matrix.mul_assoc _ _ _,Matrix.trace_mul_comm,
      Matrix.mul_assoc,hS,hSS]
  have h := tail_le_loss A B hB
  rwa [norm_psd _ hres,Matrix.trace_sub,htr,Complex.sub_re] at h

theorem projection_dual (A B Q : Matrix I I ℂ) {r : ℕ} (hq : Proj r Q) (hb : Q*B=B) :
    A.trace.re - (Q*A).trace.re ≤ traceNorm (A-B) := by
  rw [← nuclear_eq_traceNorm]
  exact Capture.dual A B Q hq.herm hq.idem hb

theorem range_exists (B : Matrix I I ℂ) {r : ℕ} (hr : B.rank ≤ r) :
    ∃ Q, Proj r Q ∧ Q*B=B := by
  obtain ⟨Q,hh,hp,hb,hk⟩ := Capture.projector B
  exact ⟨Q,⟨hh,hp,hk.trans hr⟩,hb⟩

/-- An arbitrary output that attains the exact rank-r error is forced to
be a PSD spectral compression, possibly of rank less than r. -/
theorem success_structure (A B Q : Matrix I I ℂ) (hA : A.PosSemidef)
    {r : ℕ} (hq : Proj r Q) (hb : Q*B=B) (hs : Success r A B) :
    Q*A = B ∧ A*Q = B ∧ (A-B).PosSemidef ∧ B.PosSemidef ∧
      A.trace.re - (Q*A).trace.re = conventionalRankTail r A := by
  have hu := upper_by_projector A Q hA hq
  have hl := projection_dual A B Q hq hb
  have he := le_antisymm hl (hs.trans hu)
  obtain ⟨hqa,hres⟩ := dual_exact A B Q hq.herm hq.idem hb he
  have hbh : B.IsHermitian := by
    have h := hres.isHermitian.eq
    rwa [conjTranspose_sub,hA.isHermitian.eq,sub_right_inj] at h
  have haq : A*Q = B := by
    have h := congrArg Matrix.conjTranspose hqa
    rwa [conjTranspose_mul,hA.isHermitian.eq,hq.herm.eq,hbh.eq] at h
  have hB : B.PosSemidef := by
    have h := hA.mul_mul_conjTranspose_same Q
    rwa [hq.herm.eq,Matrix.mul_assoc,haq,hb] at h
  exact ⟨hqa,haq,hres,hB,le_antisymm (hl.trans hs) hu⟩

theorem capture_test (A : Matrix I I ℂ) (hA : A.PosSemidef) (r : ℕ) (c : ℝ) :
    A.trace.re - c ≤ conventionalRankTail r A ↔
    ∀ Q : Matrix I I ℂ, Proj r Q → (Q*A).trace.re ≤ c := by
  constructor
  · intro h Q hq
    exact (sub_le_sub_iff_left _).mp (h.trans (upper_by_projector A Q hA hq))
  · intro h
    apply le_csInf
    · exact ⟨traceNorm (A-0),0,by simp,rfl⟩
    rintro _ ⟨B,hB,rfl⟩
    obtain ⟨Q,hq,hb⟩ := range_exists B hB
    exact (sub_le_sub_left (h Q hq) _).trans (projection_dual A B Q hq hb)

end P10.Zero
#print axioms P10.Zero.upper_by_projector
#print axioms P10.Zero.success_structure
#print axioms P10.Zero.capture_test
