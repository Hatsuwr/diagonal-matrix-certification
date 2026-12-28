module
public import RPC.Best
public import RPC.LiftPD
@[expose] public section
/-! A variational definition of the untruncated column problem. A fit has
nonzero coefficient rows only among the selected labels. This definition
also applies when the chosen columns are linearly dependent. -/
namespace RPC.Selection
open Matrix Proof Finset
open scoped ComplexOrder
noncomputable section
variable {n k r : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ} {S : Finset (Fin n)} {L : ℝ}

def Supported (S : Finset (Fin n)) (B : Matrix (Fin n) (Fin n) ℂ) :=
  ∀ i, i ∉ S → ∀ j, B i j = 0

def cost (A B : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (trace ((1-B)ᴴ * A * (1-B))).re

def Hard (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ k → ∀ B, Supported S B → L ≤ cost A B

lemma cost_nonneg (hA : A.PosSemidef) (B) : 0 ≤ cost A B :=
  re_trace_nonneg (hA.conjTranspose_mul_mul_same (1-B))

lemma cost_mono (h : (C-A).PosSemidef) (B) : cost A B ≤ cost C B := by
  have h0 := re_trace_nonneg (h.conjTranspose_mul_mul_same (1-B))
  rwa [Matrix.mul_sub _ C A,Matrix.sub_mul,trace_sub,Complex.sub_re,sub_nonneg] at h0

lemma Hard.mono (h : Hard A k L) (hc : (C-A).PosSemidef) : Hard C k L :=
  fun S hs B hb => (h S hs B hb).trans (cost_mono hc B)

lemma annihilate (hR : A.PosSemidef) (hz : columns A S = 0)
    (hb : Supported S B) : (1-B)ᴴ*A*(1-B) = A := by
  have h : A*B = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : t ∈ S
    · have h0 : A i t = 0 := congrFun (congrFun hz i) ⟨t,ht⟩
      rw [h0,zero_mul]
    rw [hb t ht,mul_zero]
  have h1 : A*(1-B)=A := by rw [Matrix.mul_sub,Matrix.mul_one,h,sub_zero]
  have h2 := congrArg Matrix.conjTranspose h1
  rw [conjTranspose_mul,hR.1.eq] at h2
  rw [Matrix.mul_assoc,h1,h2]

lemma least_squares (hA : A.PosSemidef) (hp : (principal A S).PosDef)
    (hb : Supported S B) : (trace (setResidual A S)).re ≤ cost A B := by
  have hz := terminal_columns_zero hA.1 hp
  have h : (A - setResidual A S).PosSemidef := by
    rw [terminal_part hA.1,extensionMatrix]
    exact hp.inv.posSemidef.mul_mul_conjTranspose_same _
  have hs := cost_mono h B
  rwa [cost,annihilate (setResidual_posSemidef hA hp) hz hb] at hs

lemma fitted (hA : A.PosSemidef) (hp : (principal A S).PosDef) :
    ∃ B, Supported S B ∧ cost A B = (trace (setResidual A S)).re := by
  let P := columns (1 : Matrix (Fin n) (Fin n) ℂ) S
  let B := P*(extensionMatrix A S)ᴴ
  have hb : Supported S B := by
    intro i hi j
    refine Finset.sum_eq_zero (f:=fun t : S => P i t * (extensionMatrix A S)ᴴ t j) fun t _ => ?_
    have hne : i ≠ t.val := by intro h; exact hi (h.symm ▸ t.property)
    simp [P,columns,hne]
  have he : A * (1-B) = setResidual A S := by
    have h : A*P=columns A S := mul_submatrix_one (Equiv.refl _) (fun i : S => (i : Fin n)) A
    unfold B
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h]
    have hh := terminal_decomp hA.1 hp
    rw [extension_mul hp] at hh
    exact sub_eq_iff_eq_add.mpr hh
  have hr := setResidual_posSemidef hA hp
  have hx := annihilate hr (terminal_columns_zero hA.1 hp) hb
  have ha : setResidual A S * (1-B) = setResidual A S := by
    have hh : setResidual A S * B = 0 := by
      unfold B P
      rw [← Matrix.mul_assoc]
      have h0 : setResidual A S * columns (1 : Matrix (Fin n) (Fin n) ℂ) S = columns (setResidual A S) S :=
        mul_submatrix_one (Equiv.refl _) (fun i : S => (i : Fin n)) _
      rw [h0,terminal_columns_zero hA.1 hp,Matrix.zero_mul]
    rw [Matrix.mul_sub,Matrix.mul_one,hh,sub_zero]
  rw [Matrix.mul_assoc,ha] at hx
  exact ⟨B,hb,by rw [cost,Matrix.mul_assoc,he,hx]⟩

lemma Hard.on_set (hh : Hard A k L) (hA : A.PosSemidef) (hp : (principal A S).PosDef)
    (hs : S.card ≤ k) : L ≤ (trace (setResidual A S)).re := by
  obtain ⟨B,hb,he⟩ := fitted hA hp
  exact (hh S hs B hb).trans_eq he

theorem hard_iff (hA : A.PosDef) (hk : k ≤ n) :
    Hard A k L ↔ ∀ S : Finset (Fin n), S.card = k → L ≤ (trace (setResidual A S)).re := by
  constructor
  · exact fun h S hs => h.on_set hA.posSemidef (hA.submatrix Subtype.val_injective) hs.le
  intro h S hs B hb
  obtain ⟨T,hst,ht⟩ := Finset.exists_superset_card_eq hs (by simpa using hk)
  exact (h T ht).trans (least_squares hA.posSemidef (hA.submatrix Subtype.val_injective)
    (fun i hi => hb i (fun hx => hi (hst hx))))

end
end RPC.Selection
