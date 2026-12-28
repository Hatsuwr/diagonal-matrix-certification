module
public import RPC.Penrose
public import RPC.Worst
@[expose] public section
namespace RPC.Application
open Matrix Real Proof Finset
open scoped ComplexOrder
noncomputable section

open RPC.Selection
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {S : Finset (Fin n)}

lemma span {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (Y : Matrix I J ℂ) (D : Matrix J J ℂ)
    (h : (Yᴴ*Y)*D*(Yᴴ*Y)=Yᴴ*Y) : Y * D * (Yᴴ*Y) = Y := by
  let G := Yᴴ*Y
  have he : G*(1-D*G)=0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h,sub_self]
  have hm : Y*(1-D*G)=0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Yᴴ,he,Matrix.mul_zero]
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,sub_eq_zero] at hm
  exact hm.symm

def select (S : Finset (Fin n)) := columns (1 : Matrix (Fin n) (Fin n) ℂ) S

lemma extract (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) :
    A*select S=columns A S := mul_submatrix_one (Equiv.refl _) (fun i : S => (i : Fin n)) A

lemma compress (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) :
    (select S)ᴴ*A*select S=principal A S := by
  have he : (select S)ᴴ*A=(columns Aᴴ S)ᴴ := by
    rw [← extract,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [he]
  have ht : (columns Aᴴ S)ᴴ * select S =
      ((columns Aᴴ S)ᴴ).submatrix id ((↑) : S → Fin n) :=
    mul_submatrix_one (Equiv.refl _) (fun i : S => (i : Fin n)) _
  rw [ht]
  ext i j
  simp [columns,principal]

lemma selected_psd (h : A.PosSemidef) (S : Finset (Fin n)) : (principal A S).PosSemidef :=
  h.submatrix ((↑) : S → Fin n)

def nystrom (h : A.PosSemidef) (S : Finset (Fin n)) :=
  A - columns A S * dagger (selected_psd h S) * (columns A S)ᴴ

lemma span_principal (h : A.PosSemidef) (S : Finset (Fin n)) :
    columns A S * dagger (selected_psd h S) * principal A S = columns A S := by
  let H := dagger (selected_psd h S)
  let E := select S
  obtain ⟨B,hb⟩ := square_root h
  have he : (B*E)ᴴ*(B*E) = principal A S := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Eᴴ,hb,compress]
  have hp : (B*E)ᴴ*(B*E)*H*((B*E)ᴴ*(B*E))=(B*E)ᴴ*(B*E) := by
    rw [he]
    exact (penrose (selected_psd h S)).1
  have hh := congrArg (Bᴴ * ·) (span _ _ hp)
  simp only [he,← Matrix.mul_assoc,hb,show A*E=columns A S from extract A S] at hh
  exact hh

lemma zero_columns (h : A.PosSemidef) (S : Finset (Fin n)) :
    columns (nystrom h S) S = 0 := by
  have hc : (columns A S)ᴴ*select S = principal A S := by
    rw [← extract,conjTranspose_mul,h.1.eq,compress]
  rw [← extract,nystrom,Matrix.sub_mul,extract,Matrix.mul_assoc _ (columns A S)ᴴ,
    hc,span_principal h,sub_self]

theorem exact_fit (h : A.PosSemidef) (S : Finset (Fin n)) :
    ∃ B, Supported S B ∧ (1-B)ᴴ*A*(1-B) = nystrom h S := by
  let H := dagger (selected_psd h S)
  let E := select S
  let Y := H*(columns A S)ᴴ
  let B := E*Y
  have hs : Supported S B := by
    intro i hi j
    refine Finset.sum_eq_zero (f:=fun t : S => E i t * Y t j) fun t _ => ?_
    have hn : i ≠ t.val := by intro h;exact hi (h.symm ▸ t.property)
    simp [E,select,columns,hn]
  have he : A*(1-B) = nystrom h S := by
    unfold B Y E H
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,extract,← Matrix.mul_assoc]
    rfl
  have hz : Bᴴ*nystrom h S=0 := by
    have hh : (nystrom h S)ᴴ=nystrom h S := (h.1.sub
      ((dagger_psd (selected_psd h S)).mul_mul_conjTranspose_same (columns A S)).1).eq
    have ht := congrArg Matrix.conjTranspose (zero_columns h S)
    rw [← extract,conjTranspose_mul,hh,conjTranspose_zero] at ht
    unfold B E
    rw [conjTranspose_mul,Matrix.mul_assoc,ht,Matrix.mul_zero]
  refine ⟨B,hs,?_⟩
  rw [Matrix.mul_assoc,he,conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,
    Matrix.one_mul,hz,sub_zero]

theorem optimal (h : A.PosSemidef) (S : Finset (Fin n)) :
    IsLeast {x | ∃ B, Supported S B ∧ cost A B = x} (trace (nystrom h S)).re := by
  obtain ⟨B,hB,he⟩ := exact_fit h S
  have hp : (nystrom h S).PosSemidef := he ▸ h.conjTranspose_mul_mul_same (1-B)
  refine ⟨⟨B,hB,by rw [cost,he]⟩,?_⟩
  rintro x ⟨C,hC,rfl⟩
  have hh : (A-nystrom h S).PosSemidef := by
    rw [nystrom,sub_sub_cancel]
    exact (dagger_psd (selected_psd h S)).mul_mul_conjTranspose_same _
  have hx := cost_mono hh C
  rwa [cost,annihilate hp (zero_columns h S) hC] at hx

end
end RPC.Application
