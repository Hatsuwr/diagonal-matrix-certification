module
public import RPC.Law
@[expose] public section

/-! Exact trace of the remaining principal block against the original precision.
The invariant is maintained at each individual supported pivot. -/
namespace RPC.Charge
open Proof Matrix Real
open scoped ComplexOrder
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n d : ℕ} {P K : Matrix ι ι ℂ}
  {A E R : Matrix (Fin n) (Fin n) ℂ} {S J : Finset (Fin n)}

lemma remove (hp : P*K*P=P) (ht : trace (K*P) = ↑(d+1:ℕ))
    (i : ι) (hi : P i i ≠ 0) :
    let D := Matrix.single i i (P i i)⁻¹
    let M := P-P*D*P
    M*K*M=M ∧ trace (K*M) = d := by
  intro D M
  have hd : D*P*D = D := by
    unfold D
    rw [single_mul_mul_single,inv_mul_cancel₀ hi,one_mul]
  have h0 : D*M=0 := by
    unfold M
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,hd,sub_self]
  have h1 : P*K*M=M := by
    unfold M
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,hp]
  constructor
  · change (P-P*D*P)*K*M = M
    rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc (P*D),Matrix.mul_assoc (P*D),
      h1,Matrix.mul_assoc P D,h0,Matrix.mul_zero,sub_zero]
  have h2 : trace (K*(P*D*P))=1 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,
      ← Matrix.mul_assoc,hp,trace_mul_comm]
    unfold D
    rw [trace_single_mul,smul_eq_mul,inv_mul_cancel₀ hi]
  unfold M
  rw [Matrix.mul_sub,trace_sub,ht,h2,Nat.cast_succ,add_sub_cancel_right]

lemma principal_update {i : Fin n} (hi : i ∈ S) :
    let D := Matrix.single (⟨i,hi⟩ : S) (⟨i,hi⟩ : S) (R i i)⁻¹
    principal (pivotStep R i) S = principal R S - principal R S * D * principal R S := by
  intro D
  ext a b
  have hd (x y : S) : (D * principal R S) x y =
      if x = (⟨i,hi⟩ : S) then (R i i)⁻¹ * R i y else 0 := by
    by_cases hx : x = (⟨i,hi⟩ : S)
    · subst x; simp [D,principal]
    simp [D,Matrix.mul_apply,Ne.symm hx,hx]
  rw [Matrix.mul_assoc,Matrix.sub_apply,Matrix.mul_apply]
  simp only [hd]
  simp [principal,pivotStep,vecMulVec_apply]
  ring

lemma principal_invariant {i : Fin n} (hi : i ∈ S) (hne : R i i ≠ 0)
    (hp : principal R S * (principal A S)⁻¹ * principal R S = principal R S)
    (ht : trace ((principal A S)⁻¹ * principal R S) = ↑(d+1:ℕ)) :
    let M := principal (pivotStep R i) S
    M * (principal A S)⁻¹ * M = M ∧ trace ((principal A S)⁻¹ * M) = d := by
  rw [principal_update hi]
  exact remove hp ht ⟨i,hi⟩ hne

end
end RPC.Charge
