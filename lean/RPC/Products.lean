module
public import Proof.TailBound
@[expose] public section
/-!
Conditional product identity, including singular matrices and arbitrary terminal costs.
The erasure bijection adapts Proof.sum_pivotLaw_succ by Ezzeri Esa in Proof/SetResidual.lean
(copyright 2026 Ezzeri Esa, Apache 2.0). The weights here are unnormalized determinants.
-/
namespace RPC
open Matrix Real Proof Finset
open scoped ComplexOrder
noncomputable section
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

def minorMean (f : Matrix (Fin n) (Fin n) ℂ → ℝ) (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℂ) :=
  ∑ S ∈ univ.powersetCard k, (principal A S).det.re * f (setResidual A S)

/-- The expectation of the product of pre-pivot traces and f of the final residual. -/
def pathCost (f : Matrix (Fin n) (Fin n) ℂ → ℝ) : ℕ → Matrix (Fin n) (Fin n) ℂ → ℝ
  | 0, R => f R
  | k+1, R => (trace R).re * ∑ i, (R i i).re/(trace R).re * pathCost f k (pivotStep R i)

lemma minor_deletion (hA : A.PosSemidef) (f : Matrix (Fin n) (Fin n) ℂ → ℝ) (k : ℕ) :
    (k+1:ℝ)*minorMean f (k+1) A =
      ∑ i, (A i i).re * minorMean f k (pivotStep A i) := by
  let F := (univ : Finset (Fin n)).powersetCard (k+1)
  let w := fun (S : Finset (Fin n)) (_ : Fin n) =>
    (principal A S).det.re * f (setResidual A S)
  calc
    _ = ∑ S ∈ F, ∑ i ∈ S, w S i := by
      rw [minorMean,Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.sum_const,nsmul_eq_mul,(mem_powersetCard.mp hS).2]
      simp
    _ = ∑ i, ∑ S ∈ F.filter (i ∈ ·), w S i :=
      Finset.sum_comm' fun S i => by simp
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : minorMean f k (pivotStep A i) =
          ∑ T ∈ (univ.powersetCard k).filter (i ∉ ·),
            (principal (pivotStep A i) T).det.re * f (setResidual (pivotStep A i) T) := by
        rw [minorMean,Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases hi : i ∈ T
        · have hz : (principal (pivotStep A i) T).det = 0 := by
            by_contra hn
            have hp : (principal (pivotStep A i) T).PosDef :=
              ((pivotStep_posSemidef hA i).submatrix _).posDef_iff_det_ne_zero.mpr hn
            have hh : pivotStep A i i i ≠ 0 := (hp.diag_pos (i := ⟨i, hi⟩)).ne'
            by_cases hii : A i i = 0 <;> simp [pivotStep,vecMulVec_apply,hii] at hh
          simp [hz]
        simp [hi]
      rw [hs,Finset.mul_sum]
      refine Finset.sum_bij' (fun S _ => S.erase i) (fun T _ => insert i T)
        ?_ ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hs',hi⟩ := mem_filter.mp hS
        simp [card_erase_of_mem hi,(mem_powersetCard.mp hs').2]
      · intro T hT
        obtain ⟨ht,hi⟩ := mem_filter.mp hT
        simp [F,card_insert_of_notMem hi,(mem_powersetCard.mp ht).2]
      · exact fun S hS => insert_erase (mem_filter.mp hS).2
      · exact fun T hT => erase_insert (mem_filter.mp hT).2
      intro S hS
      have hi := (mem_filter.mp hS).2
      unfold w
      by_cases ha : A i i = 0
      · have hz : (principal A S).det = 0 := by
          by_contra hn
          have hp : (principal A S).PosDef := (hA.submatrix _).posDef_iff_det_ne_zero.mpr hn
          exact (hp.diag_pos (i := ⟨i, hi⟩)).ne' ha
        simp [ha,hz]
      rw [det_principal_pivot hi ha]
      by_cases hn : (principal (pivotStep A i) (S.erase i)).det = 0
      · simp [hn]
      rw [setResidual_pivot hi ha hn,Complex.mul_re,← mul_assoc]
      have him : (A i i).im = 0 := by
        simpa using (congrArg Complex.im (hA.1.coe_re_apply_self i)).symm
      simp [him]

theorem path_minors (hA : A.PosSemidef) (f : Matrix (Fin n) (Fin n) ℂ → ℝ) (k : ℕ) :
    pathCost f k A = (k.factorial:ℝ)*minorMean f k A := by
  induction k generalizing A with
  | zero => simp [pathCost, minorMean, setResidual_empty, principal]
  | succ k ih =>
    rw [pathCost, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm (_ + 1),
      mul_assoc, minor_deletion hA,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih (pivotStep_posSemidef hA i)]
    by_cases hz : A = 0
    · simp [hz]
    have ht := re_trace_ne_zero hA hz
    field_simp

theorem trace_product (hA : A.PosSemidef) (k : ℕ) (hk : k ≤ n) :
    pathCost (fun _ => 1) k A = (k.factorial:ℝ)*esymmEigenvalues A hA.1 k := by
  rw [path_minors hA, minorMean, ← sum_principal_eq_esymm hA.1 hk]
  simp

lemma path_add (f : Matrix (Fin n) (Fin n) ℂ → ℝ) (k m : ℕ) :
    pathCost f (k+m) A = pathCost (pathCost f m) k A := by
  induction k generalizing A with
  | zero => simp [pathCost]
  | succ k ih =>
    rw [Nat.succ_add,pathCost,pathCost]
    simp only [ih]

theorem volume_product (hA : A.PosSemidef) (r m : ℕ) (hk : r+m ≤ n) :
    (r.factorial:ℝ)*minorMean (pathCost (fun _ => 1) m) r A =
      ((r+m).factorial:ℝ)*esymmEigenvalues A hA.1 (r+m) := by
  rw [← path_minors hA,← path_add,trace_product hA _ hk]

end
end RPC
