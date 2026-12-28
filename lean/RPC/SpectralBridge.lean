module

public import RPC.MarkedWitness

@[expose] public section

open Matrix Finset
open scoped ComplexOrder
noncomputable section

namespace Capture
namespace SpectralBridge

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem trace_mul_realDiagonal (P : Matrix I I ℂ) (e : I → ℝ) :
    (P * Matrix.diagonal (fun i => (e i : ℂ))).trace.re = Capture.diagMass P e := by
  unfold Capture.diagMass
  rw [Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_diagonal]
  simp [Complex.mul_re, mul_comm]

theorem spectral_lower_each (A B U : Matrix I I ℂ) (e : I → ℝ)
    (hu : U * Uᴴ = 1)
    (hA : A = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ)
    (S : Finset I) (hB : B.rank ≤ S.card) (t : ℝ) (ht : 0 ≤ t)
    (hi : ∀ i ∈ S, t ≤ e i) (ho : ∀ i ∉ S, e i ≤ t) :
    A.trace.re - (∑ i ∈ S, e i) ≤ Capture.nuclear (A-B) := by
  obtain ⟨Q, hQh, hQp, hQB, hQr⟩ := Capture.projector B
  let P := Uᴴ * Q * U
  have hPh : P.IsHermitian := by
    change Pᴴ = P
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hQh.eq, Matrix.mul_assoc]
  have hPp : P * P = P := by
    calc
      P * P = Uᴴ * (Q * (U*Uᴴ) * Q) * U := by
        simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hu, mul_one, hQp]
  have hPr : P.rank ≤ S.card := by
    unfold P
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans (hQr.trans hB))
  let D : Matrix I I ℂ := Matrix.diagonal (fun i => (e i : ℂ))
  have htr : (Q*A).trace.re = (P*D).trace.re := by
    calc
      (Q*A).trace.re = (((Q*U)*D)*Uᴴ).trace.re := by
        rw [hA]; simp only [D, Matrix.mul_assoc]
      _ = (Uᴴ*((Q*U)*D)).trace.re := by rw [Matrix.trace_mul_comm]
      _ = (P*D).trace.re := by simp only [P, Matrix.mul_assoc]
  have hc := Capture.top_mass P hPh hPp e S hPr t ht hi ho
  have hd := Capture.dual A B Q hQh hQp hQB
  rw [htr, trace_mul_realDiagonal] at hd
  exact (sub_le_sub_left hc _).trans hd

/-- The sorted-eigenvalue tail for a separating top set is bounded
    by the variational rank-k approximation in Capture.nuclear's API.
    No equality between the two definitions is needed. -/
theorem spectral_le_variational (A U : Matrix I I ℂ) (e : I → ℝ)
    (hu : U * Uᴴ = 1)
    (hA : A = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ)
    (k : ℕ) (S : Finset I) (hS : min k (Fintype.card I) ≤ S.card)
    (t : ℝ) (ht : 0 ≤ t)
    (hi : ∀ i ∈ S, t ≤ e i) (ho : ∀ i ∉ S, e i ≤ t) :
    A.trace.re - (∑ i ∈ S, e i) ≤ Capture.MarkedWitness.rankTail k A := by
  unfold Capture.MarkedWitness.rankTail
  apply le_csInf
  · exact ⟨Capture.nuclear (A-0), 0, by simp, rfl⟩
  · rintro x ⟨B,hB,rfl⟩
    have hcap : B.rank ≤ S.card :=
      (le_min hB (Matrix.rank_le_card_width B)).trans hS
    exact spectral_lower_each A B U e hu hA S hcap t ht hi ho

end SpectralBridge
end Capture
