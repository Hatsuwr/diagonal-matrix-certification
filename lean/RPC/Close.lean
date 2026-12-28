module
public import RPC.Localization
public import RPC.Knots
public import RPC.ChoosePrice
@[expose] public section
namespace RPC.Schedule
open Proof Matrix Real Finset Ordered Block
open scoped ComplexOrder
noncomputable section
variable {n r k : ℕ} {A R : Matrix (Fin n) (Fin n) ℂ} {s τ x : ℝ}

lemma buy (hr : 2 ≤ r) (hk : 3*r ≤ k) (hl : 25*k ≤ 86*r) (hu : 86*r ≤ 25*k+25)
    (ht : 0 < τ) {b : ℝ → ℝ}
    (ha : (2.645*r-0.92)+(1.482*r+0.258*k-0.75) ≤ area r k b) :
    bill r*((r+k).choose r:ℝ)*τ^k ≤ base r k b τ := by
  have h := entropy (by omega : 1 ≤ r) hk (by omega)
  unfold base bill
  rw [mul_comm (τ^k)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [ha]

lemma power {g p w : ℝ} (hw : 0 < w) (hs : 0 < s) (hx : 0 < x)
    (h : x^(s/(3/4*s))*w ≤ g) (hp : g ≤ p) :
    x^4 ≤ (p/w)^3 := by
  have he : (x^(s/(3/4*s)))^3 = x^4 := by
    rw [← Real.rpow_mul_natCast hx.le,show s/(3/4*s)*↑(3:ℕ) = (↑(4:ℕ):ℝ) by
      push_cast; field_simp,Real.rpow_natCast]
  rw [← he]
  exact pow_le_pow_left₀ (rpow_pos_of_pos hx _).le ((le_div_iff₀ hw).mpr (h.trans hp)) _

theorem close (hA : A.PosSemidef) (hr : 2 ≤ r) (hrk : r+k < A.rank)
    (hk : 3*r ≤ k) (hl : 25*k ≤ 86*r) (hu : 86*r ≤ 25*k+25) :
    expectedResidualTrace (r+k) A ≤ 2*tailEigenvalueSum A hA.1 r := by
  classical
  let τ := tailEigenvalueSum A hA.1 r
  have ht : 0 < τ := tailEigenvalueSum_pos hA (by omega)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hk' : 3*(r:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨b,hb,hnum⟩ := certified
  obtain ⟨y,d,s,g,_,_,_,hs,_,hd,hg,hw⟩ := support hA hr ht rfl b hb k
  have hp : 0 < s := by linarith
  let D := 3/4*s
  have hD : 9*(r:ℝ)/8 ≤ D := by unfold D;linarith
  have hD' : 0 < D := by unfold D;positivity
  have hbase : 0 < base r k b τ := by unfold base;positivity
  let f := fun X : Matrix (Fin n) (Fin n) ℂ =>
    if (A-X).PosSemidef then 1-2*D+(D/τ)*expectedResidualTrace k X else 0
  have h : expectation (fun X => 1-2*D+(D/τ)*expectedResidualTrace k X) r A ≤ 1 := by
    have hmono : expectation (fun X => 1-2*D+(D/τ)*expectedResidualTrace k X) r A ≤
        expectation f r A := expectation_mono hA (fun X _ hX => by simp [f,hX]) r
    refine hmono.trans (Ordered.pay hA hr (by omega) (hrk.le.trans (rank_le_width A))
      hbase (buy hr hk hl hu ht (hnum r k hr' hk hl hu)) f ?_)
    intro X hX hh
    unfold f at hh ⊢
    split
    next hAX =>
      rw [ite_eq_left hAX] at hh
      have he : 1-2*D+(D/τ)*expectedResidualTrace k X =
          1+D*(expectedResidualTrace k X/τ-2) := by ring
      rw [he] at hh ⊢
      exact ⟨localize hA hX hAX hr ht rfl hu hD hh,
        power hbase hp hh (hw D _ (hd (by omega)) hh) (hg.paths hX hAX)⟩
    next hAX => simp [hAX] at hh
  have he : expectation (expectedResidualTrace k) r A = expectedResidualTrace (r+k) A := by
    rw [expectedResidualTrace_eq_expectation,expectation_add]
    congr 2
    funext X
    exact expectedResidualTrace_eq_expectation k X
  rw [expectation_affine (expectedResidualTrace k) _ _ _ hA,he] at h
  apply le_of_mul_le_mul_left _ (div_pos hD' ht)
  change _ ≤ D/τ * (2*τ)
  rw [mul_left_comm _ (2:ℝ),div_mul_cancel₀ _ ht.ne']
  linarith only [h]
end
end RPC.Schedule
