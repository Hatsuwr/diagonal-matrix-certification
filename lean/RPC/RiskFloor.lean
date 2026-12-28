module
public import RPC.Staged
public import RPC.Lower
@[expose] public section

/-! A dimension-free sharp lower bound on single-run risk from finite diagonal inputs. -/
namespace RPC
open Proof Matrix Real Filter Topology
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {H B : Finset (Fin n)} {x y ε τ a u : ℝ}

/-- The guarantee is for all dimensions. The recursion absorbs at zero. -/
def Guarantees (r k : ℕ) (ε δ : ℝ) : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef),
    r ≤ n → expectation (failure ε (tailEigenvalueSum A hA.1 r)) k A ≤ δ

lemma miss_head (he : 0 < ε) (ht : τ ≤ 1) (hx : 0 < x)
    (hy : 0 < y) (hj : Disjoint H B) (ha : 0 < a) (hu : 0 < u)
    (hsize : (H.card:ℝ)*x = a*u) (hfail : 1+ε < (1+a)*u)
    (k : ℕ) (hb : u+k*y ≤ (B.card:ℝ)*y) :
    (1+a)⁻¹ ^ k ≤ expectation (failure ε τ) k (D H B x y) := by
  induction k generalizing B with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hb
    have hbad : (1+ε)*τ < H.card*x+B.card*y :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by positivity)) (by linarith)
    rw [expectation.eq_1, failure, Dtrace, ite_eq_left hbad, pow_zero]
  | succ k ih =>
    rw [Nat.cast_succ] at hb
    have hB : u ≤ (B.card:ℝ)*y := by
      linarith [show 0 ≤ ((k:ℝ)+1)*y by positivity]
    refine le_trans ?_ (split_step hx hy hj (hu.trans_le hB) (failure ε τ) k
      (a:=0) (b:=(1+a)⁻¹ ^ k)
      (fun i _ => nonneg_risk _ (Dpsd _ _ hx hy) _ _ _) ?_)
    · have hd : 0 < (H.card:ℝ)*x+B.card*y := add_pos_of_nonneg_of_pos (by positivity) (hu.trans_le hB)
      rw [le_div_iff₀ hd, pow_succ, mul_zero,zero_add, mul_comm ((B.card:ℝ)*y), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith
    · intro i hi
      refine ih (hj.mono_right (Finset.erase_subset _ _)) ?_
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i,hi⟩),
        Nat.cast_one]
      linarith

theorem diagonal_floor (r k : ℕ) (hr : 1 ≤ r) (he : 0 < ε) (ha : ε < a) :
    ∃ (n : ℕ) (_ : r ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef),
      (1+a)⁻¹ ^ k ≤ expectation (failure ε (tailEigenvalueSum A hA.1 r)) k A := by
  have ha' := he.trans ha
  let u := (1+(1+ε)/(1+a))/2
  have hu : 0 < u := by unfold u; positivity
  have hlu : u < 1 := by
    have h := (div_lt_one (show (0:ℝ) < 1+a by positivity)).mpr (show 1+ε < 1+a by linarith)
    unfold u
    linarith
  have hfail : 1+ε < (1+a)*u := by
    unfold u
    field_simp
    linarith
  obtain ⟨M,hbig⟩ := exists_nat_gt ((k:ℝ)/(1-u))
  have mpos : 0 < (M:ℝ) := lt_of_le_of_lt (div_nonneg (by positivity) (by linarith)) hbig
  have hm : 0 < M := by exact_mod_cast mpos
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  let H := headIndices (r+M) r
  let x := a*u/(r:ℝ)
  let y := 1/(M:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hc : H.card = r := card_headIndices (by omega)
  have hbc : Hᶜ.card = M := by rw [Finset.card_compl,Fintype.card_fin,hc]; omega
  have hby : (M:ℝ)*y=1 := by unfold y; field_simp
  refine ⟨r+M, by omega, D H Hᶜ x y, Dpsd _ _ hx hy,
    miss_head he (Dstart (r:=r) hx hy hm hby) hx hy disjoint_compl_right ha' hu ?_ hfail k ?_⟩
  · rw [hc]; unfold x; field_simp
  · rw [hbc,hby]
    rw [div_lt_iff₀ (by linarith : 0 < 1-u)] at hbig
    unfold y
    field_simp
    linarith

theorem necessary_log {k : ℕ} {δ : ℝ} (hr : 1 ≤ r) (he : 0 < ε)
    (hg : Guarantees r k ε δ) :
    -log δ / log (1+ε) ≤ k := by
  have hf : ∀ᶠ a : ℝ in 𝓝[>] ε, (1+a)⁻¹ ^ k ≤ δ := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    obtain ⟨n,hn,A,hA,h⟩ := diagonal_floor r k hr he (show ε < a from ha)
    exact h.trans (hg A hA hn)
  have hc : ContinuousAt (fun a : ℝ => (1+a)⁻¹ ^ k) ε := by fun_prop (disch := positivity)
  have h : (1+ε)⁻¹ ^ k ≤ δ := le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) hf
  have hd : 0 < δ := lt_of_lt_of_le (by positivity) h
  have hw := Real.log_le_log (by positivity) h
  rw [log_pow, log_inv] at hw
  rw [div_le_iff₀ (log_pos (by linarith : 1 < 1+ε))]
  linarith

end
end RPC
