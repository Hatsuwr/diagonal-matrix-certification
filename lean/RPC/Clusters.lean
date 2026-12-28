module
public import RPC.RiskFloor
public import RPC.Subset
@[expose] public section
/-! The Guruswami--Sinop repeated rank-one blocks for the actual pivot law. -/
namespace RPC
open Proof Matrix Real
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {g : Fin n → Fin r} {S : Finset (Fin n)} {p : Fin r → ℝ}

def clustered (g : Fin n → Fin r) (S : Finset (Fin n)) (p : Fin r → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ S then
    (if i = j then 1 else 0) + (if g i = g j then (p (g i) : ℂ)⁻¹ else 0)
    else 0

def visit (p : Fin r → ℝ) (a : Fin r) (b : Fin r) := p b + if b = a then 1 else 0

lemma clustered_step (hp : ∀ i, 0 < p i) {j : Fin n} (hj : j ∈ S) :
    pivotStep (clustered g S p) j = clustered g (S.erase j) (visit p (g j)) := by
  have hz : (p (g j) : ℂ) ≠ 0 := by exact_mod_cast (hp (g j)).ne'
  have hz' : (p (g j) : ℂ)+1 ≠ 0 := by exact_mod_cast (show p (g j)+1 ≠ 0 by linarith [hp (g j)])
  have h0 : (1:ℂ)+(p (g j):ℂ)⁻¹ ≠ 0 := by
    intro he
    field_simp at he
    apply hz'
    linear_combination he
  have h1 : (p (g j):ℂ)⁻¹-(1+(p (g j):ℂ)⁻¹)⁻¹*((p (g j):ℂ)⁻¹*(p (g j):ℂ)⁻¹)
      = ((p (g j):ℂ)+1)⁻¹ := by
    field_simp
    ring
  ext i l
  by_cases h : i = j
  · subst i
    simp [pivotStep,clustered,vecMulVec,smul_eq_mul,hj,h0]
  by_cases h' : l = j
  · subst l
    simp [pivotStep,clustered,vecMulVec,smul_eq_mul,hj,h0,mul_comm _ (1 + (p (g j):ℂ)⁻¹)]
  by_cases hi : i ∈ S
  case neg => simp [pivotStep,clustered,vecMulVec,hi]
  by_cases hl : l ∈ S
  case neg => simp [pivotStep,clustered,vecMulVec,hl]
  by_cases hg : g i = g j
  · by_cases hg' : g j = g l
    · simp [pivotStep,clustered,vecMulVec,visit,hi,hj,hl,h,h',Ne.symm h',hg,← hg',smul_eq_mul,add_sub_assoc,h1]
    · simp [pivotStep,clustered,vecMulVec,visit,hi,hj,hl,h,h',Ne.symm h',hg,hg']
  · simp [pivotStep,clustered,vecMulVec,visit,hi,hj,hl,h,h',hg]

lemma clustered_start (g : Fin n → Fin r) {c : ℝ} (hc : 0 < c) :
    ∃ hA : (clustered g Finset.univ (fun _ => c)).PosSemidef,
      tailEigenvalueSum _ hA.1 r ≤ n := by
  let U : Matrix (Fin n) (Fin r) ℂ := Matrix.of fun i j => if g i = j then 1 else 0
  let A := clustered g Finset.univ (fun _ => c)
  have eq : A-1 = c⁻¹ • (U * Uᴴ) := by
    ext i j
    simp [A,U,clustered,Matrix.mul_apply, Matrix.one_apply, Finset.sum_ite_eq]
  have hp : (A-1).PosSemidef := by
    rw [eq]
    exact (posSemidef_self_mul_conjTranspose U).smul (by positivity)
  have ha : A.PosSemidef := by simpa using hp.add (PosSemidef.one (n:=Fin n) (R:=ℂ))
  refine ⟨ha,(tail_le_remainder ha PosSemidef.one hp ?_).trans_eq (by simp)⟩
  change (A-1).rank ≤ _
  rw [eq,← Matrix.smul_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

def Plenty (g : Fin n → Fin r) (S : Finset (Fin n)) (u : ℝ) : Prop :=
  ∀ (w : Fin r → ℝ), (∀ i, 0 ≤ w i) → u * ∑ i, w i ≤ ∑ j ∈ S, w (g j)

lemma plenty_erase {u : ℝ} (h : Plenty g S (u+1)) {j : Fin n} (hj : j ∈ S) :
    Plenty g (S.erase j) u := by
  intro w hw
  have h0 := h w hw
  rw [← Finset.add_sum_erase S (fun j => w (g j)) hj] at h0
  linarith [Finset.single_le_sum (f:=w) (fun i _ => hw i) (Finset.mem_univ (g j))]

lemma clustered_trace {d u : ℝ} (hd : 0 < d) (hu : 0 < u) (hp : ∀ i, 0 < p i)
    (hs : ∑ i, p i ≤ r*d) (hw : Plenty g S u) :
    u*(r+r/d) ≤ (trace (clustered g S p)).re := by
  have hh := harmonic Finset.univ (fun i => (p i)⁻¹) p hd
    (fun i _ => (hp i).le) (fun i _ => by simp [(hp i).ne']) (by simpa using hs)
  simp only [Finset.card_univ,Fintype.card_fin] at hh
  apply le_trans (b:=∑ j ∈ S, (1+(p (g j))⁻¹))
  · refine le_trans ?_ (hw (fun i => 1+(p i)⁻¹) (fun i => by have := hp i; positivity))
    refine mul_le_mul_of_nonneg_left ?_ hu.le
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one]
    exact add_le_add le_rfl ((div_le_iff₀ hd).mpr (by linarith))
  apply le_of_eq
  rw [re_trace_eq_sum_diag]
  simp [clustered,Finset.sum_ite_mem,apply_ite Complex.re]

lemma clustered_forces {d u ε τ : ℝ} (hd : 0 < d) (hu : 0 < u) (hp : ∀ i, 0 < p i)
    (k : ℕ) (hs : (∑ i, p i)+k ≤ r*d) (hw : Plenty g S (u+k))
    (hR : (clustered g S p).PosSemidef) (hr : 1 ≤ r)
    (ht : (1+ε)*τ < u*(r+r/d)) :
    expectation (failure ε τ) k (clustered g S p) = 1 := by
  induction k generalizing p S with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at hw hs
    rw [expectation.eq_1, failure,ite_eq_left (lt_of_lt_of_le ht (clustered_trace hd hu hp hs hw))]
  | succ k ih =>
    have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
    have h0 : clustered g S p ≠ 0 := by
      have hh := clustered_trace hd (show 0 < u+((k+1:ℕ):ℝ) by positivity) hp
        ((le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) (k+1))).trans hs) hw
      intro hz
      rw [hz,trace_zero,Complex.zero_re] at hh
      exact (not_le.mpr (by positivity)) hh
    rw [expectation.eq_2,ite_eq_right h0]
    refine Eq.trans ?_ (sum_weight_eq_one hR h0)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : j ∈ S
    · have hf := pivotStep_posSemidef hR j
      rw [clustered_step hp hj] at hf ⊢
      rw [ih (fun i => by unfold visit; have := hp i; split <;> linarith) ?_ ?_ hf,mul_one]
      · simp [visit,Finset.sum_add_distrib]
        rw [Nat.cast_succ] at hs
        linarith
      · apply plenty_erase _ hj
        rwa [Nat.cast_succ,← add_assoc] at hw
    · simp [clustered,hj]

lemma equal_blocks (r m : ℕ) :
    Plenty (fun i : Fin (r*m) => (finProdFinEquiv.symm i).1) Finset.univ m := by
  intro w _
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [Finset.mul_sum]

theorem necessary_rank {ε δ : ℝ} {k : ℕ} (hr : 1 ≤ r) (he : 0 < ε)
    (hd : δ < 1) (hg : Guarantees r k ε δ) :
    (r:ℝ)/ε ≤ k := by
  by_contra! h
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  rw [lt_div_iff₀ he] at h
  have hgap : (k:ℝ)/r < 1/ε := by rw [div_lt_div_iff₀ hr' he]; linarith
  obtain ⟨d,hkd,hde⟩ := exists_between hgap
  have hdpos := lt_of_le_of_lt (by positivity) hkd
  have hdiff : 0 < 1/d-ε := sub_pos.mpr (by rw [lt_div_iff₀ hdpos]; nlinarith [(lt_div_iff₀ he).mp hde])
  obtain ⟨m,hm⟩ := exists_nat_gt ((k:ℝ)*(1+1/d)/(1/d-ε))
  rw [div_lt_iff₀ hdiff] at hm
  have hkm : (k:ℝ) < m := by
    apply lt_of_mul_lt_mul_right _ hdiff.le
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) he.le]
  have hmn : k < m := by exact_mod_cast hkm
  let g := fun i : Fin (r*m) => (finProdFinEquiv.symm i).1
  let c := d-(k:ℝ)/r
  have hc : 0 < c := sub_pos.mpr hkd
  obtain ⟨hA,ht⟩ := clustered_start g hc
  have hk' := hg _ hA (Nat.le_mul_of_pos_right _ (by omega))
  have hw : Plenty g Finset.univ ((m-(k:ℝ))+k) := by rw [sub_add_cancel]; exact equal_blocks r m
  have hs : (∑ _ : Fin r, c)+(k:ℝ) ≤ r*d := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,c]
    field_simp
    exact le_of_eq (by ring)
  have hf : (1+ε)*tailEigenvalueSum _ hA.1 r < (m-(k:ℝ))*(r+r/d) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by positivity)) ?_
    rw [Nat.cast_mul,show (r:ℝ)+r/d = r*(1+1/d) by ring]
    have hh : (1+ε)*(m:ℝ) < (m-(k:ℝ))*(1+1/d) := by linarith
    linarith only [mul_lt_mul_of_pos_left hh hr']
  rw [clustered_forces hdpos (sub_pos.mpr hkm) (fun _ => hc) k hs hw hA hr hf] at hk'
  exact hd.not_ge hk'

end
end RPC
