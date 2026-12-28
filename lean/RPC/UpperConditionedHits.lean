module

public import RPC.UpperActualSupport
public import RPC.UpperUnreadMatrix

@[expose] public section

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace UpperIntegrated

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "n" => Fintype.card I

theorem centered_support_slot_bound (x : I → ℝ) (S : Finset I)
    (s : ℕ) (hs : s ≤ n) (d H : ℝ) (hd : 0 ≤ d)
    (hzero : ∑ i,x i = 0) (hlow : ∀ i, -d ≤ x i)
    (hZ : (Finset.univ.filter fun i => x i ≠ 0).card ≤ s)
    (henergy : ∑ i,(x i)^2 ≤ H*d^2)
    (hpos : 0 < ∑ i ∈ S,x i) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ S.card ∧ S.card ≤ t+(n-s) ∧ t < s ∧
      (∑ i ∈ S,x i) ≤ ((s-t : ℕ) : ℝ)*d ∧
      (s : ℝ)*(∑ i ∈ S,x i)^2 ≤
        ((t : ℝ)*((s-t : ℕ) : ℝ))*(H*d^2) := by
  classical
  let Z : Finset I := Finset.univ.filter fun i => x i ≠ 0
  let P := Z.filter fun i => i ∈ S
  let Q := Z \ P
  have hPZ : P ⊆ Z := Finset.filter_subset _ _
  have hPS : P ⊆ S := fun i hi => (Finset.mem_filter.mp hi).2
  have hQS : Q ⊆ Finset.univ \ S := by
    intro i hi
    obtain ⟨hiZ, hniP⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiS =>
      hniP (Finset.mem_filter.mpr ⟨hiZ,hiS⟩)⟩
  have hPc : P.card ≤ S.card := Finset.card_le_card hPS
  have hQc : Q.card ≤ n-S.card := by
    have h := Finset.card_le_card hQS
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simp only [Finset.card_univ] at hc
    omega
  have hSc : S.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  have hPQ : P.card+Q.card ≤ s := by
    have hc := Finset.card_sdiff_add_card_eq_card hPZ
    change Q.card+P.card = Z.card at hc
    change Z.card ≤ s at hZ
    omega
  have hsplit (f : I → ℝ) : (∑ i ∈ P,f i)+(∑ i ∈ Q,f i) = ∑ i ∈ Z,f i := by
    have hdis : Disjoint P Q :=
      Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi
    have hu : P ∪ Q = Z := by
      ext i
      by_cases hi : i ∈ P
      · have hz := hPZ hi
        simp [Q,hi,hz]
      · simp [Q,hi]
    rw [← Finset.sum_union hdis,hu]
  have hPsum : (∑ i ∈ P,x i) = ∑ i ∈ S,x i := by
    apply Finset.sum_subset hPS
    intro i hi hnP
    by_contra hnz
    exact hnP (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hnz⟩,hi⟩)
  have hZsum : (∑ i ∈ Z,x i) = ∑ i,x i := by
    apply Finset.sum_subset (Finset.subset_univ Z)
    intro i _ hni
    by_contra hnz
    exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnz⟩)
  have hZsq : (∑ i ∈ Z,(x i)^2) = ∑ i,(x i)^2 := by
    apply Finset.sum_subset (Finset.subset_univ Z)
    intro i _ hni
    have hx : x i = 0 := by
      by_contra hnz
      exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnz⟩)
    simp [hx]
  have hQsum : (∑ i ∈ Q,x i) = -(∑ i ∈ S,x i) := by
    have h := hsplit x
    rw [hPsum,hZsum,hzero] at h
    linarith
  have ha : 0 < P.card := by
    by_contra hn
    have he := Finset.card_eq_zero.mp (show P.card = 0 by omega)
    rw [he] at hPsum
    simp at hPsum
    linarith
  have hb : 0 < Q.card := by
    by_contra hn
    have he := Finset.card_eq_zero.mp (show Q.card = 0 by omega)
    rw [he] at hQsum
    simp at hQsum
    linarith
  let t := max P.card (S.card-(n-s))
  have hat : P.card ≤ t := le_max_left _ _
  have htr : t ≤ S.card := by
    exact max_le hPc (Nat.sub_le _ _)
  have htb : t+Q.card ≤ s := by
    unfold t
    rcases le_total P.card (S.card-(n-s)) with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      exact hPQ
  have hbt : Q.card ≤ s-t := by omega
  have hts : t ≤ s := by omega
  have htr2 : S.card ≤ t+(n-s) := by
    have hh : S.card-(n-s) ≤ t := le_max_right _ _
    omega
  have h1 : 1 ≤ t := by omega
  have h2 : t < s := by omega
  let u : ℝ := ∑ i ∈ S,x i
  let EP : ℝ := ∑ i ∈ P,(x i)^2
  let EQ : ℝ := ∑ i ∈ Q,(x i)^2
  have hEP : 0 ≤ EP := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEQ : 0 ≤ EQ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCS (B : Finset I) : (∑ i ∈ B,x i)^2 ≤
      (B.card : ℝ)*(∑ i ∈ B,(x i)^2) := by
    simpa [mul_comm] using
      (Finset.sum_mul_sq_le_sq_mul_sq B x (fun _ => (1 : ℝ)))
  have hpa : u^2 ≤ (t : ℝ)*EP := by
    have h := hCS P
    rw [hPsum] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hat) hEP)
  have hqb : u^2 ≤ ((s-t : ℕ) : ℝ)*EQ := by
    have h := hCS Q
    rw [hQsum,neg_sq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbt) hEQ)
  have hsR : (s : ℝ) = (t : ℝ)+((s-t : ℕ) : ℝ) := by
    exact_mod_cast (show s = t+(s-t) by omega)
  have hE : EP+EQ ≤ H*d^2 := by
    change (∑ i ∈ P,(x i)^2)+(∑ i ∈ Q,(x i)^2) ≤ _
    rw [hsplit,hZsq]
    exact henergy
  have hu : u ≤ ((s-t : ℕ) : ℝ)*d := by
    have hh : -(u) ≥ ∑ i ∈ Q, -d := by
      change -(∑ i ∈ S,x i) ≥ _
      rw [← hQsum]
      exact Finset.sum_le_sum fun i _ => hlow i
    have hh' : u ≤ (Q.card : ℝ)*d := by
      simp only [Finset.sum_const,nsmul_eq_mul] at hh
      linarith
    exact hh'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbt) hd)
  refine ⟨t,h1,htr,htr2,h2,hu,?_⟩
  change (s : ℝ)*u^2 ≤ _
  calc
    _ = ((s-t : ℕ) : ℝ)*u^2+(t : ℝ)*u^2 := by rw [hsR]; ring
    _ ≤ ((s-t : ℕ) : ℝ)*((t : ℝ)*EP)+(t : ℝ)*(((s-t : ℕ) : ℝ)*EQ) :=
      add_le_add (mul_le_mul_of_nonneg_left hpa (by positivity))
        (mul_le_mul_of_nonneg_left hqb (by positivity))
    _ = ((t : ℝ)*((s-t : ℕ) : ℝ))*(EP+EQ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)

/-- Actual centered spectral slots, before sorted reindex. -/
theorem matrix_conditioned_hit_count (A U : Matrix I I ℂ) (hA : A.PosSemidef)
    (e : I → ℝ) (hn : 0 < n) (htr : A.trace.re = 1)
    (huL : Uᴴ * U = 1) (huR : U * Uᴴ = 1)
    (he : A = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ)
    (hd : ∀ i, A i i = (((n : ℝ)⁻¹ : ℝ) : ℂ))
    (hen : ∀ i, 0 ≤ e i) (S : Finset I)
    (hpos : 0 < (∑ i ∈ S,e i)-(S.card : ℝ)/(n : ℝ)) :
    let s := (UpperSampling.activeColumns A).card
    let X := (n : ℝ)*((∑ i ∈ S,e i)-(S.card : ℝ)/(n : ℝ))
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ S.card ∧ S.card ≤ t+(n-s) ∧ t < s ∧
      X ≤ ((s-t : ℕ) : ℝ) ∧
      (s : ℝ)*X^2 ≤ ((t : ℝ)*((s-t : ℕ) : ℝ))*(UpperSampling.hitPairs A).card := by
  classical
  let s := (UpperSampling.activeColumns A).card
  let d : ℝ := (n : ℝ)⁻¹
  let x : I → ℝ := fun i => e i-d
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : s ≤ n := by
    simpa [s] using Finset.card_le_card (Finset.subset_univ (UpperSampling.activeColumns A))
  have heSum : (∑ i,e i) = 1 := by
    calc
      _ = (Matrix.diagonal (fun i => (e i : ℂ))).trace.re := by
        rw [Matrix.trace,Complex.re_sum]
        simp [Matrix.diag_apply]
      _ = A.trace.re := by
        rw [he,Matrix.trace_mul_comm (U*Matrix.diagonal (fun i => (e i : ℂ))) Uᴴ,
          ← Matrix.mul_assoc,huL,one_mul]
      _ = 1 := htr
  have hzero : (∑ i,x i) = 0 := by
    unfold x d
    rw [Finset.sum_sub_distrib,heSum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
    exact sub_self _
  have hxs : (∑ i ∈ S,x i) = (∑ i ∈ S,e i)-(S.card : ℝ)/(n : ℝ) := by
    unfold x d
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
  have hcount : (Finset.univ.filter fun i => x i ≠ 0).card ≤ s :=
    centered_spectrum_support_le A U hA.isHermitian e d huL huR he hd
  have hE : (∑ i,(x i)^2) ≤ ((UpperSampling.hitPairs A).card : ℝ)*d^2 := by
    rw [← UpperResidual.offdiag_energy_eq_centered_spectrum A U hA.isHermitian e d huL he hd,
      UpperResidual.energy_hitPairs A]
    calc
      _ ≤ ∑ _i ∈ UpperSampling.hitPairs A,d^2 := Finset.sum_le_sum fun ij _ =>
        UpperResidual.uniform_entry_normSq_le A hA d (inv_pos.mpr hn') hd ij.1 ij.2
      _ = _ := by simp
  have hp : 0 < ∑ i ∈ S,x i := by rwa [hxs]
  obtain ⟨t,h1,h2,h3,h4,hm,hq⟩ := centered_support_slot_bound x S s hs d
    ((UpperSampling.hitPairs A).card : ℝ) (inv_nonneg.mpr hn'.le)
    hzero (fun i => by change -d ≤ e i-d; linarith [hen i]) hcount hE hp
  rw [hxs] at hm hq
  refine ⟨t,h1,h2,h3,h4,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left hm hn'.le
    change (n : ℝ)*((∑ i ∈ S,e i)-(S.card : ℝ)/(n : ℝ)) ≤ _
    calc
      _ ≤ (n : ℝ)*(((s-t : ℕ) : ℝ)*d) := hh
      _ = _ := by unfold d; dsimp only [s]; field_simp
  · have hh := mul_le_mul_of_nonneg_right hq (sq_nonneg (n : ℝ))
    change (s : ℝ)*((n : ℝ)*((∑ i ∈ S,e i)-(S.card : ℝ)/(n : ℝ)))^2 ≤ _
    calc
      _ = ((s : ℝ)*((∑ i ∈ S,e i)-(S.card : ℝ)/(n : ℝ))^2)*(n : ℝ)^2 := by ring
      _ ≤ (((t : ℝ)*((s-t : ℕ) : ℝ))*(((UpperSampling.hitPairs A).card : ℝ)*d^2))*(n : ℝ)^2 := hh
      _ = _ := by unfold d; dsimp only [s]; field_simp

/-- Actual sorted top mass. h is ordered, hence h/2 unordered. -/
theorem sorted_conditioned_hit_count (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (hn : 0 < n) (htr : A.trace.re = 1)
    (hd : ∀ i, A i i = (((n : ℝ)⁻¹ : ℝ) : ℂ)) (r : ℕ)
    (hr : r ≤ n) (hpos : 0 < (n : ℝ)*(1-Capture.SpectralBridge.sortedTail r A)-(r : ℝ)) :
    let s := (UpperSampling.activeColumns A).card
    let X := (n : ℝ)*(1-Capture.SpectralBridge.sortedTail r A)-(r : ℝ)
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ r ∧ r ≤ t+(n-s) ∧ t < s ∧
      X ≤ ((s-t : ℕ) : ℝ) ∧
      (s : ℝ)*X^2 ≤ ((t : ℝ)*((s-t : ℕ) : ℝ))*(UpperSampling.hitPairs A).card := by
  classical
  let h := hA.isHermitian
  let E : Fin n ≃ I := Fintype.equivOfCardEq (Fintype.card_fin n)
  let m := min r n
  let inc : Fin m ↪ I := (Fin.castLEEmb (min_le_right r n)).trans E.toEmbedding
  let S := (Finset.univ : Finset (Fin m)).map inc
  let e := h.eigenvalues
  have e_apply (i : I) : e i = h.eigenvalues₀ (E.symm i) := by rfl
  have hcard : S.card = r := by simp [S,m,min_eq_left hr]
  let U : Matrix I I ℂ := h.eigenvectorUnitary
  have huL : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have huR : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have heig : A = U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ := by
    simpa [U,e,Unitary.conjStarAlgAut_apply,Function.comp_def,
      Matrix.star_eq_conjTranspose] using h.spectral_theorem
  have htop : (∑ i ∈ S,e i) =
      ∑ j : Fin m,h.eigenvalues₀ (Fin.castLE (min_le_right r n) j) := by
    simp only [S,Finset.sum_map,e_apply]
    apply Finset.sum_congr rfl
    intro j _
    change h.eigenvalues₀ (E.symm (E (Fin.castLE (min_le_right r n) j))) = _
    rw [Equiv.symm_apply_apply]
  have hmass : 1-Capture.SpectralBridge.sortedTail r A = ∑ i ∈ S,e i := by
    rw [Capture.SpectralBridge.sortedTail,dite_eq_left h,Capture.SpectralBridge.sortedTailOf,htr,htop]
    ring
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hX : (n : ℝ)*((∑ i ∈ S,e i)-(S.card : ℝ)/(n : ℝ)) =
      (n : ℝ)*(1-Capture.SpectralBridge.sortedTail r A)-(r : ℝ) := by
    rw [← hmass,hcard]
    field_simp
  have hp : 0 < (∑ i ∈ S,e i)-(S.card : ℝ)/(n : ℝ) := by
    by_contra hno
    have hh := mul_nonpos_of_nonneg_of_nonpos hn'.le (le_of_not_gt hno)
    rw [hX] at hh
    exact (not_le_of_gt hpos) hh
  have hh := matrix_conditioned_hit_count A U hA e hn htr huL huR heig hd
    (fun i => hA.eigenvalues_nonneg i) S hp
  dsimp only at hh ⊢
  rw [hX,hcard] at hh
  exact hh

/-- Every active vertex is the second endpoint of an actual ordered hit. -/
theorem active_card_le_ordered_hits (A : Matrix I I ℂ) :
    (UpperSampling.activeColumns A).card ≤ (UpperSampling.hitPairs A).card := by
  classical
  have hEq : (UpperSampling.hitPairs A).image Prod.snd =
      UpperSampling.activeColumns A := by
    ext j
    constructor
    · intro hj
      obtain ⟨⟨a,b⟩,hp,hj⟩ := Finset.mem_image.mp hj
      change b = j at hj
      subst j
      have hz := (UpperUnreadMatrix.hit_mem_iff A (a,b)).mp hp
      exact (UpperUnreadMatrix.active_mem_iff A b).mpr ⟨a,hz.1,hz.2⟩
    · intro hj
      obtain ⟨i,hi,hz⟩ := (UpperUnreadMatrix.active_mem_iff A j).mp hj
      exact Finset.mem_image.mpr ⟨(i,j),
        (UpperUnreadMatrix.hit_mem_iff A (i,j)).mpr ⟨hi,hz⟩,rfl⟩
  rw [← hEq]
  exact Finset.card_image_le

/-- Strict rational detector: no square roots or floor conventions needed.
    Every bad spectrum satisfies a feasible t and strict edge-energy test. -/
theorem sorted_conditioned_unread_detector (A : Matrix I I ℂ) (hA : A.PosSemidef)
    (hn : 0 < n) (htr : A.trace.re = 1)
    (hd : ∀ i, A i i = (((n : ℝ)⁻¹ : ℝ) : ℂ)) (r : ℕ)
    (hr : r ≤ n) (beta : ℝ) (hb : (r : ℝ) ≤ (n : ℝ)*beta)
    (hbad : beta < 1-Capture.SpectralBridge.sortedTail r A) :
    let s := (UpperSampling.activeColumns A).card
    let H := (UpperUnreadMatrix.unorderedHits A).card
    let x0 := (n : ℝ)*beta-r
    s ≤ 2*H ∧
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ r ∧ r ≤ t+(n-s) ∧ t < s ∧
      x0 < ((s-t : ℕ) : ℝ) ∧
      (s : ℝ)*x0^2 < ((t : ℝ)*((s-t : ℕ) : ℝ))* (2*(H : ℝ)) := by
  classical
  let s := (UpperSampling.activeColumns A).card
  let H := (UpperUnreadMatrix.unorderedHits A).card
  let x0 := (n : ℝ)*beta-r
  let X := (n : ℝ)*(1-Capture.SpectralBridge.sortedTail r A)-r
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx0 : 0 ≤ x0 := by dsimp [x0]; linarith
  have hx : x0 < X := by
    dsimp [x0,X]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left hbad hn') _
  have hp : 0 < X := hx0.trans_lt hx
  have he : H*2 = (UpperSampling.hitPairs A).card :=
    UpperUnreadMatrix.unorderedHits_card_twice A hA.isHermitian
  have hc : s ≤ 2*H := by
    have hh := active_card_le_ordered_hits A
    change s ≤ (UpperSampling.hitPairs A).card at hh
    rw [← he,Nat.mul_comm] at hh
    exact hh
  obtain ⟨t,h1,h2,h3,h4,h5,h6⟩ :=
    sorted_conditioned_hit_count A hA hn htr hd r hr hp
  have hs : 0 < (s : ℝ) := by
    exact_mod_cast (show 0 < s by omega)
  have hsq : x0^2 < X^2 := by
    nlinarith [mul_pos (sub_pos.mpr hx) (add_pos_of_nonneg_of_pos hx0 hp)]
  have hh := (mul_lt_mul_of_pos_left hsq hs).trans_le h6
  rw [← he] at hh
  push_cast at hh
  refine ⟨hc,t,h1,h2,h3,h4,hx.trans_le h5,?_⟩
  simpa [mul_comm,s,H,x0] using hh

/-- Actual finite domain for the unordered hit count. -/
theorem unorderedHits_card_le_active_pairs (A : Matrix I I ℂ)
    (hA : A.IsHermitian) :
    (UpperUnreadMatrix.unorderedHits A).card ≤
      ((UpperSampling.activeColumns A).card).choose 2 := by
  have hh : UpperUnreadMatrix.unorderedHits A ⊆
      (UpperSampling.activeColumns A).powersetCard 2 := by
    intro E hE
    have hs := UpperUnreadMatrix.unorderedHits_shape A hA E hE
    exact Finset.mem_powersetCard.mpr ⟨hs.2,hs.1⟩
  have hc := Finset.card_le_card hh
  rwa [Finset.card_powersetCard] at hc

end UpperIntegrated

#print axioms UpperIntegrated.centered_support_slot_bound
#print axioms UpperIntegrated.sorted_conditioned_hit_count
