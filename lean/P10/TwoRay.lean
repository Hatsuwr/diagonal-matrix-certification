module

public import P10.TwoCoordinates

@[expose] public section

/-! Combining individual isolated coordinates with the chosen
one-dimensional pair subspace. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

def ray (u : ℂ) : Block := (2 : ℝ)⁻¹ • ((1 : Block)+swing u)

theorem ray_score {u : ℂ} (hu : ‖u‖ = 1) : ray u * swing u = ray u := by
  rw [ray,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,swing_square hu,add_comm]

theorem ray_idem {u : ℂ} (hu : ‖u‖ = 1) : ray u * ray u = ray u := by
  calc
    ray u * ray u = (2 : ℝ)⁻¹ • (ray u + ray u * swing u) := by
      conv_lhs => rhs; rw [ray]
      rw [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one]
    _ = ray u := by
      rw [ray_score hu,←two_smul ℝ,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℝ)≠0),one_smul]

theorem ray_herm (u : ℂ) : (ray u).IsHermitian := by
  rw [IsHermitian,ray,conjTranspose_smul,star_trivial,conjTranspose_add,
    conjTranspose_one,(swing_herm u).eq]

theorem ray_trace (u : ℂ) : (ray u).trace.re = 1 := by
  rw [ray,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,Matrix.trace_add,swing_trace,
    add_zero,trace_I]
  norm_num [Pair]

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {T : Finset I}
    {J : Matrix I Pair ℂ}

def axes (T : Finset I) := diagR (fun i => if i ∈ T then 1 else 0)

omit [Fintype I] in
theorem axes_herm (T : Finset I) : (axes T).IsHermitian := diagR_star _

theorem axes_idem (T : Finset I) : axes T * axes T = axes T := by
  unfold axes
  rw [diagR_mul]
  congr 1
  funext i
  split <;> simp

theorem axes_trace (T : Finset I) : (axes T).trace.re = T.card := by
  rw [axes,diagR_trace]
  simp

theorem axes_zero (hi : i ∉ T) (hj : j ∉ T) : axes T * plane i j = 0 := by
  ext a b
  by_cases h : a ∈ T
  · have hai : a ≠ i := fun he => hi (he ▸ h)
    have haj : a ≠ j := fun he => hj (he ▸ h)
    fin_cases b <;> simp [axes,diagR,Matrix.diagonal_mul,plane,hai,haj]
  · simp [axes,diagR,Matrix.diagonal_mul,h]

def combine (J : Matrix I Pair ℂ) (T : Finset I) (M : Block) :=
  axes T + J*M*Jᴴ

omit [Fintype I] in
theorem combine_herm (J : Matrix I Pair ℂ) (T : Finset I) {M : Block}
    (hm : M.IsHermitian) : (combine J T M).IsHermitian := by
  rw [IsHermitian,combine,conjTranspose_add,(axes_herm T).eq,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_conjTranspose,hm.eq,Matrix.mul_assoc]

theorem combine_trace (hJ : Jᴴ*J=1) (T : Finset I) (M : Block) :
    (combine J T M).trace.re = T.card + M.trace.re := by
  rw [combine,Matrix.trace_add,Complex.add_re,axes_trace,Matrix.trace_mul_cycle,
    hJ,Matrix.one_mul]

theorem combine_plane (hJ : Jᴴ*J=1) (hT : axes T * J = 0) (M : Block) :
    combine J T M * J = J*M := by
  rw [combine,Matrix.add_mul,hT,zero_add,Matrix.mul_assoc,hJ,Matrix.mul_one]

theorem combine_mul (hJ : Jᴴ*J=1) (hT : axes T * J = 0) (M N : Block) :
    combine J T M * combine J T N = combine J T (M*N) := by
  have ht : Jᴴ*axes T=0 := by
    have he := congrArg Matrix.conjTranspose hT
    rwa [conjTranspose_mul,(axes_herm T).eq,conjTranspose_zero] at he
  have he : combine J T M * axes T = axes T := by
    rw [combine,Matrix.add_mul,axes_idem,Matrix.mul_assoc,ht,Matrix.mul_zero,add_zero]
  rw [show combine J T N=axes T + J*N*Jᴴ from rfl,Matrix.mul_add,he,
    ←Matrix.mul_assoc,←Matrix.mul_assoc,combine_plane hJ hT,Matrix.mul_assoc J M N]
  rfl

theorem combine_proj (hJ : Jᴴ*J=1) (hT : axes T * J = 0) {u : ℂ} (hu : ‖u‖ = 1) :
    Proj (T.card+1) (combine J T (ray u)) := by
  have he := combine_mul hJ hT (ray u) (ray u)
  rw [ray_idem hu] at he
  refine ⟨combine_herm _ _ (ray_herm _),he,?_⟩
  have ht := Capture.trace_rank _ he
  rw [combine_trace hJ,ray_trace] at ht
  exact Nat.cast_le (α := ℝ) |>.mp (by push_cast; exact ht.ge)

end P10.Two
#print axioms P10.Two.ray_idem
#print axioms P10.Two.combine_proj
