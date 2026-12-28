module

public import P10.TwoDual

@[expose] public section

/-! Equalizing the compression of an orthogonal projector to a plane.
The correction is supported in the projector range, costs at most
one minus the smaller eigenvalue in trace, and works at eigenvalue zero. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

abbrev Pair := Fin 2
abbrev Block := Matrix Pair Pair ℂ

def bottom (a : Pair → ℝ) := min (a 0) (a 1)
def adjust (b t : ℝ) := (t-b) / (t*t)

theorem bottom_le (a : Pair → ℝ) (i : Pair) : bottom a ≤ a i := by
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem adjust_props {b t : ℝ} (hb : 0 ≤ b) (h : b ≤ t) (ht : t ≤ 1) :
    0 ≤ adjust b t ∧ 0 ≤ adjust b t - adjust b t * t * adjust b t ∧
    t - t * adjust b t * t = b ∧ adjust b t * t ≤ 1-b := by
  rcases (hb.trans h).eq_or_lt with h₀|h₀
  · have hb' : b = 0 := by linarith
    simp [adjust,←h₀,hb']
  have hn := mul_pos h₀ h₀
  have ha : 0 ≤ adjust b t := div_nonneg (by linarith) hn.le
  have he : adjust b t * t * t = t-b := by
    rw [mul_assoc,adjust,div_mul_cancel₀ _ hn.ne']
  have he' : adjust b t * t ≤ 1-b :=
    (mul_le_mul_iff_left₀ h₀).mp (by rw [he]; nlinarith)
  refine ⟨ha,?_,by linarith,he'⟩
  have hq := mul_le_mul_of_nonneg_right (show adjust b t * t ≤ 1 by linarith) ha
  linarith

theorem adjust_trace (a : Pair → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    ∑ i, adjust (bottom a) (a i) * a i ≤ 1 - bottom a := by
  rw [Fin.sum_univ_two]
  rcases le_total (a 0) (a 1) with h|h
  · rw [bottom,min_eq_left h]
    have he : adjust (a 0) (a 0) = 0 := by simp [adjust]
    rw [he,zero_mul,zero_add]
    exact (adjust_props (ha 0).1 h (ha 1).2).2.2.2
  · rw [bottom,min_eq_right h]
    have he : adjust (a 1) (a 1) = 0 := by simp [adjust]
    rw [he,zero_mul,add_zero]
    exact (adjust_props (ha 1).1 h (ha 0).2).2.2.2

theorem diagR_sub (a b : Pair → ℝ) :
    diagR a - diagR b = diagR (fun i => a i - b i) := by
  ext i j
  by_cases h : i = j <;> simp [diagR,h]

theorem diagR_one (b : ℝ) : diagR (fun _ : Pair => b) = b • (1 : Block) := by
  ext i j
  by_cases h : i = j <;> simp [diagR,h]

theorem diagR_psd {a : Pair → ℝ} (ha : ∀ i, 0 ≤ a i) : (diagR a).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (ha i)

theorem block_diagonal {C : Block} (hC : C.PosSemidef) (hD : (1-C).PosSemidef) :
    ∃ (V : Block) (a : Pair → ℝ), Vᴴ*V = 1 ∧ V*Vᴴ = 1 ∧ C = V*diagR a*Vᴴ ∧
      ∀ i, 0 ≤ a i ∧ a i ≤ 1 := by
  let V : Block := hC.isHermitian.eigenvectorUnitary
  let a := hC.isHermitian.eigenvalues
  have hV : Vᴴ*V = 1 := Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary
  have he : C = V*diagR a*Vᴴ := by
    simpa [V,diagR,a,Unitary.conjStarAlgAut_apply,Function.comp_def,
      Matrix.star_eq_conjTranspose] using hC.isHermitian.spectral_theorem
  refine ⟨V,a,hV,Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary,he,
    fun i => ⟨hC.eigenvalues_nonneg i,?_⟩⟩
  have h := hD.conjTranspose_mul_mul_same V
  rw [mul_sub,mul_one,sub_mul,hV,he,←Matrix.mul_assoc,←Matrix.mul_assoc,hV,
    one_mul,Matrix.mul_assoc,hV,mul_one] at h
  have hi := Complex.re_le_re (h.diag_nonneg (i := i))
  simpa [diagR] using hi

theorem block_adjust {C : Block} (hC : C.PosSemidef) (hD : (1-C).PosSemidef) :
    ∃ (b : ℝ) (M : Block), 0 ≤ b ∧ b ≤ 1 ∧ M.PosSemidef ∧
      (M-M*C*M).PosSemidef ∧ C-C*M*C = b • (1 : Block) ∧ (M*C).trace.re ≤ 1-b := by
  obtain ⟨V,a,hV,hV',he,ha⟩ := block_diagonal hC hD
  let b := bottom a
  let w := fun i => adjust b (a i)
  have hb : 0 ≤ b := le_min (ha 0).1 (ha 1).1
  have hw (i : Pair) := adjust_props hb (bottom_le a i) (ha i).2
  let go := fun x => V*diagR x*Vᴴ
  have mul (x y : Pair → ℝ) : go x * go y = go (fun i => x i * y i) := by
    calc
      _ = V*diagR x*(Vᴴ*V)*diagR y*Vᴴ := by simp only [go,Matrix.mul_assoc]
      _ = _ := by rw [hV,mul_one,Matrix.mul_assoc V,diagR_mul]
  have sub (x y : Pair → ℝ) : go x - go y = go (fun i => x i - y i) := by
    unfold go
    rw [←sub_mul,←mul_sub,diagR_sub]
  have hC' : C = go a := he
  refine ⟨b,go w,hb,(bottom_le a 0).trans (ha 0).2,
    (diagR_psd (a := w) (fun i => (hw i).1)).mul_mul_conjTranspose_same V,?_,?_,?_⟩
  · rw [hC',mul,mul,sub]
    exact (diagR_psd (fun i => (hw i).2.1)).mul_mul_conjTranspose_same V
  · rw [hC',mul,mul,sub]
    have he' : (fun i => a i - a i * w i * a i) = fun _ => b :=
      funext fun i => (hw i).2.2.1
    rw [he']
    unfold go
    rw [diagR_one,Matrix.mul_smul,Matrix.smul_mul,mul_one,hV']
  · rw [hC',mul]
    unfold go
    rw [Matrix.trace_mul_cycle,hV,one_mul,diagR_trace]
    exact adjust_trace a ha

end P10.Two
#print axioms P10.Two.adjust_props
#print axioms P10.Two.block_adjust
