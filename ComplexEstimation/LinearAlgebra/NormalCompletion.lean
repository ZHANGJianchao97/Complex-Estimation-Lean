import ComplexEstimation.LinearAlgebra.DefectGrams
import ComplexEstimation.LinearAlgebra.PrescribedPhase

noncomputable section
namespace CEPPT
open Matrix
open scoped Matrix ComplexConjugate
abbrev Ext := Fin 3 ⊕ Unit
def scalar (z : ℂ) : Matrix Unit Unit ℂ := fun _ _ => z
def completion (B : Mat3) (x y : Vec3) (ν z : ℂ) : Matrix Ext Ext ℂ :=
  fromBlocks B (ν • col x) (col y)ᴴ (scalar z)

theorem col_add (x y : Vec3) : col (x+y) = col x + col y := rfl
theorem col_smul (a : ℂ) (x : Vec3) : col (a • x) = a • col x := rfl
theorem scalar_adj (a : ℂ) : (scalar a)ᴴ = scalar (conj a) := rfl
theorem column_mul_scalar (X : Matrix (Fin 3) Unit ℂ) (z : ℂ) : X * scalar z = z • X := by
  ext i j
  simp [Matrix.mul_apply, scalar, mul_comm]

theorem scalar_gram (x : Vec3) : (col x)ᴴ * col x = scalar (inner ℂ x x) := by
  ext i j
  cases i
  cases j
  simp [inner_trace, scalar, Matrix.trace, Matrix.diag]

/-- Correctly prescribed compression of both products, with the phase on the x-column. -/
theorem prescribed_normal_completion (B C : Mat3) (x y : Vec3)
    (h₁ : C - B * Bᴴ = outer x) (h₂ : C - Bᴴ * B = outer y)
    (hxy : LinearIndependent ℂ ![x,y]) :
    ∃ ν z : ℂ, ‖ν‖ = 1 ∧
      let N := completion B x y ν z
      Nᴴ*N = N*Nᴴ ∧ N.toBlocks₁₁ = B ∧ (Nᴴ*N).toBlocks₁₁ = C ∧ (N*Nᴴ).toBlocks₁₁ = C := by
  obtain ⟨hg,hx,hy,hn⟩ := defect_grams B C x y h₁ h₂
  obtain ⟨ν,z,hν,he⟩ := prescribed_phase x y _ _ hxy hg hx hy hn
  have hc : ν * star ν = 1 := by
    change ν * conj ν = 1
    rw [RCLike.mul_conj, hν]
    norm_num
  have hc' : star ν * ν = 1 := by rwa [mul_comm]
  have hL : Bᴴ*B + col y * (col y)ᴴ = C := by rw [← outer, ← h₂]; abel
  have hR : B*Bᴴ + (ν • col x) * (ν • col x)ᴴ = C := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul,
      ← outer, ← h₁]
    abel
  have hU : Bᴴ * (ν • col x) + col y * scalar z =
      B * col y + (ν • col x) * (scalar z)ᴴ := by
    have h := congrArg col he
    simp only [col_add, col_smul, col_act] at h
    rw [Matrix.mul_smul, column_mul_scalar, scalar_adj, column_mul_scalar, smul_smul,
      mul_comm (conj z) ν]
    exact h
  have hD := congrArg Matrix.conjTranspose hU
  simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose] at hD
  have hS : (ν • col x)ᴴ * (ν • col x) + (scalar z)ᴴ * scalar z =
      (col y)ᴴ * col y + scalar z * (scalar z)ᴴ := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc',
      one_smul, scalar_gram, scalar_gram, hg]
    congr 1
    ext i j
    simp [Matrix.mul_apply, scalar, Matrix.conjTranspose_apply, mul_comm]
  refine ⟨ν,z,hν,?_⟩
  dsimp only [completion]
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_conjTranspose,
    toBlocks_fromBlocks₁₁, hL, hR, hU, hD, hS, and_self]

/-- Collinearity forces the two defects to agree, even when both vanish. -/
theorem dependent_defects (B C : Mat3) (x y : Vec3)
    (h₁ : C - B * Bᴴ = outer x) (h₂ : C - Bᴴ * B = outer y)
    (hxy : ¬ LinearIndependent ℂ ![x,y]) :
    outer x = outer y ∧ Bᴴ * B = B * Bᴴ := by
  have hg := (defect_grams B C x y h₁ h₂).1
  have he : outer x = outer y := by
    by_cases hy : y = 0
    · subst y
      have hx : x = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp (by simpa using hg)
      rw [hx]
    · have h : ¬ (y ≠ 0 ∧ ∀ c : ℂ, c • y ≠ x) := by
        simpa [linearIndependent_fin2] using hxy
      obtain ⟨c,hc⟩ : ∃ c : ℂ, c • y = x := by push_neg at h; exact h hy
      subst x
      have hn : inner ℂ y y ≠ 0 := inner_self_ne_zero.mpr hy
      rw [inner_smul_left, inner_smul_right] at hg
      have hunit : c * star c = 1 := by
        apply mul_right_cancel₀ hn
        simpa [mul_assoc,mul_left_comm,mul_comm] using hg
      rw [mul_comm] at hunit
      simp only [outer, col_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hunit, one_smul]
  refine ⟨he,?_⟩
  have hh := h₁.trans (he.trans h₂.symm)
  exact (sub_right_inj.mp hh).symm
end CEPPT