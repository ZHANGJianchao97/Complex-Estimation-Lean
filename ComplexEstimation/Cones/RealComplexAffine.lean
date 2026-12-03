import ComplexEstimation.Cones.ExactConeFormulations

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

def realEstimatorPart (C : Matrix n n ℂ) := (1 / 2 : ℂ) • (C + Cᴴ)
def imagEstimatorPart (C : Matrix n n ℂ) := (-Complex.I / 2 : ℂ) • (C - Cᴴ)

theorem realEstimatorPart_hermitian (C : Matrix n n ℂ) :
    (realEstimatorPart C).IsHermitian := by
  change (realEstimatorPart C)ᴴ = realEstimatorPart C
  simp [realEstimatorPart, smul_add, add_comm]

theorem imagEstimatorPart_hermitian (C : Matrix n n ℂ) :
    (imagEstimatorPart C).IsHermitian := by
  change (imagEstimatorPart C)ᴴ = imagEstimatorPart C
  ext i j
  simp [imagEstimatorPart, Matrix.conjTranspose_apply] <;> ring

theorem estimator_parts_reconstruct (C : Matrix n n ℂ) :
    complexEstimator (realEstimatorPart C) (imagEstimatorPart C) = C := by
  have hi : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
    field_simp
    simp
  simp only [complexEstimator, realEstimatorPart, imagEstimatorPart, smul_smul, hi]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem hermitian_trace_product_real {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = (realTrace (A * B) : ℂ) := by
  have hs : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have him : (A * B).trace.im = 0 := by
    have h := congrArg Complex.im hs
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  apply Complex.ext
  · rfl
  · simpa using him

def wirtingerMinus (E₁ E₂ : Matrix n n ℂ) := (1 / 2 : ℂ) • (E₁ - Complex.I • E₂)
def wirtingerPlus (E₁ E₂ : Matrix n n ℂ) := (1 / 2 : ℂ) • (E₁ + Complex.I • E₂)

def RealAffine (ρ E₁ E₂ X₁ X₂ : Matrix n n ℂ) : Prop :=
  realTrace (ρ * X₁) = 0 ∧ realTrace (ρ * X₂) = 0 ∧
  realTrace (E₁ * X₁) = 1 ∧ realTrace (E₁ * X₂) = 0 ∧
  realTrace (E₂ * X₁) = 0 ∧ realTrace (E₂ * X₂) = 1

/-- Appendix A's real/complex local-unbiasedness equivalence in whitened coordinates. -/
theorem real_complex_affine_iff {ρ E₁ E₂ X₁ X₂ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hE₁ : E₁.IsHermitian) (hE₂ : E₂.IsHermitian)
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian) :
    ComplexAffine ρ (wirtingerMinus E₁ E₂) (wirtingerPlus E₁ E₂)
        (complexEstimator X₁ X₂) ↔ RealAffine ρ E₁ E₂ X₁ X₂ := by
  simp only [ComplexAffine, complexEstimator, wirtingerMinus, wirtingerPlus,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, hermitian_trace_product_real hρ hX₁, hermitian_trace_product_real hρ hX₂,
    hermitian_trace_product_real hE₁ hX₁, hermitian_trace_product_real hE₁ hX₂,
    hermitian_trace_product_real hE₂ hX₁, hermitian_trace_product_real hE₂ hX₂]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq]
  simp only [hhalf]
  simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  norm_num at *
  simp only [RealAffine, and_assoc]
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

#print axioms realEstimatorPart_hermitian
#print axioms imagEstimatorPart_hermitian
#print axioms estimator_parts_reconstruct
#print axioms hermitian_trace_product_real
#print axioms real_complex_affine_iff
end ComplexEstimation