import Mathlib.LinearAlgebra.Matrix.PosDef

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

def complexEstimator (X₁ X₂ : Matrix n n ℂ) := X₁ + Complex.I • X₂
def secondMoment (X₁ X₂ : Matrix n n ℂ) := X₁ ^ 2 + X₂ ^ 2
def commutatorTerm (X₁ X₂ : Matrix n n ℂ) :=
  Complex.I • (X₁ * X₂ - X₂ * X₁)

theorem complexEstimator_adjoint {X₁ X₂ : Matrix n n ℂ}
    (h₁ : X₁.IsHermitian) (h₂ : X₂.IsHermitian) :
    (complexEstimator X₁ X₂)ᴴ = X₁ - Complex.I • X₂ := by
  simp [complexEstimator, h₁.eq, h₂.eq, sub_eq_add_neg]

theorem estimator_adjoint_mul {X₁ X₂ : Matrix n n ℂ}
    (h₁ : X₁.IsHermitian) (h₂ : X₂.IsHermitian) :
    (complexEstimator X₁ X₂)ᴴ * complexEstimator X₁ X₂ =
      secondMoment X₁ X₂ + commutatorTerm X₁ X₂ := by
  rw [complexEstimator_adjoint h₁ h₂]
  simp [complexEstimator, secondMoment, commutatorTerm, sub_mul, mul_sub,
    add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, smul_sub, pow_two] <;> abel

theorem estimator_mul_adjoint {X₁ X₂ : Matrix n n ℂ}
    (h₁ : X₁.IsHermitian) (h₂ : X₂.IsHermitian) :
    complexEstimator X₁ X₂ * (complexEstimator X₁ X₂)ᴴ =
      secondMoment X₁ X₂ - commutatorTerm X₁ X₂ := by
  rw [complexEstimator_adjoint h₁ h₂]
  simp [complexEstimator, secondMoment, commutatorTerm, sub_mul, mul_sub,
    add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, smul_sub, pow_two] <;> abel

theorem secondMoment_hermitian {X₁ X₂ : Matrix n n ℂ}
    (h₁ : X₁.IsHermitian) (h₂ : X₂.IsHermitian) :
    (secondMoment X₁ X₂).IsHermitian :=
  (h₁.pow 2).add (h₂.pow 2)

theorem commutatorTerm_hermitian {X₁ X₂ : Matrix n n ℂ}
    (h₁ : X₁.IsHermitian) (h₂ : X₂.IsHermitian) :
    (commutatorTerm X₁ X₂).IsHermitian := by
  change (commutatorTerm X₁ X₂)ᴴ = commutatorTerm X₁ X₂
  simp [commutatorTerm, h₁.eq, h₂.eq, smul_sub] <;> abel

theorem secondMoment_psd {X₁ X₂ : Matrix n n ℂ}
    (h₁ : X₁.IsHermitian) (h₂ : X₂.IsHermitian) :
    (secondMoment X₁ X₂).PosSemidef := by
  have p₁ : (X₁ ^ 2).PosSemidef := by
    simpa [pow_two, h₁.eq] using Matrix.posSemidef_conjTranspose_mul_self X₁
  have p₂ : (X₂ ^ 2).PosSemidef := by
    simpa [pow_two, h₂.eq] using Matrix.posSemidef_conjTranspose_mul_self X₂
  exact p₁.add p₂

#print axioms complexEstimator_adjoint
#print axioms estimator_adjoint_mul
#print axioms estimator_mul_adjoint
#print axioms secondMoment_hermitian
#print axioms commutatorTerm_hermitian
#print axioms secondMoment_psd
end ComplexEstimation