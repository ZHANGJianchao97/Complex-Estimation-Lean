import ComplexEstimation.Cones.RealComplexAffine
import ComplexEstimation.Blocks.CommonBlockExactness

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem commute_linear_tangents {D₁ D₂ P : Matrix n n ℂ}
    (h₁ : Commute D₁ P) (h₂ : Commute D₂ P) (a b : ℂ) :
    Commute (a • D₁ + b • D₂) P := by
  change (a • D₁ + b • D₂) * P = P * (a • D₁ + b • D₂)
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, h₁.eq, h₂.eq]

/-- Pinching commutation conditions can be supplied on the actual two real tangents.
Their Wirtinger combinations then inherit commutation by proved algebra. -/
theorem common_block_pinching_from_real_data {r : ℕ}
    (P : Fin r → Matrix n n ℂ) (hpart : IsProjectionPartition P)
    (ρ E₁ E₂ C B : Matrix n n ℂ)
    (hcρ : ∀ s, Commute ρ (P s)) (hc₁ : ∀ s, Commute E₁ (P s))
    (hc₂ : ∀ s, Commute E₂ (P s))
    (hPPT : IsPPT (moment C B))
    (ha : ComplexAffine ρ (wirtingerMinus E₁ E₂) (wirtingerPlus E₁ E₂) C) :
    IsPPT (moment (quantumPinch P C) (quantumPinch P B)) ∧
      ComplexAffine ρ (wirtingerMinus E₁ E₂) (wirtingerPlus E₁ E₂) (quantumPinch P C) ∧
      realTrace (ρ * quantumPinch P B) = realTrace (ρ * B) := by
  have hm (s : Fin r) : Commute (wirtingerMinus E₁ E₂) (P s) := by
    change wirtingerMinus E₁ E₂ * P s = P s * wirtingerMinus E₁ E₂
    simp only [wirtingerMinus, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_sub, (hc₁ s).eq, (hc₂ s).eq]
  have hp (s : Fin r) : Commute (wirtingerPlus E₁ E₂) (P s) := by
    change wirtingerPlus E₁ E₂ * P s = P s * wirtingerPlus E₁ E₂
    simp only [wirtingerPlus, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, (hc₁ s).eq, (hc₂ s).eq]
  exact common_block_pinching_preserves_data P hpart ρ _ _ C B hcρ hm hp hPPT ha

#print axioms commute_linear_tangents
#print axioms common_block_pinching_from_real_data
end ComplexEstimation