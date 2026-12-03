import ComplexEstimation.Cones.PPTBasics
import ComplexEstimation.LinearAlgebra.ComplexAlgebra

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The index n ⊕ n is the direct-sum model of the auxiliary two-level tensor factor.
Only the auxiliary indices are transposed; the quantum indices are retained. -/
def partialTranspose (Y : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ
  | Sum.inl i, Sum.inl j => Y (Sum.inl i) (Sum.inl j)
  | Sum.inl i, Sum.inr j => Y (Sum.inr i) (Sum.inl j)
  | Sum.inr i, Sum.inl j => Y (Sum.inl i) (Sum.inr j)
  | Sum.inr i, Sum.inr j => Y (Sum.inr i) (Sum.inr j)

def moment (C B : Matrix n n ℂ) :=
  Matrix.fromBlocks (1 : Matrix n n ℂ) C Cᴴ B

/-- The actual PSD-and-positive-partial-transpose cone, without a Schur assumption. -/
def IsPPT (Y : Matrix (n ⊕ n) (n ⊕ n) ℂ) : Prop :=
  Y.PosSemidef ∧ (partialTranspose Y).PosSemidef

theorem partialTranspose_fromBlocks (A U V D : Matrix n n ℂ) :
    partialTranspose (Matrix.fromBlocks A U V D) =
      Matrix.fromBlocks A V U D := by
  ext i j
  cases i <;> cases j <;> rfl

theorem partialTranspose_involutive (Y : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    partialTranspose (partialTranspose Y) = Y := by
  ext i j
  cases i <;> cases j <;> rfl

theorem partialTranspose_add (Y Z : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    partialTranspose (Y + Z) = partialTranspose Y + partialTranspose Z := by
  ext i j
  cases i <;> cases j <;> rfl

theorem partialTranspose_smul (c : ℂ) (Y : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    partialTranspose (c • Y) = c • partialTranspose Y := by
  ext i j
  cases i <;> cases j <;> rfl

theorem moment_partialTranspose (C B : Matrix n n ℂ) :
    partialTranspose (moment C B) =
      Matrix.fromBlocks (1 : Matrix n n ℂ) Cᴴ C B :=
  partialTranspose_fromBlocks _ _ _ _

theorem moment_hermitian (C B : Matrix n n ℂ) (hB : B.IsHermitian) :
    (moment C B).IsHermitian := by
  exact Matrix.IsHermitian.fromBlocks Matrix.isHermitian_one rfl hB

theorem normalizedPPT_iff (C B : Matrix n n ℂ) :
    IsPPT (moment C B) ↔
      (B - Cᴴ * C).PosSemidef ∧ (B - C * Cᴴ).PosSemidef := by
  unfold IsPPT moment
  rw [partialTranspose_fromBlocks]
  exact and_congr (normalized_schur C B) (normalized_schur_adjoint C B)

theorem estimatorPPT_iff {X₁ X₂ : Matrix n n ℂ}
    (h₁ : X₁.IsHermitian) (h₂ : X₂.IsHermitian) (B : Matrix n n ℂ) :
    IsPPT (moment (complexEstimator X₁ X₂) B) ↔
      (B - (secondMoment X₁ X₂ + commutatorTerm X₁ X₂)).PosSemidef ∧
      (B - (secondMoment X₁ X₂ - commutatorTerm X₁ X₂)).PosSemidef := by
  rw [normalizedPPT_iff, estimator_adjoint_mul h₁ h₂, estimator_mul_adjoint h₁ h₂]

theorem estimatorPPT_completion_iff {X₁ X₂ : Matrix n n ℂ}
    (h₁ : X₁.IsHermitian) (h₂ : X₂.IsHermitian) (B : Matrix n n ℂ) :
    IsPPT (moment (complexEstimator X₁ X₂) B) ↔
      ((B - secondMoment X₁ X₂) - commutatorTerm X₁ X₂).PosSemidef ∧
      ((B - secondMoment X₁ X₂) + commutatorTerm X₁ X₂).PosSemidef := by
  rw [estimatorPPT_iff h₁ h₂]
  have hminus : B - (secondMoment X₁ X₂ + commutatorTerm X₁ X₂) =
      (B - secondMoment X₁ X₂) - commutatorTerm X₁ X₂ := by abel
  have hplus : B - (secondMoment X₁ X₂ - commutatorTerm X₁ X₂) =
      (B - secondMoment X₁ X₂) + commutatorTerm X₁ X₂ := by abel
  rw [hminus, hplus]

#print axioms partialTranspose_fromBlocks
#print axioms partialTranspose_involutive
#print axioms partialTranspose_add
#print axioms partialTranspose_smul
#print axioms moment_partialTranspose
#print axioms moment_hermitian
#print axioms normalizedPPT_iff
#print axioms estimatorPPT_iff
#print axioms estimatorPPT_completion_iff
end ComplexEstimation