import ComplexEstimation.Blocks.BlockReassembly

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem embedQuantum_fromBlocks {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix n m ℂ) (A U V D : Matrix m m ℂ) :
    embedQuantum J (Matrix.fromBlocks A U V D) =
      Matrix.fromBlocks (J * A * Jᴴ) (J * U * Jᴴ) (J * V * Jᴴ) (J * D * Jᴴ) := by
  simp [embedQuantum, rectangularLift, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose]

theorem embedQuantum_partialTranspose {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix n m ℂ) (Y : Matrix (m ⊕ m) (m ⊕ m) ℂ) :
    partialTranspose (embedQuantum J Y) = embedQuantum J (partialTranspose Y) := by
  obtain ⟨A, U, V, D, rfl⟩ :
      ∃ A U V D : Matrix m m ℂ, Y = Matrix.fromBlocks A U V D :=
    ⟨Y.toBlocks₁₁, Y.toBlocks₁₂, Y.toBlocks₂₁, Y.toBlocks₂₂,
      (Matrix.fromBlocks_toBlocks Y).symm⟩
  simp only [embedQuantum_fromBlocks, partialTranspose_fromBlocks]

theorem embedQuantum_ppt {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix n m ℂ) {Y : Matrix (m ⊕ m) (m ⊕ m) ℂ} (hY : IsPPT Y) :
    IsPPT (embedQuantum J Y) := by
  refine ⟨hY.1.mul_mul_conjTranspose_same (rectangularLift J), ?_⟩
  rw [embedQuantum_partialTranspose]
  exact hY.2.mul_mul_conjTranspose_same (rectangularLift J)

theorem embedQuantum_compression {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix n m ℂ) (Y : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    embedQuantum J (embedQuantum Jᴴ Y) =
      auxiliaryLift (J * Jᴴ) * Y * auxiliaryLift (J * Jᴴ) := by
  have hs : rectangularLift Jᴴ = (rectangularLift J)ᴴ := by
    simp [rectangularLift, Matrix.fromBlocks_conjTranspose]
  have hp : rectangularLift J * (rectangularLift J)ᴴ = auxiliaryLift (J * Jᴴ) := by
    simp [rectangularLift, auxiliaryLift, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose]
  unfold embedQuantum
  rw [hs, Matrix.conjTranspose_conjTranspose]
  calc
    _ = (rectangularLift J * (rectangularLift J)ᴴ) * Y *
        (rectangularLift J * (rectangularLift J)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hp]

theorem compressed_moment_normalized {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix n m ℂ) (hJ : Jᴴ * J = 1) (C B : Matrix n n ℂ) :
    embedQuantum Jᴴ (moment C B) = moment (Jᴴ * C * J) (Jᴴ * B * J) := by
  unfold moment
  rw [embedQuantum_fromBlocks]
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hJ]

#print axioms embedQuantum_fromBlocks
#print axioms embedQuantum_partialTranspose
#print axioms embedQuantum_ppt
#print axioms embedQuantum_compression
#print axioms compressed_moment_normalized
end ComplexEstimation