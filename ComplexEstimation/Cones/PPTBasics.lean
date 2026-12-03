import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Normalized PPT Schur-complement pilot
Scope: exactly the two finite-complex-matrix Schur equivalences.
The manuscript and its estimator/optimization statements are not modified.
-/

set_option autoImplicit false

namespace ComplexEstimation

open Matrix
open scoped Matrix ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The normalized moment matrix is PSD iff its Schur complement is PSD. -/
theorem normalized_schur (C B : Matrix n n ℂ) :
    (Matrix.fromBlocks (1 : Matrix n n ℂ) C Cᴴ B).PosSemidef ↔
      (B - Cᴴ * C).PosSemidef := by
  letI : Invertible (1 : Matrix n n ℂ) := invertibleOne
  simpa using
    (Matrix.PosDef.fromBlocks₁₁ C B
      (Matrix.PosDef.one : (1 : Matrix n n ℂ).PosDef))

/-- Swapping the off-diagonal blocks gives the second normalized Schur test. -/
theorem normalized_schur_adjoint (C B : Matrix n n ℂ) :
    (Matrix.fromBlocks (1 : Matrix n n ℂ) Cᴴ C B).PosSemidef ↔
      (B - C * Cᴴ).PosSemidef := by
  letI : Invertible (1 : Matrix n n ℂ) := invertibleOne
  simpa using
    (Matrix.PosDef.fromBlocks₁₁ Cᴴ B
      (Matrix.PosDef.one : (1 : Matrix n n ℂ).PosDef))

#print axioms normalized_schur
#print axioms normalized_schur_adjoint

end ComplexEstimation