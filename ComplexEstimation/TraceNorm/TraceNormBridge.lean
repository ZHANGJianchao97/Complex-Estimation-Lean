import ComplexEstimation.TraceNorm.SquareRootTrace

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The finite matrix trace-norm value Tr(sqrt(A-adjoint*A)).
A normed-space instance for this quantity is not assumed or needed. -/
def matrixTraceNorm (A : Matrix n n ℂ) : ℝ :=
  realTrace (CFC.sqrt (Aᴴ * A))

theorem spectralAbs_mul_self {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    spectralAbs hA * spectralAbs hA = A * A := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let E : Matrix n n ℂ := Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ))
  have hu : star U * U = 1 := unitary.star_mul_self_of_mem hA.eigenvectorUnitary.prop
  have hD : U * D * star U = A := hA.spectral_theorem.symm
  have prod (F G : Matrix n n ℂ) :
      (U * F * star U) * (U * G * star U) = U * (F * G) * star U := by
    calc
      _ = U * F * (star U * U) * G * star U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hEE : E * E = D * D := by
    simp only [E, D, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact_mod_cast (show |hA.eigenvalues i| * |hA.eigenvalues i| =
        hA.eigenvalues i * hA.eigenvalues i by nlinarith [sq_abs (hA.eigenvalues i)])
  change (U * E * star U) * (U * E * star U) = A * A
  rw [prod, hEE, ← prod, hD]

theorem spectralAbs_eq_sqrt {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    spectralAbs hA = CFC.sqrt (Aᴴ * A) := by
  rw [hA.eq]
  exact (CFC.sqrt_unique (spectralAbs_mul_self hA) (spectralAbs_psd hA).nonneg).symm

theorem matrixTraceNorm_eq_eigen_sum {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    matrixTraceNorm A = hermitianTraceNorm hA := by
  unfold matrixTraceNorm
  rw [← spectralAbs_eq_sqrt hA, spectralAbs_trace]

theorem matrixTraceNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ matrixTraceNorm A :=
  (RCLike.nonneg_iff.mp (CFC.sqrt_nonneg (Aᴴ * A)).posSemidef.trace_nonneg).1

#print axioms spectralAbs_mul_self
#print axioms spectralAbs_eq_sqrt
#print axioms matrixTraceNorm_eq_eigen_sum
#print axioms matrixTraceNorm_nonneg
end ComplexEstimation