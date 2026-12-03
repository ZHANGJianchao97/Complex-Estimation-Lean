import Mathlib.LinearAlgebra.Matrix.PosDef

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

def realTrace (A : Matrix n n ℂ) : ℝ := A.trace.re

/-- Sum of absolute Hermitian eigenvalues; the finite-dimensional Hermitian trace norm. -/
def hermitianTraceNorm {A : Matrix n n ℂ} (hA : A.IsHermitian) : ℝ :=
  ∑ i, |hA.eigenvalues i|

/-- Spectral absolute value, with no invertibility or full-rank assumption. -/
def spectralAbs {A : Matrix n n ℂ} (hA : A.IsHermitian) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
      (star (hA.eigenvectorUnitary : Matrix n n ℂ))

theorem real_diag_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef) (i : n) :
    0 ≤ (A i i).re := by
  simpa only [Matrix.mulVec_single_one, ← Pi.single_star, star_one,
    single_dotProduct, one_mul, Matrix.col_apply] using
      hA.re_dotProduct_nonneg (Pi.single i 1)

theorem spectralAbs_psd {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (spectralAbs hA).PosSemidef := by
  have hd : (Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun i => by exact_mod_cast abs_nonneg (hA.eigenvalues i))
  exact hd.mul_mul_conjTranspose_same _

theorem spectralAbs_sub_psd {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (spectralAbs hA - A).PosSemidef := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let E : Matrix n n ℂ := Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ))
  have hd : (E - D).PosSemidef := by
    rw [show E - D = Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ) -
      (hA.eigenvalues i : ℂ)) by simp [E, D, Matrix.diagonal_sub]]
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    exact_mod_cast sub_nonneg.mpr (le_abs_self (hA.eigenvalues i))
  have hu : U * D * Uᴴ = A := hA.spectral_theorem.symm
  simpa only [Matrix.mul_sub, Matrix.sub_mul, hu] using hd.mul_mul_conjTranspose_same U

theorem spectralAbs_add_psd {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (spectralAbs hA + A).PosSemidef := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let E : Matrix n n ℂ := Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ))
  have hd : (E + D).PosSemidef := by
    rw [show E + D = Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ) +
      (hA.eigenvalues i : ℂ)) by simp [E, D, Matrix.diagonal_add]]
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    exact_mod_cast (show 0 ≤ |hA.eigenvalues i| + hA.eigenvalues i by
      have := neg_le_abs (hA.eigenvalues i)
      linarith)
  have hu : U * D * Uᴴ = A := hA.spectral_theorem.symm
  simpa only [Matrix.mul_add, Matrix.add_mul, hu] using hd.mul_mul_conjTranspose_same U

theorem spectralAbs_trace {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    realTrace (spectralAbs hA) = hermitianTraceNorm hA := by
  unfold realTrace spectralAbs hermitianTraceNorm
  rw [Matrix.trace_mul_cycle, unitary.star_mul_self_of_mem hA.eigenvectorUnitary.prop, Matrix.one_mul]
  simp [Matrix.trace]

theorem hermitianTraceNorm_le_trace {A T : Matrix n n ℂ}
    (hA : A.IsHermitian) (hm : (T - A).PosSemidef) (hp : (T + A).PosSemidef) :
    hermitianTraceNorm hA ≤ realTrace T := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hd : Uᴴ * A * U = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) :=
    hA.star_mul_self_mul_eq_diagonal
  have hm' := hm.conjTranspose_mul_mul_same U
  have hp' := hp.conjTranspose_mul_mul_same U
  simp only [Matrix.mul_sub, Matrix.sub_mul, hd] at hm'
  simp only [Matrix.mul_add, Matrix.add_mul, hd] at hp'
  have hb (i : n) : |hA.eigenvalues i| ≤ ((Uᴴ * T * U) i i).re := by
    have lo := real_diag_nonneg hm' i
    have hi := real_diag_nonneg hp' i
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
      Complex.sub_re, Complex.add_re, Complex.ofReal_re] at lo hi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htr : (Uᴴ * T * U).trace = T.trace := by
    rw [Matrix.trace_mul_cycle]
    change (((hA.eigenvectorUnitary : Matrix n n ℂ) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ)) * T).trace = T.trace
    rw [unitary.mul_star_self_of_mem hA.eigenvectorUnitary.prop, Matrix.one_mul]
  calc
    hermitianTraceNorm hA ≤ ∑ i, ((Uᴴ * T * U) i i).re :=
      Finset.sum_le_sum (fun i _ => hb i)
    _ = (Uᴴ * T * U).trace.re := by simp [Matrix.trace]
    _ = realTrace T := by rw [htr]; rfl

/-- Exact unweighted completion minimum, proved by spectral construction. -/
theorem unweighted_completion_minimum {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ T : Matrix n n ℂ, (T - A).PosSemidef ∧ (T + A).PosSemidef ∧
      realTrace T = hermitianTraceNorm hA ∧
      ∀ Z : Matrix n n ℂ, (Z - A).PosSemidef → (Z + A).PosSemidef →
        realTrace T ≤ realTrace Z := by
  refine ⟨spectralAbs hA, spectralAbs_sub_psd hA, spectralAbs_add_psd hA,
    spectralAbs_trace hA, ?_⟩
  intro Z hm hp
  rw [spectralAbs_trace]
  exact hermitianTraceNorm_le_trace hA hm hp

#print axioms real_diag_nonneg
#print axioms spectralAbs_psd
#print axioms spectralAbs_sub_psd
#print axioms spectralAbs_add_psd
#print axioms spectralAbs_trace
#print axioms hermitianTraceNorm_le_trace
#print axioms unweighted_completion_minimum
end ComplexEstimation