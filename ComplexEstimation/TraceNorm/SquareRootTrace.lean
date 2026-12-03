import ComplexEstimation.TraceNorm.SpectralTrace
import Mathlib.Analysis.Matrix.Order

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

def sqrtSandwich (ρ A : Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.sqrt ρ * A * CFC.sqrt ρ

theorem sqrtSandwich_hermitian {ρ A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (sqrtSandwich ρ A).IsHermitian := by
  have hR := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian
  simpa only [sqrtSandwich, hR.eq] using
    Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt ρ) hA

theorem sqrtSandwich_psd {ρ A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (sqrtSandwich ρ A).PosSemidef := by
  have hR := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian
  simpa only [sqrtSandwich, hR.eq] using hA.conjTranspose_mul_mul_same (CFC.sqrt ρ)

theorem trace_sqrtSandwich {ρ A : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    realTrace (sqrtSandwich ρ A) = realTrace (ρ * A) := by
  unfold realTrace sqrtSandwich
  rw [Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]

theorem realTrace_product_nonneg {ρ A : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hA : A.PosSemidef) :
    0 ≤ realTrace (ρ * A) := by
  rw [← trace_sqrtSandwich hρ]
  exact (RCLike.nonneg_iff.mp (sqrtSandwich_psd hA).trace_nonneg).1

theorem realTrace_product_mono {ρ A B : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hBA : (B - A).PosSemidef) :
    realTrace (ρ * A) ≤ realTrace (ρ * B) := by
  have h := realTrace_product_nonneg hρ hBA
  simpa only [Matrix.mul_sub, realTrace, Matrix.trace_sub, Complex.sub_re,
    sub_nonneg] using h

/-- Appendix E lower bound: rho may be singular, and no support inverse is used. -/
theorem weighted_completion_lower_bound {ρ K T : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hK : K.IsHermitian)
    (hm : (T - K).PosSemidef) (hp : (T + K).PosSemidef) :
    hermitianTraceNorm (sqrtSandwich_hermitian (ρ := ρ) hK) ≤ realTrace (ρ * T) := by
  have hminus : (sqrtSandwich ρ T - sqrtSandwich ρ K).PosSemidef := by
    simpa only [sqrtSandwich, Matrix.mul_sub, Matrix.sub_mul] using
      (sqrtSandwich_psd (ρ := ρ) hm)
  have hplus : (sqrtSandwich ρ T + sqrtSandwich ρ K).PosSemidef := by
    simpa only [sqrtSandwich, Matrix.mul_add, Matrix.add_mul] using
      (sqrtSandwich_psd (ρ := ρ) hp)
  exact (hermitianTraceNorm_le_trace (sqrtSandwich_hermitian hK) hminus hplus).trans_eq
    (trace_sqrtSandwich hρ)

#print axioms sqrtSandwich_hermitian
#print axioms sqrtSandwich_psd
#print axioms trace_sqrtSandwich
#print axioms realTrace_product_nonneg
#print axioms realTrace_product_mono
#print axioms weighted_completion_lower_bound
end ComplexEstimation