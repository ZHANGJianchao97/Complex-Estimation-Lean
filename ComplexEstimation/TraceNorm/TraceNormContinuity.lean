import ComplexEstimation.TraceNorm.TraceNormBridge
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix Filter Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Bundle the existing L2 operator-norm matrix instances; this adds no assumptions. -/
local instance matrixCStarAlgebra : CStarAlgebra (Matrix n n ℂ) where

/-- Positive square roots are continuous along any convergent eventually PSD family.
The proof uses a bounded quasispectrum neighborhood, including at singular matrices. -/
theorem matrix_sqrt_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → Matrix n n ℂ} {A : Matrix n n ℂ}
    (hf : Tendsto f l (𝓝 A)) (hp : ∀ᶠ x in l, 0 ≤ f x) (hA : 0 ≤ A) :
    Tendsto (fun x => CFC.sqrt (f x)) l (𝓝 (CFC.sqrt A)) := by
  let M : ℝ≥0 := ‖A‖₊ + 1
  have hb : ∀ᶠ x in l, ‖f x‖₊ < M :=
    hf.nnnorm.eventually (gt_mem_nhds (lt_add_one ‖A‖₊))
  have hspec : ∀ᶠ x in l, quasispectrum ℝ≥0 (f x) ⊆ Set.Icc 0 M := by
    filter_upwards [hp, hb] with x hx hbound
    intro t ht
    exact ⟨zero_le t,
      (NonUnitalIsometricContinuousFunctionalCalculus.quasispectrum_le (f x) ht hx).trans
        hbound.le⟩
  have hspecA : quasispectrum ℝ≥0 A ⊆ Set.Icc 0 M := by
    intro t ht
    exact ⟨zero_le t,
      (NonUnitalIsometricContinuousFunctionalCalculus.quasispectrum_le A ht hA).trans
        (le_add_of_nonneg_right (by norm_num))⟩
  simpa only [CFC.sqrt] using
    hf.cfcₙ_nnreal isCompact_Icc NNReal.sqrt hspec hp hspecA hA

theorem continuous_realTrace : Continuous (realTrace : Matrix n n ℂ → ℝ) := by
  unfold realTrace Matrix.trace
  exact Complex.continuous_re.comp (continuous_finset_sum _ (fun i _ =>
    (continuous_apply i).comp (continuous_apply i)))

theorem matrixTraceNorm_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → Matrix n n ℂ} {A : Matrix n n ℂ} (hf : Tendsto f l (𝓝 A)) :
    Tendsto (fun x => matrixTraceNorm (f x)) l (𝓝 (matrixTraceNorm A)) := by
  have hg : Tendsto (fun x => (f x)ᴴ * f x) l (𝓝 (Aᴴ * A)) :=
    hf.star.mul hf
  have hs := matrix_sqrt_tendsto hg
    (Filter.Eventually.of_forall (fun x => (Matrix.posSemidef_conjTranspose_mul_self (f x)).nonneg))
    (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  exact continuous_realTrace.continuousAt.tendsto.comp hs

#print axioms matrix_sqrt_tendsto
#print axioms continuous_realTrace
#print axioms matrixTraceNorm_tendsto
end ComplexEstimation