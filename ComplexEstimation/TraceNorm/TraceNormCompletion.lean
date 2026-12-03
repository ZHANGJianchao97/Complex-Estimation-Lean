import ComplexEstimation.TraceNorm.TraceNormVariational
import ComplexEstimation.TraceNorm.TraceNormContinuity

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix Filter Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem weighted_traceNorm_lower_bound {ρ K T : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hK : K.IsHermitian)
    (hm : (T - K).PosSemidef) (hp : (T + K).PosSemidef) :
    matrixTraceNorm (sqrtSandwich ρ K) ≤ realTrace (ρ * T) := by
  rw [matrixTraceNorm_eq_eigen_sum (sqrtSandwich_hermitian hK)]
  exact weighted_completion_lower_bound hρ hK hm hp

theorem fullrank_traceNorm_infimum {ρ K : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hK : K.IsHermitian) :
    sInf (completionValues ρ K) = matrixTraceNorm (sqrtSandwich ρ K) := by
  rw [matrixTraceNorm_eq_eigen_sum (sqrtSandwich_hermitian hK)]
  exact fullrank_completion_infimum hρ hK

theorem regularized_traceNorm_tendsto {ρ K : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    Tendsto (fun ε : ℝ =>
      matrixTraceNorm (sqrtSandwich (ρ + ε • (1 : Matrix n n ℂ)) K))
      (𝓝[>] 0) (𝓝 (matrixTraceNorm (sqrtSandwich ρ K))) := by
  have hc : Continuous (fun ε : ℝ => ρ + ε • (1 : Matrix n n ℂ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have he : Tendsto (fun ε : ℝ => ρ + ε • (1 : Matrix n n ℂ))
      (𝓝[>] 0) (𝓝 ρ) := by
    simpa only [zero_smul, add_zero] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ ρ + ε • (1 : Matrix n n ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hρ.add ((Matrix.PosSemidef.one : (1 : Matrix n n ℂ).PosSemidef).smul
      (le_of_lt hε))).nonneg
  have hroot := matrix_sqrt_tendsto he hp hρ.nonneg
  have hsand : Tendsto (fun ε : ℝ => sqrtSandwich (ρ + ε • (1 : Matrix n n ℂ)) K)
      (𝓝[>] 0) (𝓝 (sqrtSandwich ρ K)) :=
    (hroot.mul tendsto_const_nhds).mul hroot
  exact matrixTraceNorm_tendsto hsand

theorem completionValues_nonempty {ρ K : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hK : K.IsHermitian) :
    (completionValues ρ K).Nonempty := by
  obtain ⟨T, hT, hm, hp, _⟩ := regularized_completion_upper_bound hρ hK 1 zero_lt_one
  exact ⟨realTrace (ρ * T), T, hT.isHermitian, hm, hp, rfl⟩

theorem completionValues_bddBelow {ρ K : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hK : K.IsHermitian) :
    BddBelow (completionValues ρ K) := by
  refine ⟨matrixTraceNorm (sqrtSandwich ρ K), ?_⟩
  rintro x ⟨T, _, hm, hp, rfl⟩
  exact weighted_traceNorm_lower_bound hρ hK hm hp

/-- Appendix E's full infimum identity, including rank-deficient and zero rho.
It asserts an infimum, not the existence of an optimal completion. -/
theorem traceNorm_completion_infimum {ρ K : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hK : K.IsHermitian) :
    sInf (completionValues ρ K) = matrixTraceNorm (sqrtSandwich ρ K) := by
  have hnonempty := completionValues_nonempty hρ hK
  have hbdd := completionValues_bddBelow hρ hK
  have hlower : matrixTraceNorm (sqrtSandwich ρ K) ≤ sInf (completionValues ρ K) := by
    apply le_csInf hnonempty
    rintro x ⟨T, _, hm, hp, rfl⟩
    exact weighted_traceNorm_lower_bound hρ hK hm hp
  have hu : ∀ᶠ ε : ℝ in 𝓝[>] 0, sInf (completionValues ρ K) ≤
      matrixTraceNorm (sqrtSandwich (ρ + ε • (1 : Matrix n n ℂ)) K) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨T, hT, hm, hp, hc⟩ := regularized_completion_upper_bound hρ hK ε hε
    have hmem : realTrace (ρ * T) ∈ completionValues ρ K :=
      ⟨T, hT.isHermitian, hm, hp, rfl⟩
    apply (csInf_le hbdd hmem).trans
    simpa only [matrixTraceNorm_eq_eigen_sum (sqrtSandwich_hermitian hK)] using hc
  exact le_antisymm (ge_of_tendsto (regularized_traceNorm_tendsto hρ) hu) hlower

#print axioms weighted_traceNorm_lower_bound
#print axioms fullrank_traceNorm_infimum
#print axioms regularized_traceNorm_tendsto
#print axioms completionValues_nonempty
#print axioms completionValues_bddBelow
#print axioms traceNorm_completion_infimum
end ComplexEstimation