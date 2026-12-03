import ComplexEstimation.Weighted.WeightedWhitening
import Mathlib.Algebra.QuadraticDiscriminant

open Matrix ComplexEstimation CEWeighted
open scoped Matrix ComplexOrder MatrixOrder

#check CEWeighted.weight_factorization
#print axioms CEWeighted.weight_factorization
#check CEWeighted.sqrt_det_gram
#print axioms CEWeighted.sqrt_det_gram
#check CEWeighted.mix_mul
#print axioms CEWeighted.mix_mul
#check CEWeighted.mix_one
#print axioms CEWeighted.mix_one
#check CEWeighted.mix_hermitian
#print axioms CEWeighted.mix_hermitian
#check CEWeighted.mix_commute
#print axioms CEWeighted.mix_commute
#check CEWeighted.commutant_iff
#print axioms CEWeighted.commutant_iff
#check CEWeighted.risk_gram
#print axioms CEWeighted.risk_gram
#check CEWeighted.squares_gram
#print axioms CEWeighted.squares_gram
#check CEWeighted.commutator_det
#print axioms CEWeighted.commutator_det
#check CEWeighted.affine_forward
#print axioms CEWeighted.affine_forward
#check CEWeighted.affine_iff
#print axioms CEWeighted.affine_iff
#check CEWeighted.matrixTraceNorm_real_smul
#print axioms CEWeighted.matrixTraceNorm_real_smul
#check CEWeighted.objective_gram
#print axioms CEWeighted.objective_gram
#check CEWeighted.moment_mix
#print axioms CEWeighted.moment_mix
#check CEWeighted.moment_hermitian
#print axioms CEWeighted.moment_hermitian
#check CEWeighted.encode_decode
#print axioms CEWeighted.encode_decode
#check CEWeighted.encode_first
#print axioms CEWeighted.encode_first
#check CEWeighted.risk_encode
#print axioms CEWeighted.risk_encode
#check CEWeighted.finite_values_gram
#print axioms CEWeighted.finite_values_gram
#check CEWeighted.nagaoka_values_gram
#print axioms CEWeighted.nagaoka_values_gram
#check CEWeighted.finite_common_block_exactness
#print axioms CEWeighted.finite_common_block_exactness
#check CEWeighted.trace_affine_iff
#print axioms CEWeighted.trace_affine_iff
#check CEWeighted.estimatorEquiv
#print axioms CEWeighted.estimatorEquiv
#check CEPPT.finite_common_block_exactness
#print axioms CEPPT.finite_common_block_exactness

/-- A reflection has negative determinant, exercising the absolute value. -/
example : Real.sqrt (((!![(1 : ℝ), 0; 0, -1] : Weight)ᵀ * !![1, 0; 0, -1]).det) = 1 := by
  rw [sqrt_det_gram]
  norm_num [Matrix.det_fin_two]

/-- A non-diagonal weight retains the cross term. -/
example (x y : ℝ) : quadratic (!![2, 1; 1, 3] : Weight) ![x, y] =
    2*x^2 + 2*x*y + 3*y^2 := by
  simp [quadratic, Fin.sum_univ_two]
  ring

#check CEPPT.ppt_iff_sep_two_by_three
#print axioms CEPPT.ppt_iff_sep_two_by_three
#check CEPPT.ppt_iff_sep_two_by_two
#print axioms CEPPT.ppt_iff_sep_two_by_two
#check CEPPT.low_dim_ppt_to_sep
#print axioms CEPPT.low_dim_ppt_to_sep
#check CEPPT.blockwise_sep_reassembly
#print axioms CEPPT.blockwise_sep_reassembly
#check CEPPT.common_block_cone_value_sets
#print axioms CEPPT.common_block_cone_value_sets

/-- Arithmetic test for the scalar Appendix B route. The matrix/measure
construction supplying the cellwise quadratic positivity is still required. -/
theorem Checkpoint.scalar_partition_bound {r : ℕ} (p q v f : Fin r → ℝ)
    (h : ∀ i, ∀ t : ℝ, 0 ≤ p i * (t*t) + (-2*q i)*t + v i) :
    (∑ i, f i * q i)^2 ≤ (∑ i, f i^2 * p i) * ∑ i, v i := by
  have hh (t : ℝ) :
      0 ≤ (∑ i, f i^2 * p i) * (t*t) + (-2 * ∑ i, f i*q i)*t + ∑ i, v i := by
    calc
      0 ≤ ∑ i, (p i * ((t*f i)*(t*f i)) + (-2*q i)*(t*f i) + v i) :=
        Finset.sum_nonneg (fun i _ => h i (t*f i))
      _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hd := discrim_le_zero hh
  unfold discrim at hd
  nlinarith

#check Checkpoint.scalar_partition_bound
#print axioms Checkpoint.scalar_partition_bound


/-- A positive outcome effect gives the scalar quadratic polynomial used in
the finite-partition estimate, also for a singular reference state. -/
theorem Checkpoint.sld_cell_quadratic {n : Type*} [Fintype n] [DecidableEq n]
    {ρ D L M : CEWeighted.Op n} (hρ : ρ.PosSemidef) (hL : L.IsHermitian)
    (hM : M.PosSemidef) (hSLD : (2 : ℝ) • D = L * ρ + ρ * L) (t : ℝ) :
    0 ≤ realTrace (ρ * M) * (t*t) + (-2 * realTrace (D * M))*t +
      realTrace (L * ρ * L * M) := by
  let A := L - t • (1 : CEWeighted.Op n)
  have hA : A.IsHermitian := by
    change Aᴴ = A
    simp [A, hL.eq]
  have hpos : (A * ρ * A).PosSemidef := by
    simpa only [hA.eq] using hρ.conjTranspose_mul_mul_same A
  have hcross := congrArg (fun P : CEWeighted.Op n => realTrace (P * M)) hSLD
  simp [realTrace, Matrix.add_mul, Matrix.trace_smul, Complex.real_smul] at hcross
  have h := realTrace_product_nonneg hpos hM
  simp only [A, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, realTrace, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, Complex.smul_re, smul_eq_mul] at h
  unfold realTrace
  nlinarith only [h, congrArg (fun z : ℝ => t*z) hcross]

#check Checkpoint.sld_cell_quadratic
#print axioms Checkpoint.sld_cell_quadratic

#check CEWeighted.weighted_quadratic_trace_real
#print axioms CEWeighted.weighted_quadratic_trace_real
