import ComplexEstimation.TraceNorm.SquareRootTrace

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

def completionValues (ρ K : Matrix n n ℂ) : Set ℝ :=
  {x | ∃ T : Matrix n n ℂ, T.IsHermitian ∧ (T - K).PosSemidef ∧
    (T + K).PosSemidef ∧ x = realTrace (ρ * T)}

/-- Full-rank Appendix E: an explicit feasible minimizer, not merely an infimum. -/
theorem fullrank_completion_minimum {ρ K : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hK : K.IsHermitian) :
    ∃ T : Matrix n n ℂ, T.PosSemidef ∧ (T - K).PosSemidef ∧
      (T + K).PosSemidef ∧
      realTrace (ρ * T) = hermitianTraceNorm (sqrtSandwich_hermitian (ρ := ρ) hK) ∧
      ∀ Z : Matrix n n ℂ, (Z - K).PosSemidef → (Z + K).PosSemidef →
        realTrace (ρ * T) ≤ realTrace (ρ * Z) := by
  let R := CFC.sqrt ρ
  have hR : R.PosDef := hρ.posDef_sqrt
  have hi : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R
    ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)
  have hr : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R
    ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)
  have hRi : (R⁻¹).IsHermitian := hR.inv.isHermitian
  have back (Z : Matrix n n ℂ) : R⁻¹ * (R * Z * R) * R⁻¹ = Z := by
    simp only [Matrix.mul_assoc, hr, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hi, Matrix.one_mul]
  have forward (Z : Matrix n n ℂ) : R * (R⁻¹ * Z * R⁻¹) * R = Z := by
    simp only [Matrix.mul_assoc, hi, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hr, Matrix.one_mul]
  let hA := sqrtSandwich_hermitian (ρ := ρ) hK
  let T := R⁻¹ * spectralAbs hA * R⁻¹
  have hT : T.PosSemidef := by
    simpa only [hRi.eq] using (spectralAbs_psd hA).conjTranspose_mul_mul_same R⁻¹
  have hm : (T - K).PosSemidef := by
    have h := (spectralAbs_sub_psd hA).conjTranspose_mul_mul_same R⁻¹
    change ((R⁻¹)ᴴ * (spectralAbs hA - (R * K * R)) * R⁻¹).PosSemidef at h
    simpa only [hRi.eq, Matrix.mul_sub, Matrix.sub_mul, back] using h
  have hp : (T + K).PosSemidef := by
    have h := (spectralAbs_add_psd hA).conjTranspose_mul_mul_same R⁻¹
    change ((R⁻¹)ᴴ * (spectralAbs hA + (R * K * R)) * R⁻¹).PosSemidef at h
    simpa only [hRi.eq, Matrix.mul_add, Matrix.add_mul, back] using h
  have hc : realTrace (ρ * T) = hermitianTraceNorm hA := by
    calc
      realTrace (ρ * T) = realTrace (sqrtSandwich ρ T) :=
        (trace_sqrtSandwich hρ.posSemidef).symm
      _ = realTrace (spectralAbs hA) := by
        congr 1
        exact forward _
      _ = hermitianTraceNorm hA := spectralAbs_trace hA
  refine ⟨T, hT, hm, hp, hc, ?_⟩
  intro Z hminus hplus
  rw [hc]
  exact weighted_completion_lower_bound hρ.posSemidef hK hminus hplus

theorem fullrank_completion_isLeast {ρ K : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hK : K.IsHermitian) :
    IsLeast (completionValues ρ K)
      (hermitianTraceNorm (sqrtSandwich_hermitian (ρ := ρ) hK)) := by
  obtain ⟨T, hT, hm, hp, hc, hmin⟩ := fullrank_completion_minimum hρ hK
  refine ⟨⟨T, hT.isHermitian, hm, hp, hc.symm⟩, ?_⟩
  rintro x ⟨Z, _, hminus, hplus, rfl⟩
  exact weighted_completion_lower_bound hρ.posSemidef hK hminus hplus

theorem fullrank_completion_infimum {ρ K : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hK : K.IsHermitian) :
    sInf (completionValues ρ K) =
      hermitianTraceNorm (sqrtSandwich_hermitian (ρ := ρ) hK) :=
  (fullrank_completion_isLeast hρ hK).csInf_eq

/-- A full-space regularized feasible family, valid even when rho is singular.
This theorem does not assert convergence or attainment for singular rho. -/
theorem regularized_completion_upper_bound {ρ K : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hK : K.IsHermitian) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Matrix n n ℂ, T.PosSemidef ∧ (T - K).PosSemidef ∧
      (T + K).PosSemidef ∧
      realTrace (ρ * T) ≤ hermitianTraceNorm
        (sqrtSandwich_hermitian (ρ := ρ + ε • (1 : Matrix n n ℂ)) hK) := by
  have he : (ε • (1 : Matrix n n ℂ)).PosDef :=
    (Matrix.PosDef.one : (1 : Matrix n n ℂ).PosDef).smul hε
  have hρε : (ρ + ε • (1 : Matrix n n ℂ)).PosDef := Matrix.PosDef.posSemidef_add hρ he
  obtain ⟨T, hT, hm, hp, hc, _⟩ := fullrank_completion_minimum hρε hK
  refine ⟨T, hT, hm, hp, ?_⟩
  rw [← hc]
  have hn := realTrace_product_nonneg he.posSemidef hT
  simpa only [Matrix.add_mul, realTrace, Matrix.trace_add, Complex.add_re,
    le_add_iff_nonneg_right] using hn

#print axioms fullrank_completion_minimum
#print axioms fullrank_completion_isLeast
#print axioms fullrank_completion_infimum
#print axioms regularized_completion_upper_bound
end ComplexEstimation