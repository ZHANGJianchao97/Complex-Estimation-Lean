import ComplexEstimation.Cones.ExactConeFormulations

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

def pptFixedValues (ρ C : Matrix n n ℂ) : Set ℝ :=
  {v | ∃ B : Matrix n n ℂ, IsPPT (moment C B) ∧ v = realTrace (ρ * B)}

theorem completion_value_to_ppt_value {ρ X₁ X₂ : Matrix n n ℂ}
    (h₁ : X₁.IsHermitian) (h₂ : X₂.IsHermitian) {v : ℝ}
    (hv : v ∈ completionValues ρ (commutatorTerm X₁ X₂)) :
    realTrace (ρ * secondMoment X₁ X₂) + v ∈
      pptFixedValues ρ (complexEstimator X₁ X₂) := by
  obtain ⟨T, _, hm, hp, hc⟩ := hv
  refine ⟨secondMoment X₁ X₂ + T, ?_, ?_⟩
  · apply (estimatorPPT_completion_iff h₁ h₂ _).mpr
    simpa only [add_sub_cancel_left] using And.intro hm hp
  · rw [hc]
    simp [realTrace, Matrix.mul_add]

theorem ppt_fixed_value_lower_bound {ρ X₁ X₂ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (h₁ : X₁.IsHermitian) (h₂ : X₂.IsHermitian)
    {v : ℝ} (hv : v ∈ pptFixedValues ρ (complexEstimator X₁ X₂)) :
    realTrace (ρ * secondMoment X₁ X₂) +
      matrixTraceNorm (sqrtSandwich ρ (commutatorTerm X₁ X₂)) ≤ v := by
  obtain ⟨B, hPB, rfl⟩ := hv
  have hfeas := (estimatorPPT_completion_iff h₁ h₂ B).mp hPB
  have hlo := weighted_traceNorm_lower_bound hρ (commutatorTerm_hermitian h₁ h₂)
    hfeas.1 hfeas.2
  simp only [realTrace, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hlo ⊢
  linarith

/-- The actual fixed-estimator PPT elimination yielding the Nagaoka objective.
No minimum is asserted when rho is singular; no outer estimator minimization
or general-weight whitening is hidden in the statement. -/
theorem ppt_fixed_estimator_infimum {ρ X₁ X₂ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (h₁ : X₁.IsHermitian) (h₂ : X₂.IsHermitian) :
    sInf (pptFixedValues ρ (complexEstimator X₁ X₂)) =
      realTrace (ρ * secondMoment X₁ X₂) +
        matrixTraceNorm (sqrtSandwich ρ (commutatorTerm X₁ X₂)) := by
  have hK := commutatorTerm_hermitian h₁ h₂
  have hcn := completionValues_nonempty hρ hK
  have hpn : (pptFixedValues ρ (complexEstimator X₁ X₂)).Nonempty := by
    obtain ⟨v, hv⟩ := hcn
    exact ⟨_, completion_value_to_ppt_value h₁ h₂ hv⟩
  have hpb : BddBelow (pptFixedValues ρ (complexEstimator X₁ X₂)) :=
    ⟨_, fun _ hv => ppt_fixed_value_lower_bound hρ h₁ h₂ hv⟩
  have hlower : realTrace (ρ * secondMoment X₁ X₂) +
      matrixTraceNorm (sqrtSandwich ρ (commutatorTerm X₁ X₂)) ≤
        sInf (pptFixedValues ρ (complexEstimator X₁ X₂)) :=
    le_csInf hpn (fun _ hv => ppt_fixed_value_lower_bound hρ h₁ h₂ hv)
  have hu : sInf (pptFixedValues ρ (complexEstimator X₁ X₂)) -
      realTrace (ρ * secondMoment X₁ X₂) ≤ sInf (completionValues ρ (commutatorTerm X₁ X₂)) := by
    apply le_csInf hcn
    intro v hv
    have hle := csInf_le hpb (completion_value_to_ppt_value h₁ h₂ hv)
    linarith
  rw [traceNorm_completion_infimum hρ hK] at hu
  apply le_antisymm
  · linarith
  · exact hlower

#print axioms completion_value_to_ppt_value
#print axioms ppt_fixed_value_lower_bound
#print axioms ppt_fixed_estimator_infimum
end ComplexEstimation