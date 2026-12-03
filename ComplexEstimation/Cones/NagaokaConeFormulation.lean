import ComplexEstimation.Cones.RealComplexAffine
import ComplexEstimation.Cones.PPTObjective

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

def nagaokaObjective (ρ X₁ X₂ : Matrix n n ℂ) : ℝ :=
  realTrace (ρ * secondMoment X₁ X₂) +
    matrixTraceNorm (sqrtSandwich ρ (commutatorTerm X₁ X₂))

def nagaokaProgramValues (ρ E₁ E₂ : Matrix n n ℂ) : Set ℝ :=
  {v | ∃ X₁ X₂ : Matrix n n ℂ, X₁.IsHermitian ∧ X₂.IsHermitian ∧
    RealAffine ρ E₁ E₂ X₁ X₂ ∧ v = nagaokaObjective ρ X₁ X₂}

def pptProgramValues (ρ E Ebar : Matrix n n ℂ) : Set ℝ :=
  {v | ∃ C B : Matrix n n ℂ, IsPPT (moment C B) ∧
    ComplexAffine ρ E Ebar C ∧ v = realTrace (ρ * B)}

theorem fixed_ppt_values_subset_program {ρ E Ebar C : Matrix n n ℂ}
    (ha : ComplexAffine ρ E Ebar C) :
    pptFixedValues ρ C ⊆ pptProgramValues ρ E Ebar := by
  rintro v ⟨B, hp, hc⟩
  exact ⟨C, B, hp, ha, hc⟩

theorem pptProgramValues_bddBelow {ρ E Ebar : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    BddBelow (pptProgramValues ρ E Ebar) := by
  refine ⟨0, ?_⟩
  rintro v ⟨C, B, hP, _, rfl⟩
  exact realTrace_product_nonneg hρ (hP.1.submatrix (Sum.inr : n → n ⊕ n))

theorem nagaokaProgramValues_bddBelow {ρ E₁ E₂ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    BddBelow (nagaokaProgramValues ρ E₁ E₂) := by
  refine ⟨0, ?_⟩
  rintro v ⟨X₁, X₂, h₁, h₂, _, rfl⟩
  exact add_nonneg (realTrace_product_nonneg hρ (secondMoment_psd h₁ h₂))
    (matrixTraceNorm_nonneg _)

theorem ppt_value_has_nagaoka_lower {ρ E₁ E₂ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hE₁ : E₁.IsHermitian) (hE₂ : E₂.IsHermitian)
    {v : ℝ} (hv : v ∈ pptProgramValues ρ (wirtingerMinus E₁ E₂) (wirtingerPlus E₁ E₂)) :
    ∃ u ∈ nagaokaProgramValues ρ E₁ E₂, u ≤ v := by
  obtain ⟨C, B, hp, ha, hc⟩ := hv
  let X₁ := realEstimatorPart C
  let X₂ := imagEstimatorPart C
  have h₁ : X₁.IsHermitian := realEstimatorPart_hermitian C
  have h₂ : X₂.IsHermitian := imagEstimatorPart_hermitian C
  have hC : complexEstimator X₁ X₂ = C := estimator_parts_reconstruct C
  have hra : RealAffine ρ E₁ E₂ X₁ X₂ :=
    (real_complex_affine_iff hρ.isHermitian hE₁ hE₂ h₁ h₂).mp (by simpa only [hC] using ha)
  have hfixed : v ∈ pptFixedValues ρ (complexEstimator X₁ X₂) :=
    ⟨B, by simpa only [hC] using hp, hc⟩
  exact ⟨nagaokaObjective ρ X₁ X₂, ⟨X₁, X₂, h₁, h₂, hra, rfl⟩,
    ppt_fixed_value_lower_bound hρ h₁ h₂ hfixed⟩

theorem nagaoka_value_bounds_ppt_infimum {ρ E₁ E₂ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hE₁ : E₁.IsHermitian) (hE₂ : E₂.IsHermitian)
    {v : ℝ} (hv : v ∈ nagaokaProgramValues ρ E₁ E₂) :
    sInf (pptProgramValues ρ (wirtingerMinus E₁ E₂) (wirtingerPlus E₁ E₂)) ≤ v := by
  obtain ⟨X₁, X₂, h₁, h₂, hra, rfl⟩ := hv
  have ha := (real_complex_affine_iff hρ.isHermitian hE₁ hE₂ h₁ h₂).mpr hra
  have hfixed : (pptFixedValues ρ (complexEstimator X₁ X₂)).Nonempty := by
    obtain ⟨u, hu⟩ := completionValues_nonempty hρ (commutatorTerm_hermitian h₁ h₂)
    exact ⟨_, completion_value_to_ppt_value h₁ h₂ hu⟩
  have hle : sInf (pptProgramValues ρ (wirtingerMinus E₁ E₂) (wirtingerPlus E₁ E₂)) ≤
      sInf (pptFixedValues ρ (complexEstimator X₁ X₂)) :=
    le_csInf hfixed (fun _ hu =>
      csInf_le (pptProgramValues_bddBelow hρ) (fixed_ppt_values_subset_program ha hu))
  simpa only [ppt_fixed_estimator_infimum hρ h₁ h₂, nagaokaObjective] using hle

/-- Actual Nagaoka/PPT program equality at identity weight (or after whitening).
Both the real affine constraints and the rank-deficient inner infimum are proved,
not asserted as optimization hypotheses. General-weight whitening is separate. -/
theorem identity_weight_nagaoka_ppt_infimum {ρ E₁ E₂ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hE₁ : E₁.IsHermitian) (hE₂ : E₂.IsHermitian)
    (hfeas : (nagaokaProgramValues ρ E₁ E₂).Nonempty) :
    sInf (nagaokaProgramValues ρ E₁ E₂) =
      sInf (pptProgramValues ρ (wirtingerMinus E₁ E₂) (wirtingerPlus E₁ E₂)) := by
  have hpn : (pptProgramValues ρ (wirtingerMinus E₁ E₂) (wirtingerPlus E₁ E₂)).Nonempty := by
    obtain ⟨v, X₁, X₂, h₁, h₂, hra, _⟩ := hfeas
    have ha := (real_complex_affine_iff hρ.isHermitian hE₁ hE₂ h₁ h₂).mpr hra
    obtain ⟨u, hu⟩ := completionValues_nonempty hρ (commutatorTerm_hermitian h₁ h₂)
    exact ⟨_, fixed_ppt_values_subset_program ha (completion_value_to_ppt_value h₁ h₂ hu)⟩
  apply le_antisymm
  · apply le_csInf hpn
    intro v hv
    obtain ⟨u, hu, huv⟩ := ppt_value_has_nagaoka_lower hρ hE₁ hE₂ hv
    exact (csInf_le (nagaokaProgramValues_bddBelow hρ) hu).trans huv
  · exact le_csInf hfeas (fun _ hv => nagaoka_value_bounds_ppt_infimum hρ hE₁ hE₂ hv)

#print axioms fixed_ppt_values_subset_program
#print axioms pptProgramValues_bddBelow
#print axioms nagaokaProgramValues_bddBelow
#print axioms ppt_value_has_nagaoka_lower
#print axioms nagaoka_value_bounds_ppt_infimum
#print axioms identity_weight_nagaoka_ppt_infimum
end ComplexEstimation