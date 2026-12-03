import ComplexEstimation.Cones.SEPReconstruction
import ComplexEstimation.TraceNorm.TraceNormCompletion

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The manuscript's whitened complex local-unbiasedness equations. -/
def ComplexAffine (ρ E Ebar C : Matrix n n ℂ) : Prop :=
  (ρ * C).trace = 0 ∧ (E * C).trace = 1 ∧ (Ebar * C).trace = 0

def finitePhysicalValues (ρ E Ebar : Matrix n n ℂ) : Set ℝ :=
  {v | ∃ r : ℕ, ∃ η : Fin r → ℂ, ∃ M : Fin r → Matrix n n ℂ,
    (∀ k, (M k).PosSemidef) ∧ (∑ k, M k = 1) ∧
    ComplexAffine ρ E Ebar (physicalFirstMoment η M) ∧
    v = realTrace (ρ * physicalSecondMoment η M)}

def sepProgramValues (ρ E Ebar : Matrix n n ℂ) : Set ℝ :=
  {v | ∃ C B : Matrix n n ℂ, IsSEP (moment C B) ∧ ComplexAffine ρ E Ebar C ∧
    v = realTrace (ρ * B)}

theorem physicalSecondMoment_psd {r : ℕ} (η : Fin r → ℂ)
    (M : Fin r → Matrix n n ℂ) (hM : ∀ k, (M k).PosSemidef) :
    (physicalSecondMoment η M).PosSemidef :=
  psd_finite_sum _ (fun k => (hM k).smul (star_mul_self_nonneg (η k)))

theorem sep_moment_second_psd {C B : Matrix n n ℂ} (hY : IsSEP (moment C B)) :
    B.PosSemidef := by
  exact (sep_implies_ppt hY).1.submatrix (Sum.inr : n → n ⊕ n)

theorem physical_value_is_sep {ρ E Ebar : Matrix n n ℂ} {v : ℝ}
    (hv : v ∈ finitePhysicalValues ρ E Ebar) : v ∈ sepProgramValues ρ E Ebar := by
  obtain ⟨r, η, M, hM, hn, ha, hc⟩ := hv
  exact ⟨physicalFirstMoment η M, physicalSecondMoment η M,
    physical_moment_isSEP η M hM hn, ha, hc⟩

theorem sep_value_has_physical_lower {ρ E Ebar : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) {v : ℝ} (hv : v ∈ sepProgramValues ρ E Ebar) :
    ∃ u ∈ finitePhysicalValues ρ E Ebar, u ≤ v := by
  obtain ⟨C, B, hY, ha, rfl⟩ := hv
  obtain ⟨r, η, M, Qslack, hM, hn, hQ, hfirst, hsecond, hcost⟩ :=
    sep_reconstruction hρ hY
  refine ⟨realTrace (ρ * physicalSecondMoment η M), ⟨r, η, M, hM, hn, ?_, rfl⟩, hcost⟩
  rwa [hfirst]

theorem finitePhysicalValues_bddBelow {ρ E Ebar : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) : BddBelow (finitePhysicalValues ρ E Ebar) := by
  refine ⟨0, ?_⟩
  rintro v ⟨r, η, M, hM, _, _, rfl⟩
  exact realTrace_product_nonneg hρ (physicalSecondMoment_psd η M hM)

theorem sepProgramValues_bddBelow {ρ E Ebar : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) : BddBelow (sepProgramValues ρ E Ebar) := by
  refine ⟨0, ?_⟩
  rintro v ⟨C, B, hY, _, rfl⟩
  exact realTrace_product_nonneg hρ (sep_moment_second_psd hY)

/-- The actual finite-outcome, identity-weight SEP formulation.
This theorem does not identify finite and general measurable outcome infima,
and does not itself prove whitening for a general weight. -/
theorem finite_tight_sep_infimum {ρ E Ebar : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hfeas : (finitePhysicalValues ρ E Ebar).Nonempty) :
    sInf (finitePhysicalValues ρ E Ebar) = sInf (sepProgramValues ρ E Ebar) := by
  have hsub : finitePhysicalValues ρ E Ebar ⊆ sepProgramValues ρ E Ebar :=
    fun _ h => physical_value_is_sep h
  have hsep : (sepProgramValues ρ E Ebar).Nonempty := hfeas.mono hsub
  apply le_antisymm
  · apply le_csInf hsep
    intro v hv
    obtain ⟨u, hu, huv⟩ := sep_value_has_physical_lower hρ hv
    exact (csInf_le (finitePhysicalValues_bddBelow hρ) hu).trans huv
  · apply le_csInf hfeas
    intro v hv
    exact csInf_le (sepProgramValues_bddBelow hρ) (hsub hv)

#print axioms physicalSecondMoment_psd
#print axioms sep_moment_second_psd
#print axioms physical_value_is_sep
#print axioms sep_value_has_physical_lower
#print axioms finitePhysicalValues_bddBelow
#print axioms sepProgramValues_bddBelow
#print axioms finite_tight_sep_infimum
end ComplexEstimation