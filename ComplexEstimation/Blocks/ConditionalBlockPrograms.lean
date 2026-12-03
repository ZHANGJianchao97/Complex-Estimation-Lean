import ComplexEstimation.Blocks.QuantumCompression
import ComplexEstimation.Blocks.CommonBlockTangents
import ComplexEstimation.Cones.NagaokaConeFormulation

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem isometry_projection_partition {r : ℕ} (d : Fin r → ℕ)
    (J : (s : Fin r) → Matrix n (Fin (d s)) ℂ)
    (hiso : ∀ s, (J s)ᴴ * J s = 1)
    (horth : ∀ s t, s ≠ t → (J s)ᴴ * J t = 0)
    (hsum : ∑ s, J s * (J s)ᴴ = 1) :
    IsProjectionPartition (fun s => J s * (J s)ᴴ) := by
  refine ⟨fun s => ⟨Matrix.isHermitian_mul_conjTranspose_self _, ?_⟩, ?_, hsum⟩
  · calc
      (J s * (J s)ᴴ) * (J s * (J s)ᴴ) =
          J s * ((J s)ᴴ * J s) * (J s)ᴴ := by simp only [Matrix.mul_assoc]
      _ = J s * (J s)ᴴ := by rw [hiso]; simp
  · intro s t hst
    calc
      (J s * (J s)ᴴ) * (J t * (J t)ᴴ) =
          J s * ((J s)ᴴ * J t) * (J t)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [horth s t hst]; simp

theorem conditional_ppt_value_is_sep
    (criterion : LowDimPPTToSEP) {r : ℕ} (d : Fin r → ℕ) (hd : ∀ s, d s ≤ 3)
    (J : (s : Fin r) → Matrix n (Fin (d s)) ℂ)
    (hpart : IsProjectionPartition (fun s => J s * (J s)ᴴ))
    (ρ E Ebar : Matrix n n ℂ)
    (hcρ : ∀ s, Commute ρ (J s * (J s)ᴴ))
    (hcE : ∀ s, Commute E (J s * (J s)ᴴ))
    (hcEbar : ∀ s, Commute Ebar (J s * (J s)ᴴ))
    {v : ℝ} (hv : v ∈ pptProgramValues ρ E Ebar) :
    v ∈ sepProgramValues ρ E Ebar := by
  obtain ⟨C, B, hPPT, ha, hc⟩ := hv
  let P := fun s => J s * (J s)ᴴ
  have hdata := common_block_pinching_preserves_data P hpart ρ E Ebar C B
    hcρ hcE hcEbar hPPT ha
  have hsep := blockwise_sep_reassembly_conditional criterion d hd J
    (fun s => embedQuantum (J s)ᴴ (moment C B))
    (fun s => embedQuantum_ppt (J s)ᴴ hPPT)
  have heq : (∑ s, embedQuantum (J s) (embedQuantum (J s)ᴴ (moment C B))) =
      moment (quantumPinch P C) (quantumPinch P B) := by
    calc
      _ = subsystemPinch P (moment C B) := by
        unfold subsystemPinch
        apply Finset.sum_congr rfl
        intro s _
        exact embedQuantum_compression (J s) (moment C B)
      _ = _ := subsystemPinch_moment P hpart C B
  rw [heq] at hsep
  exact ⟨quantumPinch P C, quantumPinch P B, hsep, hdata.2.1, hc.trans hdata.2.2.symm⟩

/-- Conditional equality is proved from actual cones and pinching, not assumed as a premise. -/
theorem conditional_common_block_cone_value_sets
    (criterion : LowDimPPTToSEP) {r : ℕ} (d : Fin r → ℕ) (hd : ∀ s, d s ≤ 3)
    (J : (s : Fin r) → Matrix n (Fin (d s)) ℂ)
    (hpart : IsProjectionPartition (fun s => J s * (J s)ᴴ))
    (ρ E Ebar : Matrix n n ℂ)
    (hcρ : ∀ s, Commute ρ (J s * (J s)ᴴ))
    (hcE : ∀ s, Commute E (J s * (J s)ᴴ))
    (hcEbar : ∀ s, Commute Ebar (J s * (J s)ᴴ)) :
    sepProgramValues ρ E Ebar = pptProgramValues ρ E Ebar := by
  ext v
  constructor
  · rintro ⟨C, B, hs, ha, hc⟩
    exact ⟨C, B, sep_implies_ppt hs, ha, hc⟩
  · exact conditional_ppt_value_is_sep criterion d hd J hpart ρ E Ebar hcρ hcE hcEbar

/-- Finite-outcome identity-weight common-block exactness, explicitly conditional
on Peres-Horodecki and with the common orthogonal blocks supplied as isometries.
General-outcome equivalence and general-weight whitening are separate unproved steps. -/
theorem finite_common_block_exactness_conditional
    (criterion : LowDimPPTToSEP) {r : ℕ} (d : Fin r → ℕ) (hd : ∀ s, d s ≤ 3)
    (J : (s : Fin r) → Matrix n (Fin (d s)) ℂ)
    (hiso : ∀ s, (J s)ᴴ * J s = 1)
    (horth : ∀ s t, s ≠ t → (J s)ᴴ * J t = 0)
    (hsum : ∑ s, J s * (J s)ᴴ = 1)
    {ρ E₁ E₂ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hE₁ : E₁.IsHermitian) (hE₂ : E₂.IsHermitian)
    (hcρ : ∀ s, Commute ρ (J s * (J s)ᴴ))
    (hc₁ : ∀ s, Commute E₁ (J s * (J s)ᴴ))
    (hc₂ : ∀ s, Commute E₂ (J s * (J s)ᴴ))
    (hfeas : (finitePhysicalValues ρ (wirtingerMinus E₁ E₂) (wirtingerPlus E₁ E₂)).Nonempty) :
    sInf (finitePhysicalValues ρ (wirtingerMinus E₁ E₂) (wirtingerPlus E₁ E₂)) =
      sInf (nagaokaProgramValues ρ E₁ E₂) := by
  have hpart := isometry_projection_partition d J hiso horth hsum
  have hm (s : Fin r) : Commute (wirtingerMinus E₁ E₂) (J s * (J s)ᴴ) := by
    change wirtingerMinus E₁ E₂ * (J s * (J s)ᴴ) = (J s * (J s)ᴴ) * wirtingerMinus E₁ E₂
    simp only [wirtingerMinus, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_sub, (hc₁ s).eq, (hc₂ s).eq]
  have hp (s : Fin r) : Commute (wirtingerPlus E₁ E₂) (J s * (J s)ᴴ) := by
    change wirtingerPlus E₁ E₂ * (J s * (J s)ᴴ) = (J s * (J s)ᴴ) * wirtingerPlus E₁ E₂
    simp only [wirtingerPlus, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, (hc₁ s).eq, (hc₂ s).eq]
  have hsets := conditional_common_block_cone_value_sets criterion d hd J hpart ρ _ _ hcρ hm hp
  have hN : (nagaokaProgramValues ρ E₁ E₂).Nonempty := by
    obtain ⟨v, hv⟩ := hfeas
    obtain ⟨C, B, hs, ha, hc⟩ := physical_value_is_sep hv
    have hP : v ∈ pptProgramValues ρ (wirtingerMinus E₁ E₂) (wirtingerPlus E₁ E₂) :=
      ⟨C, B, sep_implies_ppt hs, ha, hc⟩
    obtain ⟨u, hu, _⟩ := ppt_value_has_nagaoka_lower hρ hE₁ hE₂ hP
    exact ⟨u, hu⟩
  calc
    _ = sInf (sepProgramValues ρ (wirtingerMinus E₁ E₂) (wirtingerPlus E₁ E₂)) :=
      finite_tight_sep_infimum hρ hfeas
    _ = sInf (pptProgramValues ρ (wirtingerMinus E₁ E₂) (wirtingerPlus E₁ E₂)) := by rw [hsets]
    _ = _ := (identity_weight_nagaoka_ppt_infimum hρ hE₁ hE₂ hN).symm

#print axioms isometry_projection_partition
#print axioms conditional_ppt_value_is_sep
#print axioms conditional_common_block_cone_value_sets
#print axioms finite_common_block_exactness_conditional
end ComplexEstimation