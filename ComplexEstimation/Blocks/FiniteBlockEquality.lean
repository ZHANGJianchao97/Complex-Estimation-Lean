import ComplexEstimation.LowDimensional.TwoByThreePPT
import ComplexEstimation.Blocks.ConditionalBlockPrograms

set_option autoImplicit false
noncomputable section
namespace CEPPT
open Matrix ComplexEstimation
open scoped Matrix ComplexOrder MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem blockwise_sep_reassembly
    {r : ℕ} (d : Fin r → ℕ) (hd : ∀ s, d s ≤ 3)
    (J : (s : Fin r) → Matrix n (Fin (d s)) ℂ)
    (Y : (s : Fin r) → Matrix (Fin (d s) ⊕ Fin (d s)) (Fin (d s) ⊕ Fin (d s)) ℂ)
    (hPPT : ∀ s, IsPPT (Y s)) :
    IsSEP (∑ s, embedQuantum (J s) (Y s)) :=
  blockwise_sep_reassembly_conditional low_dim_ppt_to_sep d hd J Y hPPT

theorem ppt_value_is_sep
    {r : ℕ} (d : Fin r → ℕ) (hd : ∀ s, d s ≤ 3)
    (J : (s : Fin r) → Matrix n (Fin (d s)) ℂ)
    (hpart : IsProjectionPartition (fun s => J s * (J s)ᴴ))
    (ρ E Ebar : Matrix n n ℂ)
    (hcρ : ∀ s, Commute ρ (J s * (J s)ᴴ))
    (hcE : ∀ s, Commute E (J s * (J s)ᴴ))
    (hcEbar : ∀ s, Commute Ebar (J s * (J s)ᴴ))
    {v : ℝ} (hv : v ∈ pptProgramValues ρ E Ebar) :
    v ∈ sepProgramValues ρ E Ebar :=
  conditional_ppt_value_is_sep low_dim_ppt_to_sep d hd J hpart ρ E Ebar hcρ hcE hcEbar hv

theorem common_block_cone_value_sets
    {r : ℕ} (d : Fin r → ℕ) (hd : ∀ s, d s ≤ 3)
    (J : (s : Fin r) → Matrix n (Fin (d s)) ℂ)
    (hpart : IsProjectionPartition (fun s => J s * (J s)ᴴ))
    (ρ E Ebar : Matrix n n ℂ)
    (hcρ : ∀ s, Commute ρ (J s * (J s)ᴴ))
    (hcE : ∀ s, Commute E (J s * (J s)ᴴ))
    (hcEbar : ∀ s, Commute Ebar (J s * (J s)ᴴ)) :
    sepProgramValues ρ E Ebar = pptProgramValues ρ E Ebar :=
  conditional_common_block_cone_value_sets low_dim_ppt_to_sep d hd J hpart ρ E Ebar hcρ hcE hcEbar

theorem finite_common_block_exactness
    {r : ℕ} (d : Fin r → ℕ) (hd : ∀ s, d s ≤ 3)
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
      sInf (nagaokaProgramValues ρ E₁ E₂) :=
  finite_common_block_exactness_conditional low_dim_ppt_to_sep d hd J hiso horth hsum hρ hE₁ hE₂ hcρ hc₁ hc₂ hfeas

end CEPPT