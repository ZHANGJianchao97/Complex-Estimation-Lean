import ComplexEstimation.Cones.SEPRefinement

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

def reconstructedEstimator (α β : ℂ) : ℂ := star β / star α
def reconstructedEffect (α : ℂ) (Q : Matrix n n ℂ) :=
  (star α * α) • Q
def zeroComponentSlack (α β : ℂ) (Q : Matrix n n ℂ) :=
  if α = 0 then (star β * β) • Q else 0

theorem reconstruction_first_coefficient (α β : ℂ) :
    reconstructedEstimator α β * (star α * α) = α * star β := by
  by_cases h : α = 0
  · simp [reconstructedEstimator, h]
  · unfold reconstructedEstimator
    rw [← mul_assoc, div_mul_cancel₀ _ (star_ne_zero.mpr h), mul_comm]

theorem reconstruction_second_coefficient (α β : ℂ) :
    (star (reconstructedEstimator α β) * reconstructedEstimator α β) * (star α * α) =
      if α = 0 then 0 else star β * β := by
  by_cases h : α = 0
  · simp [reconstructedEstimator, h]
  · have hs : star (reconstructedEstimator α β) = β / α := by
      simp [reconstructedEstimator, StarMul.star_mul, star_inv]
    rw [if_neg h, mul_assoc, reconstruction_first_coefficient, hs,
      ← mul_assoc, div_mul_cancel₀ _ h, mul_comm]

theorem reconstructedEffect_psd (α : ℂ) {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    (reconstructedEffect α Q).PosSemidef :=
  hQ.smul (star_mul_self_nonneg α)

theorem zeroComponentSlack_psd (α β : ℂ) {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    (zeroComponentSlack α β Q).PosSemidef := by
  by_cases h : α = 0
  · simpa only [zeroComponentSlack, if_pos h] using hQ.smul (star_mul_self_nonneg β)
  · simp only [zeroComponentSlack, if_neg h]
    exact Matrix.PosSemidef.zero

theorem reconstructed_first_term (α β : ℂ) (Q : Matrix n n ℂ) :
    reconstructedEstimator α β • reconstructedEffect α Q = (α * star β) • Q := by
  rw [reconstructedEffect, smul_smul, reconstruction_first_coefficient]

theorem reconstructed_second_term (α β : ℂ) (Q : Matrix n n ℂ) :
    (star (reconstructedEstimator α β) * reconstructedEstimator α β) • reconstructedEffect α Q +
      zeroComponentSlack α β Q = (β * star β) • Q := by
  by_cases h : α = 0
  · simp [reconstructedEffect, reconstructedEstimator, zeroComponentSlack, h, mul_comm]
  · simp only [reconstructedEffect, smul_smul, reconstruction_second_coefficient,
      if_neg h, zeroComponentSlack, add_zero]
    rw [mul_comm (star β) β]

/-- Appendix D reconstruction from the actual finite-sum SEP cone.
Zero-first-component terms remain positive second-moment slack. -/
theorem sep_reconstruction {ρ C B : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hY : IsSEP (moment C B)) :
    ∃ r : ℕ, ∃ η : Fin r → ℂ, ∃ M : Fin r → Matrix n n ℂ,
      ∃ Qslack : Matrix n n ℂ, (∀ k, (M k).PosSemidef) ∧ (∑ k, M k = 1) ∧
        Qslack.PosSemidef ∧ physicalFirstMoment η M = C ∧
        physicalSecondMoment η M = B - Qslack ∧
        realTrace (ρ * physicalSecondMoment η M) ≤ realTrace (ρ * B) := by
  obtain ⟨r, α, β, Q, hQ, hsum⟩ := sep_rankOne_refinement hY
  let η : Fin r → ℂ := fun k => reconstructedEstimator (α k) (β k)
  let M : Fin r → Matrix n n ℂ := fun k => reconstructedEffect (α k) (Q k)
  let Qslack := ∑ k, zeroComponentSlack (α k) (β k) (Q k)
  have hM : ∀ k, (M k).PosSemidef := fun k => reconstructedEffect_psd (α k) (hQ k)
  have hslack : Qslack.PosSemidef :=
    psd_finite_sum _ (fun k => zeroComponentSlack_psd (α k) (β k) (hQ k))
  have hn : ∑ k, M k = 1 := by
    ext i j
    have h := congrFun (congrFun hsum (Sum.inl i)) (Sum.inl j)
    simpa [moment, tensorBlock, rankOneAux, M, reconstructedEffect,
      Matrix.sum_apply, mul_comm] using h.symm
  have hf : (∑ k, (α k * star (β k)) • Q k) = C := by
    ext i j
    have h := congrFun (congrFun hsum (Sum.inl i)) (Sum.inr j)
    simpa [moment, tensorBlock, rankOneAux, Matrix.sum_apply] using h.symm
  have hb : (∑ k, (β k * star (β k)) • Q k) = B := by
    ext i j
    have h := congrFun (congrFun hsum (Sum.inr i)) (Sum.inr j)
    simpa [moment, tensorBlock, rankOneAux, Matrix.sum_apply] using h.symm
  have hfirst : physicalFirstMoment η M = C := by
    unfold physicalFirstMoment
    simp only [η, M, reconstructed_first_term]
    exact hf
  have hsecond_add : physicalSecondMoment η M + Qslack = B := by
    calc
      physicalSecondMoment η M + Qslack =
          ∑ k, ((star (η k) * η k) • M k + zeroComponentSlack (α k) (β k) (Q k)) :=
        (Finset.sum_add_distrib).symm
      _ = ∑ k, (β k * star (β k)) • Q k := by
        apply Finset.sum_congr rfl
        intro k _
        exact reconstructed_second_term (α k) (β k) (Q k)
      _ = B := hb
  have hsecond : physicalSecondMoment η M = B - Qslack := by
    rw [← hsecond_add]
    abel
  have hdiff : (B - physicalSecondMoment η M).PosSemidef := by
    rw [← hsecond_add]
    simpa only [add_sub_cancel_left] using hslack
  exact ⟨r, η, M, Qslack, hM, hn, hslack, hfirst, hsecond,
    realTrace_product_mono hρ hdiff⟩

#print axioms reconstruction_first_coefficient
#print axioms reconstruction_second_coefficient
#print axioms reconstructedEffect_psd
#print axioms zeroComponentSlack_psd
#print axioms reconstructed_first_term
#print axioms reconstructed_second_term
#print axioms sep_reconstruction
end ComplexEstimation