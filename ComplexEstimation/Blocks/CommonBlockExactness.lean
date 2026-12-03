import ComplexEstimation.Cones.ExactConeFormulations

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

def IsProjectionPartition {r : ℕ} (P : Fin r → Matrix n n ℂ) : Prop :=
  (∀ s, (P s).IsHermitian ∧ P s * P s = P s) ∧
  (∀ s t, s ≠ t → P s * P t = 0) ∧ ∑ s, P s = 1

def quantumPinch {r : ℕ} (P : Fin r → Matrix n n ℂ) (A : Matrix n n ℂ) :=
  ∑ s, P s * A * P s

def auxiliaryLift (P : Matrix n n ℂ) := Matrix.fromBlocks P 0 0 P

def subsystemPinch {r : ℕ} (P : Fin r → Matrix n n ℂ)
    (Y : Matrix (n ⊕ n) (n ⊕ n) ℂ) :=
  ∑ s, auxiliaryLift (P s) * Y * auxiliaryLift (P s)

theorem auxiliaryLift_hermitian {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    (auxiliaryLift P).IsHermitian :=
  Matrix.IsHermitian.fromBlocks hP (by simp) hP

theorem auxiliaryLift_conjugate_fromBlocks (P A U V D : Matrix n n ℂ) :
    auxiliaryLift P * Matrix.fromBlocks A U V D * auxiliaryLift P =
      Matrix.fromBlocks (P * A * P) (P * U * P) (P * V * P) (P * D * P) := by
  simp [auxiliaryLift, Matrix.fromBlocks_multiply]

theorem subsystemPinch_fromBlocks {r : ℕ} (P : Fin r → Matrix n n ℂ)
    (A U V D : Matrix n n ℂ) :
    subsystemPinch P (Matrix.fromBlocks A U V D) =
      Matrix.fromBlocks (quantumPinch P A) (quantumPinch P U)
        (quantumPinch P V) (quantumPinch P D) := by
  unfold subsystemPinch
  simp_rw [auxiliaryLift_conjugate_fromBlocks]
  exact sum_fromBlocks _ _ _ _

theorem subsystemPinch_partialTranspose {r : ℕ} (P : Fin r → Matrix n n ℂ)
    (Y : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    partialTranspose (subsystemPinch P Y) = subsystemPinch P (partialTranspose Y) := by
  obtain ⟨A, U, V, D, rfl⟩ :
      ∃ A U V D : Matrix n n ℂ, Y = Matrix.fromBlocks A U V D :=
    ⟨Y.toBlocks₁₁, Y.toBlocks₁₂, Y.toBlocks₂₁, Y.toBlocks₂₂,
      (Matrix.fromBlocks_toBlocks Y).symm⟩
  simp only [subsystemPinch_fromBlocks, partialTranspose_fromBlocks]

theorem subsystemPinch_psd {r : ℕ} (P : Fin r → Matrix n n ℂ)
    (hP : ∀ s, (P s).IsHermitian)
    {Y : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hY : Y.PosSemidef) :
    (subsystemPinch P Y).PosSemidef := by
  apply psd_finite_sum
  intro s
  simpa only [(auxiliaryLift_hermitian (hP s)).eq] using
    hY.conjTranspose_mul_mul_same (auxiliaryLift (P s))

theorem subsystemPinch_ppt {r : ℕ} (P : Fin r → Matrix n n ℂ)
    (hP : ∀ s, (P s).IsHermitian)
    {Y : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hY : IsPPT Y) :
    IsPPT (subsystemPinch P Y) := by
  refine ⟨subsystemPinch_psd P hP hY.1, ?_⟩
  rw [subsystemPinch_partialTranspose]
  exact subsystemPinch_psd P hP hY.2

theorem quantumPinch_one {r : ℕ} (P : Fin r → Matrix n n ℂ)
    (hid : ∀ s, P s * P s = P s) (hsum : ∑ s, P s = 1) :
    quantumPinch P 1 = 1 := by
  simpa only [quantumPinch, Matrix.mul_one, hid] using hsum

theorem quantumPinch_adjoint {r : ℕ} (P : Fin r → Matrix n n ℂ)
    (hP : ∀ s, (P s).IsHermitian) (A : Matrix n n ℂ) :
    (quantumPinch P A)ᴴ = quantumPinch P Aᴴ := by
  unfold quantumPinch
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Matrix.conjTranspose_mul, (hP s).eq, Matrix.mul_assoc]

theorem subsystemPinch_moment {r : ℕ} (P : Fin r → Matrix n n ℂ)
    (hpart : IsProjectionPartition P) (C B : Matrix n n ℂ) :
    subsystemPinch P (moment C B) = moment (quantumPinch P C) (quantumPinch P B) := by
  unfold moment
  rw [subsystemPinch_fromBlocks, quantumPinch_one P (fun s => (hpart.1 s).2) hpart.2.2,
    ← quantumPinch_adjoint P (fun s => (hpart.1 s).1) C]

theorem quantumPinch_trace_preserved {r : ℕ} (P : Fin r → Matrix n n ℂ)
    (hid : ∀ s, P s * P s = P s) (hsum : ∑ s, P s = 1)
    (D A : Matrix n n ℂ) (hcomm : ∀ s, Commute D (P s)) :
    (D * quantumPinch P A).trace = (D * A).trace := by
  have hfix (s : Fin r) : P s * D * P s = D * P s := by
    rw [← (hcomm s).eq, Matrix.mul_assoc, hid]
  unfold quantumPinch
  rw [Matrix.mul_sum, Matrix.trace_sum]
  calc
    (∑ s, (D * (P s * A * P s)).trace) =
        ∑ s, ((P s * D * P s) * A).trace := by
      apply Finset.sum_congr rfl
      intro s _
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle' D (P s * A) (P s)
    _ = ∑ s, ((D * P s) * A).trace := by simp_rw [hfix]
    _ = (D * A).trace := by
      rw [← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hsum, Matrix.mul_one]

/-- The pinching stage of Appendix F: actual normalized PPT feasibility,
all three globally coupled affine equations, and objective are preserved.
No low-dimensional PPT-to-SEP assertion is assumed or concluded here. -/
theorem common_block_pinching_preserves_data {r : ℕ}
    (P : Fin r → Matrix n n ℂ) (hpart : IsProjectionPartition P)
    (ρ E Ebar C B : Matrix n n ℂ)
    (hcρ : ∀ s, Commute ρ (P s)) (hcE : ∀ s, Commute E (P s))
    (hcEbar : ∀ s, Commute Ebar (P s))
    (hPPT : IsPPT (moment C B)) (hAffine : ComplexAffine ρ E Ebar C) :
    IsPPT (moment (quantumPinch P C) (quantumPinch P B)) ∧
      ComplexAffine ρ E Ebar (quantumPinch P C) ∧
      realTrace (ρ * quantumPinch P B) = realTrace (ρ * B) := by
  have hid := fun s => (hpart.1 s).2
  have hs := hpart.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [← subsystemPinch_moment P hpart C B]
    exact subsystemPinch_ppt P (fun s => (hpart.1 s).1) hPPT
  · simpa only [ComplexAffine, quantumPinch_trace_preserved P hid hs ρ C hcρ,
      quantumPinch_trace_preserved P hid hs E C hcE,
      quantumPinch_trace_preserved P hid hs Ebar C hcEbar] using hAffine
  · unfold realTrace
    rw [quantumPinch_trace_preserved P hid hs ρ B hcρ]

#print axioms auxiliaryLift_hermitian
#print axioms auxiliaryLift_conjugate_fromBlocks
#print axioms subsystemPinch_fromBlocks
#print axioms subsystemPinch_partialTranspose
#print axioms subsystemPinch_psd
#print axioms subsystemPinch_ppt
#print axioms quantumPinch_one
#print axioms quantumPinch_adjoint
#print axioms subsystemPinch_moment
#print axioms quantumPinch_trace_preserved
#print axioms common_block_pinching_preserves_data
end ComplexEstimation