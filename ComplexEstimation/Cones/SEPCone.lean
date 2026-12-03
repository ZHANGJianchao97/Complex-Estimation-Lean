import ComplexEstimation.Cones.PPTCone
import ComplexEstimation.TraceNorm.SquareRootTrace
import Mathlib.LinearAlgebra.Matrix.Kronecker

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder MatrixOrder Kronecker
variable {n : Type*} [Fintype n] [DecidableEq n]

def auxQuantumIndex : n ⊕ n → Fin 2 × n
  | Sum.inl i => (0, i)
  | Sum.inr i => (1, i)

/-- The ordinary tensor product A tensor Q, in the manuscript's two-by-two block coordinates. -/
def tensorBlock (A : Matrix (Fin 2) (Fin 2) ℂ) (Q : Matrix n n ℂ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks (A 0 0 • Q) (A 0 1 • Q) (A 1 0 • Q) (A 1 1 • Q)

theorem tensorBlock_eq_kronecker (A : Matrix (Fin 2) (Fin 2) ℂ) (Q : Matrix n n ℂ) :
    tensorBlock A Q = (A ⊗ₖ Q).submatrix auxQuantumIndex auxQuantumIndex := by
  ext i j
  cases i <;> cases j <;> rfl

theorem kronecker_psd {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} {Q : Matrix n n ℂ}
    (hA : A.PosSemidef) (hQ : Q.PosSemidef) : (A ⊗ₖ Q).PosSemidef := by
  have hR := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hS := (CFC.sqrt_nonneg Q).posSemidef.isHermitian
  have ha : A = (CFC.sqrt A)ᴴ * CFC.sqrt A := by
    rw [hR.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hq : Q = (CFC.sqrt Q)ᴴ * CFC.sqrt Q := by
    rw [hS.eq, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
  rw [ha, hq, Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem tensorBlock_psd {A : Matrix (Fin 2) (Fin 2) ℂ} {Q : Matrix n n ℂ}
    (hA : A.PosSemidef) (hQ : Q.PosSemidef) : (tensorBlock A Q).PosSemidef := by
  rw [tensorBlock_eq_kronecker]
  exact (kronecker_psd hA hQ).submatrix auxQuantumIndex

theorem partialTranspose_tensorBlock (A : Matrix (Fin 2) (Fin 2) ℂ) (Q : Matrix n n ℂ) :
    partialTranspose (tensorBlock A Q) = tensorBlock Aᵀ Q := by
  rw [tensorBlock, partialTranspose_fromBlocks]
  rfl

theorem psd_finite_sum {ι : Type*} [Fintype ι]
    (A : ι → Matrix n n ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (∑ i, A i).PosSemidef := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix n n ℂ).PosSemidef)
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hA i).add ih

theorem partialTranspose_sum {ι : Type*} [Fintype ι]
    (A : ι → Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    partialTranspose (∑ i, A i) = ∑ i, partialTranspose (A i) := by
  ext i j
  cases i <;> cases j <;> simp [partialTranspose, Matrix.sum_apply]

/-- Exactly the finite-sum product-positive cone of Section 3. -/
def IsSEP (Y : Matrix (n ⊕ n) (n ⊕ n) ℂ) : Prop :=
  ∃ r : ℕ, ∃ A : Fin r → Matrix (Fin 2) (Fin 2) ℂ, ∃ Q : Fin r → Matrix n n ℂ,
    (∀ k, (A k).PosSemidef ∧ (Q k).PosSemidef) ∧ Y = ∑ k, tensorBlock (A k) (Q k)

theorem sep_implies_ppt {Y : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hY : IsSEP Y) :
    IsPPT Y := by
  obtain ⟨r, A, Q, hpos, rfl⟩ := hY
  refine ⟨psd_finite_sum _ (fun k => tensorBlock_psd (hpos k).1 (hpos k).2), ?_⟩
  rw [partialTranspose_sum]
  simp_rw [partialTranspose_tensorBlock]
  exact psd_finite_sum _ (fun k => tensorBlock_psd (hpos k).1.transpose (hpos k).2)

def auxiliaryRow (η : ℂ) : Matrix Unit (Fin 2) ℂ :=
  fun _ j => if j = 0 then 1 else η

def auxiliaryMoment (η : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (auxiliaryRow η)ᴴ * auxiliaryRow η

theorem auxiliaryMoment_psd (η : ℂ) : (auxiliaryMoment η).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

theorem auxiliaryMoment_tensor (η : ℂ) (M : Matrix n n ℂ) :
    tensorBlock (auxiliaryMoment η) M =
      Matrix.fromBlocks M (η • M) (star η • M) ((star η * η) • M) := by
  simp [tensorBlock, auxiliaryMoment, auxiliaryRow, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem sum_fromBlocks {r : ℕ} (A U V D : Fin r → Matrix n n ℂ) :
    (∑ k, Matrix.fromBlocks (A k) (U k) (V k) (D k)) =
      Matrix.fromBlocks (∑ k, A k) (∑ k, U k) (∑ k, V k) (∑ k, D k) := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.sum_apply]

def physicalFirstMoment {r : ℕ} (η : Fin r → ℂ) (M : Fin r → Matrix n n ℂ) :=
  ∑ k, η k • M k
def physicalSecondMoment {r : ℕ} (η : Fin r → ℂ) (M : Fin r → Matrix n n ℂ) :=
  ∑ k, (star (η k) * η k) • M k

theorem physical_moment_decomposition {r : ℕ}
    (η : Fin r → ℂ) (M : Fin r → Matrix n n ℂ)
    (hM : ∀ k, (M k).PosSemidef) (hnorm : ∑ k, M k = 1) :
    moment (physicalFirstMoment η M) (physicalSecondMoment η M) =
      ∑ k, tensorBlock (auxiliaryMoment (η k)) (M k) := by
  have hC : (physicalFirstMoment η M)ᴴ = ∑ k, star (η k) • M k := by
    unfold physicalFirstMoment
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
    exact Finset.sum_congr rfl (fun k _ => by rw [(hM k).isHermitian.eq])
  simp_rw [auxiliaryMoment_tensor]
  rw [sum_fromBlocks, hnorm, ← hC]
  rfl

theorem physical_moment_isSEP {r : ℕ}
    (η : Fin r → ℂ) (M : Fin r → Matrix n n ℂ)
    (hM : ∀ k, (M k).PosSemidef) (hnorm : ∑ k, M k = 1) :
    IsSEP (moment (physicalFirstMoment η M) (physicalSecondMoment η M)) :=
  ⟨r, auxiliaryMoment ∘ η, M, fun k => ⟨auxiliaryMoment_psd (η k), hM k⟩,
    physical_moment_decomposition η M hM hnorm⟩

#print axioms tensorBlock_eq_kronecker
#print axioms kronecker_psd
#print axioms tensorBlock_psd
#print axioms partialTranspose_tensorBlock
#print axioms psd_finite_sum
#print axioms partialTranspose_sum
#print axioms sep_implies_ppt
#print axioms auxiliaryMoment_psd
#print axioms auxiliaryMoment_tensor
#print axioms sum_fromBlocks
#print axioms physical_moment_decomposition
#print axioms physical_moment_isSEP
end ComplexEstimation