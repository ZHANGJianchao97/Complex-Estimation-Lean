import ComplexEstimation.Blocks.CommonBlockExactness

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

def rectangularLift {m : Type*} (J : Matrix n m ℂ) :
    Matrix (n ⊕ n) (m ⊕ m) ℂ := Matrix.fromBlocks J 0 0 J

def embedQuantum {m : Type*} [Fintype m] (J : Matrix n m ℂ)
    (Y : Matrix (m ⊕ m) (m ⊕ m) ℂ) :=
  rectangularLift J * Y * (rectangularLift J)ᴴ

theorem embedQuantum_tensorBlock {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix n m ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (Q : Matrix m m ℂ) :
    embedQuantum J (tensorBlock A Q) = tensorBlock A (J * Q * Jᴴ) := by
  simp [embedQuantum, rectangularLift, tensorBlock, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem sep_quantum_embedding {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix n m ℂ) {Y : Matrix (m ⊕ m) (m ⊕ m) ℂ} (hY : IsSEP Y) :
    IsSEP (embedQuantum J Y) := by
  obtain ⟨r, A, Q, hpos, hsum⟩ := hY
  refine ⟨r, A, fun k => J * Q k * Jᴴ,
    fun k => ⟨(hpos k).1, (hpos k).2.mul_mul_conjTranspose_same J⟩, ?_⟩
  rw [hsum]
  unfold embedQuantum
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact embedQuantum_tensorBlock J (A k) (Q k)

/-- Finite sums of actual finite-product decompositions remain in SEP. -/
theorem sep_finite_sum {r : ℕ}
    (Y : Fin r → Matrix (n ⊕ n) (n ⊕ n) ℂ) (hY : ∀ s, IsSEP (Y s)) :
    IsSEP (∑ s, Y s) := by
  choose count A Q hpos heq using hY
  let κ := (s : Fin r) × Fin (count s)
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, fun k => A (e k).1 (e k).2,
    fun k => Q (e k).1 (e k).2, fun k => hpos (e k).1 (e k).2, ?_⟩
  calc
    (∑ s, Y s) = ∑ s, ∑ k, tensorBlock (A s k) (Q s k) := by simp_rw [heq]
    _ = ∑ p : κ, tensorBlock (A p.1 p.2) (Q p.1 p.2) :=
      (Fintype.sum_sigma (fun p : κ => tensorBlock (A p.1 p.2) (Q p.1 p.2))).symm
    _ = _ := (e.sum_comp _).symm

/-- This is an explicit proposition parameter, not an axiom or an imported theorem.
The Peres-Horodecki criterion itself is NOT proved in this project. -/
def LowDimPPTToSEP : Prop :=
  ∀ d : ℕ, d ≤ 3 → ∀ Y : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ,
    IsPPT Y → IsSEP Y

/-- Conditional blockwise PPT-to-SEP and reassembly.
Only the low-dimensional Peres-Horodecki criterion is external to this proof.
This is not, by itself, the full common-block optimization theorem. -/
theorem blockwise_sep_reassembly_conditional
    (criterion : LowDimPPTToSEP) {r : ℕ} (d : Fin r → ℕ) (hd : ∀ s, d s ≤ 3)
    (J : (s : Fin r) → Matrix n (Fin (d s)) ℂ)
    (Y : (s : Fin r) → Matrix (Fin (d s) ⊕ Fin (d s)) (Fin (d s) ⊕ Fin (d s)) ℂ)
    (hPPT : ∀ s, IsPPT (Y s)) :
    IsSEP (∑ s, embedQuantum (J s) (Y s)) :=
  sep_finite_sum _ (fun s => sep_quantum_embedding (J s)
    (criterion (d s) (hd s) (Y s) (hPPT s)))

#print axioms embedQuantum_tensorBlock
#print axioms sep_quantum_embedding
#print axioms sep_finite_sum
#print axioms blockwise_sep_reassembly_conditional
end ComplexEstimation