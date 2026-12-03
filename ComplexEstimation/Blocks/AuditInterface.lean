import ComplexEstimation.Blocks.ConditionalBlockPrograms

set_option autoImplicit false
noncomputable section
namespace CEPPTAudit
open Matrix ComplexEstimation
open scoped Matrix ComplexOrder Kronecker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- CE's auxiliary coordinate identifies the direct sum with the tensor indices. -/
def auxEquiv : (n ⊕ n) ≃ Fin 2 × n where
  toFun := auxQuantumIndex
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv x := by cases x <;> simp [auxQuantumIndex]
  right_inv := by
    rintro ⟨a, i⟩
    fin_cases a <;> simp [auxQuantumIndex]

def transposeFirst (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  fun i j : Fin 2 × n => X (j.1, i.2) (i.1, j.2)

theorem pt_transport (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    partialTranspose (X.submatrix auxQuantumIndex auxQuantumIndex) =
      (transposeFirst X).submatrix auxQuantumIndex auxQuantumIndex := by
  ext i j
  cases i <;> cases j <;> rfl

theorem psd_transport (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    (X.submatrix auxQuantumIndex auxQuantumIndex).PosSemidef ↔ X.PosSemidef := by
  constructor
  · intro h
    have hh := h.submatrix (auxEquiv (n := n)).symm
    simpa only [Matrix.submatrix_submatrix, show auxQuantumIndex ∘ (auxEquiv (n := n)).symm = id
      from funext (fun i => (auxEquiv (n := n)).apply_symm_apply i), Matrix.submatrix_id_id] using hh
  · exact fun h => h.submatrix _

theorem ppt_transport (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    IsPPT (X.submatrix auxQuantumIndex auxQuantumIndex) ↔
      X.PosSemidef ∧ (transposeFirst X).PosSemidef := by
  rw [IsPPT, pt_transport, psd_transport, psd_transport]

/-- A literal finite sum, with no topological closure or trace equation. -/
def productSum (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) : Prop :=
  ∃ r : ℕ, ∃ A : Fin r → Matrix (Fin 2) (Fin 2) ℂ, ∃ Q : Fin r → Matrix n n ℂ,
    (∀ k, (A k).PosSemidef ∧ (Q k).PosSemidef) ∧ X = ∑ k, A k ⊗ₖ Q k

theorem sep_transport (X : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) :
    IsSEP (X.submatrix auxQuantumIndex auxQuantumIndex) ↔ productSum X := by
  constructor
  · rintro ⟨r, A, Q, h, eq⟩
    refine ⟨r, A, Q, h, ?_⟩
    ext i j
    have entry := congrFun (congrFun eq ((auxEquiv (n := n)).symm i)) ((auxEquiv (n := n)).symm j)
    simp only [tensorBlock_eq_kronecker, Matrix.sum_apply, Matrix.submatrix_apply] at entry ⊢
    change X (auxEquiv ((auxEquiv (n := n)).symm i)) (auxEquiv ((auxEquiv (n := n)).symm j)) =
      ∑ k, (A k ⊗ₖ Q k) (auxEquiv ((auxEquiv (n := n)).symm i)) (auxEquiv ((auxEquiv (n := n)).symm j)) at entry
    simpa only [Equiv.apply_symm_apply] using entry
  · rintro ⟨r, A, Q, h, rfl⟩
    refine ⟨r, A, Q, h, ?_⟩
    ext i j
    simp only [tensorBlock_eq_kronecker, Matrix.submatrix_apply, Matrix.sum_apply]

theorem sep_zero : IsSEP (0 : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
  refine ⟨0, Fin.elim0, Fin.elim0, (fun k => Fin.elim0 k), ?_⟩
  simp

theorem sep_dim_zero (Y : Matrix (Fin 0 ⊕ Fin 0) (Fin 0 ⊕ Fin 0) ℂ) : IsSEP Y := by
  rw [Subsingleton.elim Y 0]
  exact sep_zero

#check ComplexEstimation.LowDimPPTToSEP
#check ComplexEstimation.blockwise_sep_reassembly_conditional
#check ComplexEstimation.finite_common_block_exactness_conditional
#print axioms ComplexEstimation.sep_implies_ppt
#print axioms ComplexEstimation.finite_common_block_exactness_conditional
#print axioms auxEquiv
#print axioms transposeFirst
#print axioms pt_transport
#print axioms psd_transport
#print axioms ppt_transport
#print axioms productSum
#print axioms sep_transport
#print axioms sep_zero
#print axioms sep_dim_zero
end CEPPTAudit
