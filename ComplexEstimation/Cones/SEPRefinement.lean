import ComplexEstimation.Cones.SEPCone

set_option autoImplicit false
noncomputable section
namespace ComplexEstimation
open Matrix
open scoped Matrix ComplexOrder MatrixOrder Kronecker
variable {n : Type*} [Fintype n] [DecidableEq n]

def rankOneAux (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![α * star α, α * star β; β * star α, β * star β]

theorem auxiliary_psd_rankOne_decomposition {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) :
    ∃ α β : Fin 2 → ℂ, A = ∑ j, rankOneAux (α j) (β j) := by
  let R := CFC.sqrt A
  have hR := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have heq : A = R * Rᴴ := by
    rw [hR.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  refine ⟨fun j => R 0 j, fun j => R 1 j, heq.trans ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankOneAux, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Fin.sum_univ_two]

theorem tensorBlock_sum_left {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin 2) (Fin 2) ℂ) (Q : Matrix n n ℂ) :
    tensorBlock (∑ j, A j) Q = ∑ j, tensorBlock (A j) Q := by
  ext i j
  cases i <;> cases j <;>
    simp [tensorBlock, Matrix.sum_apply, Finset.sum_mul]

/-- Every finite product-positive SEP decomposition has a finite rank-one auxiliary refinement. -/
theorem sep_rankOne_refinement {Y : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hY : IsSEP Y) :
    ∃ r : ℕ, ∃ α β : Fin r → ℂ, ∃ Q : Fin r → Matrix n n ℂ,
      (∀ k, (Q k).PosSemidef) ∧ Y = ∑ k, tensorBlock (rankOneAux (α k) (β k)) (Q k) := by
  obtain ⟨r, A, Q, hpos, hsum⟩ := hY
  choose α β heq using fun k => auxiliary_psd_rankOne_decomposition (hpos k).1
  let κ := Fin r × Fin 2
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, fun k => α (e k).1 (e k).2,
    fun k => β (e k).1 (e k).2, fun k => Q (e k).1,
    fun k => (hpos (e k).1).2, ?_⟩
  calc
    Y = ∑ k, tensorBlock (A k) (Q k) := hsum
    _ = ∑ k, ∑ j, tensorBlock (rankOneAux (α k j) (β k j)) (Q k) := by
      simp_rw [heq, tensorBlock_sum_left]
    _ = ∑ p : κ, tensorBlock (rankOneAux (α p.1 p.2) (β p.1 p.2)) (Q p.1) :=
      (Fintype.sum_prod_type (fun p : Fin r × Fin 2 =>
        tensorBlock (rankOneAux (α p.1 p.2) (β p.1 p.2)) (Q p.1))).symm
    _ = ∑ k, tensorBlock (rankOneAux (α (e k).1 (e k).2)
        (β (e k).1 (e k).2)) (Q (e k).1) := (e.sum_comp _).symm

#print axioms auxiliary_psd_rankOne_decomposition
#print axioms tensorBlock_sum_left
#print axioms sep_rankOne_refinement
end ComplexEstimation