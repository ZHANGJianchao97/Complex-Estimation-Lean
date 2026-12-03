/- Copyright 2026 Physical Superintelligence PBC. Apache-2.0.
Adapted from PPTCompositionBound/ForMathlib/UnitaryEigenbasis.lean.
Changes here generalize unitary to normal matrices and port the proof to Lean 4.24. -/
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Matrix
namespace CEPPT
theorem cartesian_re_hermitian {n : Type*} (W : Matrix n n ℂ) :
    ((1 / 2 : ℂ) • (W + Wᴴ)).IsHermitian := by
  have hstar : star (1 / 2 : ℂ) = 1 / 2 := by simp
  show ((1 / 2 : ℂ) • (W + Wᴴ))ᴴ = (1 / 2 : ℂ) • (W + Wᴴ)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, hstar, add_comm Wᴴ W]

theorem cartesian_im_hermitian {n : Type*} (W : Matrix n n ℂ) :
    ((-Complex.I / 2) • (W - Wᴴ)).IsHermitian := by
  have hstar : star (-Complex.I / 2) = Complex.I / 2 := by simp
  show ((-Complex.I / 2) • (W - Wᴴ))ᴴ = (-Complex.I / 2) • (W - Wᴴ)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, hstar]
  module

theorem cartesian_reconstruct {n : Type*} (W : Matrix n n ℂ) :
    (1 / 2 : ℂ) • (W + Wᴴ) + Complex.I • ((-Complex.I / 2) • (W - Wᴴ)) = W := by
  have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
  rw [smul_smul, hI]
  module

theorem cartesian_parts_commute {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℂ) (hW : Wᴴ * W = W * Wᴴ) :
    Commute ((1 / 2 : ℂ) • (W + Wᴴ)) ((-Complex.I / 2) • (W - Wᴴ)) := by
  have hMP : (W - Wᴴ) * (W + Wᴴ) = (W + Wᴴ) * (W - Wᴴ) := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.mul_sub, hW]
    abel
  change ((1 / 2 : ℂ) • (W + Wᴴ)) * ((-Complex.I / 2) • (W - Wᴴ)) =
    ((-Complex.I / 2) • (W - Wᴴ)) * ((1 / 2 : ℂ) • (W + Wᴴ))
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hMP, mul_comm (-Complex.I / 2) (1 / 2 : ℂ)]

theorem joint_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {d : ℕ} (hn : Module.finrank ℂ E = d)
    (J : ℂ × ℂ → Submodule ℂ E) (hd : DirectSum.IsInternal J)
    (ho : OrthogonalFamily ℂ (fun i => ↥(J i)) (fun i => (J i).subtypeₗᵢ)) :
    ∃ (b : OrthonormalBasis (Fin d) ℂ E) (idx : Fin d → ℂ × ℂ),
      ∀ j, b j ∈ J (idx j) := by
  classical
  have hf : Set.Finite {i | J i ≠ ⊥} :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hd.submodule_iSupIndep
  let I := {i : ℂ × ℂ // J i ≠ ⊥}
  letI : Fintype I := hf.fintype
  have hd' : DirectSum.IsInternal (fun i : I => J i.val) := DirectSum.isInternal_ne_bot_iff.mpr hd
  have ho' : OrthogonalFamily ℂ (fun i : I => ↥(J i.val)) (fun i => (J i.val).subtypeₗᵢ) :=
    ho.comp (f := (Subtype.val : I → ℂ × ℂ)) Subtype.val_injective
  exact ⟨hd'.subordinateOrthonormalBasis hn ho',
    fun j => (hd'.subordinateOrthonormalBasisIndex hn j ho').val,
    fun j => hd'.subordinateOrthonormalBasis_subordinate hn j ho'⟩

/-- A normal complex matrix has an orthonormal column eigenbasis. -/
theorem normal_eigenbasis (d : ℕ) (W : Matrix (Fin d) (Fin d) ℂ)
    (hW : Wᴴ * W = W * Wᴴ) :
    ∃ (U : Matrix (Fin d) (Fin d) ℂ) (c : Fin d → ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      W * U = U * Matrix.diagonal c := by
  classical
  let A : Matrix (Fin d) (Fin d) ℂ := (1 / 2 : ℂ) • (W + Wᴴ)
  let B : Matrix (Fin d) (Fin d) ℂ := (-Complex.I / 2) • (W - Wᴴ)
  have hA : A.IsHermitian := cartesian_re_hermitian W
  have hB : B.IsHermitian := cartesian_im_hermitian W
  have hAB : Commute A B := cartesian_parts_commute W hW
  have hAs : A.toEuclideanLin.IsSymmetric :=
    Matrix.isHermitian_iff_isSymmetric.mp hA
  have hBs : B.toEuclideanLin.IsSymmetric :=
    Matrix.isHermitian_iff_isSymmetric.mp hB
  have hABs : Commute A.toEuclideanLin B.toEuclideanLin := by
    change A.toEuclideanLin ∘ₗ B.toEuclideanLin =
      B.toEuclideanLin ∘ₗ A.toEuclideanLin
    ext1 v
    apply WithLp.ofLp_injective 2
    change A *ᵥ (B *ᵥ WithLp.ofLp v) = B *ᵥ (A *ᵥ WithLp.ofLp v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAB.eq]
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by simp
  let J : ℂ × ℂ → Submodule ℂ (EuclideanSpace ℂ (Fin d)) := fun i =>
    Module.End.eigenspace A.toEuclideanLin i.2 ⊓
      Module.End.eigenspace B.toEuclideanLin i.1
  have hdecomp : DirectSum.IsInternal J :=
    hAs.directSum_isInternal_of_commute hBs hABs
  obtain ⟨b,idx,hidx⟩ := joint_basis hn J hdecomp (hAs.orthogonalFamily_eigenspace_inf_eigenspace hBs)
  let c : Fin d → ℂ := fun j => (idx j).2 + Complex.I * (idx j).1
  have hbA (j : Fin d) : A.toEuclideanLin (b j) = (idx j).2 • b j := by
    have hj : b j ∈ J (idx j) :=
      hidx j
    exact Module.End.mem_eigenspace_iff.mp hj.1
  have hbB (j : Fin d) : B.toEuclideanLin (b j) = (idx j).1 • b j := by
    have hj : b j ∈ J (idx j) :=
      hidx j
    exact Module.End.mem_eigenspace_iff.mp hj.2
  have hrec : A + Complex.I • B = W := cartesian_reconstruct W
  have hbW (j : Fin d) : W.toEuclideanLin (b j) = c j • b j := by
    rw [← hrec]
    change (Matrix.toEuclideanLin (A + Complex.I • B)) (b j) =
      ((idx j).2 + Complex.I * (idx j).1) • b j
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hbA, hbB, smul_smul, add_smul]
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => b j i
  have hU : Uᴴ * U = 1 := by
    change ((EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b.toBasis)ᴴ *
      (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b.toBasis = 1
    exact (EuclideanSpace.basisFun (Fin d) ℂ).toMatrix_orthonormalBasis_conjTranspose_mul_self b
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hWU : W * U = U * Matrix.diagonal c := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal]
    have hj := congrArg (fun x : EuclideanSpace ℂ (Fin d) => x i) (hbW j)
    change (∑ k, W i k * b j k) = c j * b j i at hj
    change (∑ k, W i k * b j k) = b j i * c j
    exact hj.trans (mul_comm _ _)
  exact ⟨U,c,hU,hU',hWU⟩
end CEPPT