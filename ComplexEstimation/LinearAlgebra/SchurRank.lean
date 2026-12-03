import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace CEPPT
open Matrix Module
open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

/-- Insert the kernel of D in the bottom coordinates of diag(I,D). -/
def diagKerEquiv (D : M) :
    LinearMap.ker D.mulVecLin ≃ₗ[ℂ]
      LinearMap.ker (fromBlocks (1 : M) 0 0 D).mulVecLin := by
  let T := fromBlocks (1 : M) 0 0 D
  have ev (w : n ⊕ n → ℂ) :
      T *ᵥ w = Sum.elim (w ∘ Sum.inl) (D *ᵥ (w ∘ Sum.inr)) := by
    simp [T, fromBlocks_mulVec]
  let f : LinearMap.ker D.mulVecLin →ₗ[ℂ] LinearMap.ker T.mulVecLin := {
    toFun := fun v => ⟨Sum.elim 0 v.val, by
      change T *ᵥ _ = 0
      rw [ev]
      have hv : D *ᵥ v.val = 0 := v.property
      ext (i | i) <;> simp [Function.comp_def, hv]⟩
    map_add' := by intro v w; apply Subtype.ext; funext i; cases i <;> first | rfl | exact (zero_add (0 : ℂ)).symm
    map_smul' := by intro c w; apply Subtype.ext; funext i; cases i <;> first | rfl | exact (mul_zero c).symm }
  apply LinearEquiv.ofBijective f
  constructor
  · intro v w h
    exact Subtype.ext (funext (fun i => congrArg (fun z : LinearMap.ker T.mulVecLin => z.val (.inr i)) h))
  · intro w
    have hw : T *ᵥ w.val = 0 := w.property
    rw [ev] at hw
    have hv : D *ᵥ (w.val ∘ Sum.inr) = 0 := funext (fun i => congrFun hw (.inr i))
    refine ⟨⟨w.val ∘ Sum.inr,hv⟩,?_⟩
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact (congrFun hw (.inl i)).symm
    | inr i => rfl

theorem rank_diag_one (D : M) : (fromBlocks (1 : M) 0 0 D).rank = Fintype.card n + D.rank := by
  have hk := (diagKerEquiv D).finrank_eq
  have ha := LinearMap.finrank_range_add_finrank_ker (fromBlocks (1 : M) 0 0 D).mulVecLin
  have hd := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  simp only [Module.finrank_pi, Fintype.card_sum] at ha hd
  unfold Matrix.rank
  omega

/-- Unitriangular congruence, with bottom-left block B and identity leading block. -/
theorem schur_rank (B C : M) :
    (fromBlocks (1 : M) Bᴴ B C).rank = Fintype.card n + (C-B*Bᴴ).rank := by
  let L := fromBlocks (1 : M) 0 B (1 : M)
  let T := fromBlocks (1 : M) 0 0 (C-B*Bᴴ)
  have hL : IsUnit L.det := by simp [L,det_fromBlocks_zero₁₂]
  have hA : IsUnit Lᴴ.det := by simp [L,fromBlocks_conjTranspose,det_fromBlocks_zero₂₁]
  have he : L*T*Lᴴ = fromBlocks (1 : M) Bᴴ B C := by
    simp [L,T,fromBlocks_multiply,fromBlocks_conjTranspose]
  rw [← he, rank_mul_eq_left_of_isUnit_det Lᴴ _ hA, rank_mul_eq_right_of_isUnit_det L _ hL]
  exact rank_diag_one _
end CEPPT