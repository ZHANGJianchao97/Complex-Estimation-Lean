import ComplexEstimation.LowDimensional.SupportDimension
import Mathlib.Analysis.Matrix.Order

noncomputable section
namespace CEPPT
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

theorem frame_diagonal_entry {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (U : Matrix p m ℂ) (v : m → ℂ) (i j : p) :
    frameMap U (diagonal v) i j = ∑ k, U i k * v k * star (U j k) := by
  change (U*diagonal v*Uᴴ) i j = _
  rw [Matrix.mul_apply]
  simp only [mul_diagonal,conjTranspose_apply]

/-- The spectral frame uses exactly rank A columns, including the empty frame at rank zero. -/
theorem thin_positive_support {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hp : A.PosSemidef) :
    ∃ (U : Matrix n (Fin A.rank) ℂ) (D : Matrix (Fin A.rank) (Fin A.rank) ℂ),
      Uᴴ*U = 1 ∧ D.PosDef ∧ frameMap U D = A := by
  classical
  let d := hp.isHermitian.eigenvalues
  let I := {i : n // d i ≠ 0}
  let e : I ≃ Fin A.rank := Fintype.equivFinOfCardEq hp.isHermitian.rank_eq_card_non_zero_eigs.symm
  let f : Fin A.rank ↪ n := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let V : Matrix n n ℂ := hp.isHermitian.eigenvectorUnitary
  let U := V.submatrix id f
  let D := diagonal (fun l => (d (f l) : ℂ))
  have hV : Vᴴ*V = 1 := (mem_unitaryGroup_iff').mp hp.isHermitian.eigenvectorUnitary.property
  refine ⟨U,D,?_,?_,?_⟩
  · calc
      Uᴴ*U = (Vᴴ*V).submatrix f f := by ext i j; rfl
      _ = 1 := by rw [hV,submatrix_one_embedding]
  · apply posDef_diagonal_iff.mpr
    intro l
    have hh : 0 < d (f l) := lt_of_le_of_ne (hp.eigenvalues_nonneg _) (e.symm l).property.symm
    exact_mod_cast hh
  · have he : A = frameMap V (diagonal (fun l => (d l : ℂ))) := hp.isHermitian.spectral_theorem
    ext i j
    let g (l : n) := V i l * (d l : ℂ) * star (V j l)
    rw [congrFun (congrFun he i) j,frame_diagonal_entry]
    rw [frame_diagonal_entry]
    change (∑ l, g (f l)) = ∑ l, g l
    calc
      _ = ∑ l : I, g l.val := e.symm.sum_comp (fun l => g l.val)
      _ = ∑ l, g l := by
        have hz : (∑ l : {j : n // ¬ d j ≠ 0}, g l.val) = 0 := by
          apply Finset.sum_eq_zero
          intro l _
          simp [g,not_ne_iff.mp l.property]
        have hh := Fintype.sum_subtype_add_sum_subtype (fun l => d l ≠ 0) g
        simpa only [hz,add_zero] using hh
end CEPPT