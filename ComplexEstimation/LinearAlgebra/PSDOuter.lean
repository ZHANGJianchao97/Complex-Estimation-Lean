import ComplexEstimation.LinearAlgebra.DefectGrams
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section
namespace CEPPT
open Matrix
open scoped Matrix ComplexOrder

/-- A positive qutrit matrix of rank at most one is an unweighted outer product.
    If every eigenvalue is zero the resulting column is zero. -/
theorem psd_rank_le_one_outer (D : Mat3) (hd : D.PosSemidef) (hr : D.rank ≤ 1) :
    ∃ x : Vec3, D = outer x := by
  classical
  let e := hd.isHermitian.eigenvalues
  let U : Mat3 := hd.isHermitian.eigenvectorUnitary
  have hc : Fintype.card {i // e i ≠ 0} ≤ 1 := by
    rw [hd.isHermitian.rank_eq_card_non_zero_eigs] at hr
    exact hr
  have hs : Subsingleton {i // e i ≠ 0} := Fintype.card_le_one_iff_subsingleton.mp hc
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, ∀ j ≠ k, e j = 0 := by
    by_cases h : ∃ k, e k ≠ 0
    · obtain ⟨k,hk⟩ := h
      refine ⟨k,fun j hj => ?_⟩
      by_contra hne
      exact hj (congrArg Subtype.val (hs.elim (⟨j,hne⟩ : {i // e i ≠ 0}) ⟨k,hk⟩))
    · push_neg at h
      exact ⟨0,fun j _ => h j⟩
  let t : ℝ := Real.sqrt (e k)
  have ht : (t : ℂ) * (t : ℂ) = (e k : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hd.eigenvalues_nonneg k)
  let x : Vec3 := WithLp.toLp 2 (fun i => (t : ℂ)*U i k)
  refine ⟨x,?_⟩
  ext i j
  have spec : D = U * diagonal (fun l => (e l : ℂ)) * Uᴴ := hd.isHermitian.spectral_theorem
  calc
    D i j = ∑ l, U i l * (e l : ℂ) * star (U j l) := by
      conv => lhs; rw [spec, Matrix.mul_apply]
      simp only [mul_diagonal, conjTranspose_apply]
    _ = U i k * (e k : ℂ) * star (U j k) := by
      apply Finset.sum_eq_single k
      · intro l _ hl
        simp [hk l hl]
      · simp
    _ = outer x i j := by
      simp only [outer, Matrix.mul_apply, Fintype.sum_unique, col, conjTranspose_apply]
      change _ = ((t : ℂ) * U i k) * star ((t : ℂ) * U j k)
      simp only [StarMul.star_mul, Complex.star_def, Complex.conj_ofReal]
      rw [← ht]
      ring
end CEPPT