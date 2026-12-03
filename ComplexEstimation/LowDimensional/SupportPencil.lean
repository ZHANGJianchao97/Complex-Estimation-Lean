import ComplexEstimation.LowDimensional.ThinSupport

noncomputable section
namespace CEPPT
open Matrix
open scoped Matrix ComplexOrder MatrixOrder

variable {p m k : Type*} [Fintype p] [Fintype m] [Fintype k]

theorem frame_comp (U : Matrix p m ℂ) (V : Matrix m k ℂ) (A : Matrix k k ℂ) :
    frameMap (U*V) A = frameMap U (frameMap V A) := by
  simp [frameMap,conjTranspose_mul,Matrix.mul_assoc]

theorem frame_adjoint (U : Matrix p m ℂ) (A : Matrix m m ℂ) :
    (frameMap U A)ᴴ = frameMap U Aᴴ := by
  simp [frameMap,conjTranspose_mul,Matrix.mul_assoc]

structure SpectralPencil (Y H : Matrix p p ℂ) (r : ℕ) where
  columns : Matrix p (Fin r) ℂ
  values : Fin r → ℝ
  base : frameMap columns 1 = Y
  direction : frameMap columns (diagonal (fun i => (values i : ℂ))) = H

/-- Whiten on the positive support and diagonalize its relative Hermitian direction. -/
theorem spectralPencil_of_support {r : ℕ} {Y H : Matrix p p ℂ}
    (U : Matrix p (Fin r) ℂ) (D K : Matrix (Fin r) (Fin r) ℂ)
    (hU : Uᴴ*U = 1) (hD : D.PosDef) (hY : frameMap U D = Y)
    (hK : frameMap U K = H) (hh : H.IsHermitian) :
    Nonempty (SpectralPencil Y H r) := by
  classical
  obtain ⟨R,hR⟩ := hD.posDef_sqrt.isUnit
  let A : Matrix (Fin r) (Fin r) ℂ := R
  let F : Matrix (Fin r) (Fin r) ℂ := ↑R⁻¹
  have hfac : frameMap A 1 = D := by
    change (↑R : Matrix _ _ ℂ) * 1 * (↑R : Matrix _ _ ℂ)ᴴ = D
    rw [hR,Matrix.mul_one,hD.posDef_sqrt.isHermitian.eq,CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg]
  have hAF : A*F=1 := Units.mul_inv R
  have hhK : K.IsHermitian := by
    apply frameMap_injective U hU
    rw [← frame_adjoint,hK,hh.eq]
  let T := frameMap F K
  have hhT : T.IsHermitian := by change (frameMap F K)ᴴ = frameMap F K; rw [frame_adjoint,hhK.eq]
  let V : Matrix (Fin r) (Fin r) ℂ := hhT.eigenvectorUnitary
  have hV : V*Vᴴ=1 := mem_unitaryGroup_iff.mp hhT.eigenvectorUnitary.property
  have hVe : frameMap V (diagonal (fun j => (hhT.eigenvalues j : ℂ))) = T := hhT.spectral_theorem.symm
  refine ⟨⟨U*A*V,hhT.eigenvalues,?_,?_⟩⟩
  · have he : frameMap V 1 = 1 := by simpa [frameMap] using hV
    rw [frame_comp,frame_comp,he,hfac,hY]
  · rw [frame_comp,frame_comp,hVe]
    change frameMap U (frameMap A (frameMap F K)) = H
    rw [← frame_comp A F K,hAF]
    simpa [frameMap] using hK

namespace SpectralPencil
variable {r : ℕ} {Y H : Matrix p p ℂ}

theorem affine (P : SpectralPencil Y H r) (t : ℝ) :
    frameMap P.columns (diagonal (fun i => ((1+t*P.values i : ℝ) : ℂ))) =
      Y + (t : ℂ) • H := by
  have hd : diagonal (fun i => ((1+t*P.values i : ℝ) : ℂ)) =
      1 + (t : ℂ) • diagonal (fun i => (P.values i : ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [hij]
  rw [hd,map_add,map_smul,P.base,P.direction]

theorem psd (P : SpectralPencil Y H r) (t : ℝ) (ht : ∀ i, 0 ≤ 1+t*P.values i) :
    (Y + (t : ℂ) • H).PosSemidef := by
  rw [← P.affine]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  exact posSemidef_diagonal_iff.mpr (fun i => by exact_mod_cast ht i)

theorem rank_le_diagonal (P : SpectralPencil Y H r) (t : ℝ) :
    (Y + (t : ℂ) • H).rank ≤ (diagonal (fun i => ((1+t*P.values i : ℝ) : ℂ))).rank := by
  rw [← P.affine]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem rank_le (P : SpectralPencil Y H r) (t : ℝ) :
    (Y + (t : ℂ) • H).rank ≤ r := by
  apply (P.rank_le_diagonal t).trans
  simpa using (Matrix.rank_le_card_width (diagonal (fun i => ((1+t*P.values i : ℝ) : ℂ))))

theorem rank_lt (P : SpectralPencil Y H r) (t : ℝ) (i : Fin r) (hi : 1+t*P.values i = 0) :
    (Y + (t : ℂ) • H).rank < r := by
  classical
  apply lt_of_le_of_lt (P.rank_le_diagonal t)
  rw [Matrix.rank_diagonal]
  have h : ¬ (((1+t*P.values i : ℝ) : ℂ) ≠ 0) := by simp [hi]
  simpa only [Fintype.card_fin] using Fintype.card_subtype_lt (p := fun k => ((1+t*P.values k : ℝ) : ℂ) ≠ 0) h

theorem both_signs (P : SpectralPencil Y H r) (hn : H ≠ 0) (htr : H.trace = 0) :
    (∃ i, P.values i < 0) ∧ (∃ j, 0 < P.values j) := by
  constructor
  · by_contra! h
    have hps : (diagonal (fun i => (P.values i : ℂ))).PosSemidef :=
      posSemidef_diagonal_iff.mpr (fun i => by exact_mod_cast h i)
    have hf := hps.mul_mul_conjTranspose_same P.columns
    change (frameMap P.columns _).PosSemidef at hf
    rw [P.direction] at hf
    exact hn (hf.trace_eq_zero_iff.mp htr)
  · by_contra! h
    have hps : (diagonal (fun i => -(P.values i : ℂ))).PosSemidef :=
      posSemidef_diagonal_iff.mpr (fun i => neg_nonneg.mpr (by exact_mod_cast h i))
    have hf := hps.mul_mul_conjTranspose_same P.columns
    change (frameMap P.columns _).PosSemidef at hf
    have he : diagonal (fun i => -(P.values i : ℂ)) = -diagonal (fun i => (P.values i : ℂ)) := by
      rw [← diagonal_neg]
    rw [he,map_neg,P.direction] at hf
    exact hn (neg_eq_zero.mp (hf.trace_eq_zero_iff.mp (by simp [htr])))
end SpectralPencil
end CEPPT