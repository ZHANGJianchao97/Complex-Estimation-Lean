import ComplexEstimation.LowDimensional.CoordinateReduction

noncomputable section
namespace CEPPT
open Matrix ComplexEstimation
open scoped Matrix ComplexOrder MatrixOrder

/-- Diagonalize the leading PSD block, remove a zero coordinate in both auxiliary
components, and carry the finite product decomposition back through the unitary. -/
theorem sep_of_singular_lead {d : ℕ} (lower : ∀ X : Bip d, IsPPT X → IsSEP X)
    (Y : Bip (d+1)) (hp : IsPPT Y) (hs : ¬ IsUnit Y.toBlocks₁₁) : IsSEP Y := by
  classical
  let A := Y.toBlocks₁₁
  have ha : A.PosSemidef := hp.1.submatrix (Sum.inl : Fin (d+1) → Fin (d+1) ⊕ Fin (d+1))
  have hn : ¬ ∀ i, 0 < ha.isHermitian.eigenvalues i :=
    fun h => hs ((ha.isHermitian.posDef_iff_eigenvalues_pos.mpr h).isUnit)
  push_neg at hn
  obtain ⟨i,hi⟩ := hn
  have hz : ha.isHermitian.eigenvalues i = 0 := le_antisymm hi (ha.eigenvalues_nonneg i)
  let U : Matrix (Fin (d+1)) (Fin (d+1)) ℂ := ha.isHermitian.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp ha.isHermitian.eigenvectorUnitary.property
  let Z := embedQuantum Uᴴ Y
  have hA : Z.toBlocks₁₁ = Uᴴ * A * U := by
    change (embedQuantum Uᴴ Y).toBlocks₁₁ = _
    conv => lhs; rw [← fromBlocks_toBlocks Y,embedQuantum_fromBlocks,toBlocks_fromBlocks₁₁,conjTranspose_conjTranspose]
  have hdiag : Uᴴ * A * U = diagonal (RCLike.ofReal ∘ ha.isHermitian.eigenvalues) :=
    ha.isHermitian.star_mul_self_mul_eq_diagonal
  have hzero : Z (.inl i) (.inl i) = 0 := by
    change Z.toBlocks₁₁ i i = 0
    rw [hA,hdiag]
    simp [hz]
  have h := sep_of_zero_lead_coordinate lower Z (embedQuantum_ppt _ hp) i hzero
  have hback := sep_quantum_embedding U h
  change IsSEP (embedQuantum U (embedQuantum Uᴴ Y)) at hback
  simpa [embedQuantum_compression,hU,auxiliaryLift,fromBlocks_one] using hback

theorem two_by_two_ppt_to_sep (Y : Bip 2) (hp : IsPPT Y) : IsSEP Y :=
  two_by_two_of_singular_terminal (fun Z hz hs =>
    sep_of_singular_lead (d := 1) (fun X h => sep_dim_one_of_psd X h.1) Z hz.1 hs) Y hp

theorem two_by_three_ppt_to_sep (Y : Bip 3) (hp : IsPPT Y) : IsSEP Y :=
  two_by_three_of_singular_terminal (fun Z hz hs =>
    sep_of_singular_lead (d := 2) two_by_two_ppt_to_sep Z hz.1 hs) Y hp

theorem ppt_iff_sep_two_by_two (Y : Bip 2) : IsPPT Y ↔ IsSEP Y :=
  ⟨two_by_two_ppt_to_sep Y,sep_implies_ppt⟩

theorem ppt_iff_sep_two_by_three (Y : Bip 3) : IsPPT Y ↔ IsSEP Y :=
  ⟨two_by_three_ppt_to_sep Y,sep_implies_ppt⟩

/-- The original CE proposition, on unnormalized matrices and including d=0. -/
theorem low_dim_ppt_to_sep : LowDimPPTToSEP := by
  intro d hd Y hp
  have dd : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
  rcases dd with rfl | rfl | rfl | rfl
  · exact CEPPTAudit.sep_dim_zero Y
  · exact sep_dim_one_of_psd Y hp.1
  · exact two_by_two_ppt_to_sep Y hp
  · exact two_by_three_ppt_to_sep Y hp
end CEPPT