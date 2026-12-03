import ComplexEstimation.LowDimensional.RawRankPPT
import ComplexEstimation.Blocks.QuantumCompression

noncomputable section
namespace CEPPT
open Matrix ComplexEstimation
open scoped Matrix ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
local notation "H" => Matrix (n ⊕ n) (n ⊕ n) ℂ

omit [DecidableEq n] in
theorem quantum_filter_comp (J K : M) (Y : H) :
    embedQuantum J (embedQuantum K Y) = embedQuantum (J*K) Y := by
  have h : rectangularLift (J*K) = rectangularLift J * rectangularLift K := by
    simp [rectangularLift,fromBlocks_multiply]
  simp only [embedQuantum,h,conjTranspose_mul,Matrix.mul_assoc]

theorem quantum_filter_inverse (W : Mˣ) (Y : H) :
    embedQuantum (↑W⁻¹ : M) (embedQuantum (↑W : M) Y) = Y := by
  rw [quantum_filter_comp, Units.inv_mul]
  simp [embedQuantum,rectangularLift,fromBlocks_one]

theorem quantum_filter_sep_iff (W : Mˣ) (Y : H) :
    IsSEP (embedQuantum (↑W : M) Y) ↔ IsSEP Y := by
  refine ⟨fun h => ?_,sep_quantum_embedding _⟩
  simpa only [quantum_filter_inverse] using sep_quantum_embedding (↑W⁻¹ : M) h

theorem quantum_filter_ppt_iff (W : Mˣ) (Y : H) :
    IsPPT (embedQuantum (↑W : M) Y) ↔ IsPPT Y := by
  refine ⟨fun h => ?_,embedQuantum_ppt _⟩
  simpa only [quantum_filter_inverse] using embedQuantum_ppt (↑W⁻¹ : M) h

theorem quantum_filter_rank (W : Mˣ) (Y : H) :
    (embedQuantum (↑W : M) Y).rank = Y.rank := by
  have le (J : M) (X : H) : (embedQuantum J X).rank ≤ X.rank :=
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  refine le_antisymm (le _ _) ?_
  simpa only [quantum_filter_inverse] using le (↑W⁻¹ : M) (embedQuantum (↑W : M) Y)

theorem quantum_filter_pt_rank (W : Mˣ) (Y : H) :
    (partialTranspose (embedQuantum (↑W : M) Y)).rank = (partialTranspose Y).rank := by
  rw [embedQuantum_partialTranspose,quantum_filter_rank]

/-- The inverse of the positive square root of the leading block is a quantum-side whitening filter. -/
theorem exists_quantum_whitening (Y : H) (hp : IsPPT Y) (hi : IsUnit Y.toBlocks₁₁) :
    ∃ (W : Mˣ) (B C : M), embedQuantum (↑W : M) Y = normalizedBlock B C := by
  let A := Y.toBlocks₁₁
  have hA : A.PosSemidef := hp.1.submatrix (Sum.inl : n → n ⊕ n)
  obtain ⟨R,hR⟩ := (hA.posDef_iff_isUnit.mpr hi).posDef_sqrt.isUnit
  have hfac : A = (↑R : M) * (↑R : M)ᴴ := by
    rw [hR, (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  let W := R⁻¹
  have hiR : (↑W : M) * (↑R : M) = 1 := Units.inv_mul R
  have hlead : (↑W : M) * A * (↑W : M)ᴴ = 1 := by
    calc
      _ = ((↑W : M) * (↑R : M)) * ((↑W : M) * (↑R : M))ᴴ := by
        rw [hfac,conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hiR]; simp
  let Z := embedQuantum (↑W : M) Y
  have hc : Z.toBlocks₁₁ = 1 := by
    change (embedQuantum (↑W : M) Y).toBlocks₁₁ = 1
    conv => lhs; rw [← fromBlocks_toBlocks Y, embedQuantum_fromBlocks, toBlocks_fromBlocks₁₁]
    exact hlead
  have ha : Z.toBlocks₂₁ᴴ = Z.toBlocks₁₂ :=
    congrArg Matrix.toBlocks₁₂ (embedQuantum_ppt (↑W : M) hp).1.isHermitian.eq
  refine ⟨W,Z.toBlocks₂₁,Z.toBlocks₂₂,?_⟩
  change Z = fromBlocks 1 Z.toBlocks₂₁ᴴ Z.toBlocks₂₁ Z.toBlocks₂₂
  rw [ha, ← hc, fromBlocks_toBlocks]

/-- Both small ranks give separability, assuming only PPT and an invertible leading block. -/
theorem ppt_rank_four_sep_of_unit_lead (Y : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ)
    (hp : IsPPT Y) (hi : IsUnit Y.toBlocks₁₁) (hr : Y.rank ≤ 4)
    (hs : (partialTranspose Y).rank ≤ 4) : IsSEP Y := by
  obtain ⟨W,B,C,he⟩ := exists_quantum_whitening Y hp hi
  apply (quantum_filter_sep_iff W Y).mp
  rw [he]
  apply normalized_ppt_rank_four_sep
  · rw [← he]; exact embedQuantum_ppt _ hp
  · rw [← he,quantum_filter_rank]; exact hr
  · rw [← he,quantum_filter_pt_rank]; exact hs

/-- After whitening, a single small rank forces both original ranks to equal the quantum dimension. -/
theorem both_ranks_eq_of_unit_lead_small_rank (Y : H) (hp : IsPPT Y) (hi : IsUnit Y.toBlocks₁₁)
    (hs : Y.rank ≤ Fintype.card n ∨ (partialTranspose Y).rank ≤ Fintype.card n) :
    Y.rank = Fintype.card n ∧ (partialTranspose Y).rank = Fintype.card n := by
  obtain ⟨W,B,C,he⟩ := exists_quantum_whitening Y hp hi
  have hp' : IsPPT (normalizedBlock B C) := he ▸ embedQuantum_ppt _ hp
  have h₁ : (normalizedBlock B C).rank = Y.rank := he ▸ quantum_filter_rank W Y
  have h₂ : (partialTranspose (normalizedBlock B C)).rank = (partialTranspose Y).rank :=
    he ▸ quantum_filter_pt_rank W Y
  rw [← h₁, ← h₂] at hs ⊢
  exact both_ranks_eq_of_small_rank B C hp' hs

theorem ppt_small_rank_sep_of_unit_lead (Y : H) (hp : IsPPT Y) (hi : IsUnit Y.toBlocks₁₁)
    (hs : Y.rank ≤ Fintype.card n ∨ (partialTranspose Y).rank ≤ Fintype.card n) :
    IsSEP Y := by
  obtain ⟨W,B,C,he⟩ := exists_quantum_whitening Y hp hi
  apply (quantum_filter_sep_iff W Y).mp
  rw [he]
  apply normalized_ppt_small_rank_sep
  · rw [← he]; exact embedQuantum_ppt _ hp
  · simpa only [← he,quantum_filter_rank,quantum_filter_pt_rank] using hs

/-- The numerical terminal cases of the proposed support-dimension descent in dimension three. -/
theorem ppt_face_bound_sep_of_unit_lead (Y : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ)
    (hp : IsPPT Y) (hi : IsUnit Y.toBlocks₁₁) (hb : Y.rank^2 + (partialTranspose Y).rank^2 ≤ 37) :
    IsSEP Y := by
  by_cases h : Y.rank ≤ 3 ∨ (partialTranspose Y).rank ≤ 3
  · exact ppt_small_rank_sep_of_unit_lead Y hp hi (by simpa using h)
  push_neg at h
  have out (a b : ℕ) (ha : 4 ≤ a) (hb : 5 ≤ b) : 37 < a^2 + b^2 := by
    nlinarith only [Nat.mul_le_mul ha ha,Nat.mul_le_mul hb hb]
  apply ppt_rank_four_sep_of_unit_lead Y hp hi
  · by_contra! hh
    have e := out _ _ h.2 hh
    omega
  · by_contra! hh
    exact (out _ _ h.1 hh).not_ge hb

end CEPPT