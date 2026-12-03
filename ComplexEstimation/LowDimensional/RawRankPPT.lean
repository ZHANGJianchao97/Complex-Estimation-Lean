import ComplexEstimation.LowDimensional.NormalCompression
import ComplexEstimation.LinearAlgebra.PSDOuter
import ComplexEstimation.LinearAlgebra.SchurRank

noncomputable section
namespace CEPPT
open Matrix ComplexEstimation
open scoped Matrix ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

def normalizedBlock (B C : M) := fromBlocks (1 : M) Bᴴ B C

theorem normalized_defect_psd (B C : M) (hp : IsPPT (normalizedBlock B C)) :
    (C-B*Bᴴ).PosSemidef ∧ (C-Bᴴ*B).PosSemidef := by
  have h : IsPPT (moment Bᴴ C) := by simpa [moment,normalizedBlock] using hp
  simpa only [conjTranspose_conjTranspose] using (normalizedPPT_iff Bᴴ C).mp h

theorem normalized_ranks (B C : M) :
    (normalizedBlock B C).rank = Fintype.card n + (C-B*Bᴴ).rank ∧
    (partialTranspose (normalizedBlock B C)).rank = Fintype.card n + (C-Bᴴ*B).rank := by
  refine ⟨schur_rank B C,?_⟩
  simpa only [normalizedBlock, partialTranspose_fromBlocks, conjTranspose_conjTranspose] using
    schur_rank Bᴴ C

theorem zero_of_rank_zero (D : M) (hd : D.rank = 0) : D = 0 := by
  have he : D.mulVecLin = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hd)
  apply Matrix.toLin'.injective
  simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_zero] using he

/-- A single rank at its lower bound forces both defects to vanish. -/
theorem both_defects_zero_of_small_rank (B C : M) (hp : IsPPT (normalizedBlock B C))
    (hs : (normalizedBlock B C).rank ≤ Fintype.card n ∨
      (partialTranspose (normalizedBlock B C)).rank ≤ Fintype.card n) :
    C-B*Bᴴ = 0 ∧ C-Bᴴ*B = 0 := by
  obtain ⟨hL,hR⟩ := normalized_defect_psd B C hp
  obtain ⟨rL,rR⟩ := normalized_ranks B C
  have ht : (C-B*Bᴴ).trace = (C-Bᴴ*B).trace := by rw [trace_sub, trace_sub, trace_mul_comm B]
  rcases hs with h | h
  · have hz := zero_of_rank_zero (C-B*Bᴴ) (by omega)
    exact ⟨hz,hR.trace_eq_zero_iff.mp (by rw [← ht,hz,trace_zero])⟩
  · have hz := zero_of_rank_zero (C-Bᴴ*B) (by omega)
    exact ⟨hL.trace_eq_zero_iff.mp (by rw [ht,hz,trace_zero]),hz⟩

theorem both_ranks_eq_of_small_rank (B C : M) (hp : IsPPT (normalizedBlock B C))
    (hs : (normalizedBlock B C).rank ≤ Fintype.card n ∨
      (partialTranspose (normalizedBlock B C)).rank ≤ Fintype.card n) :
    (normalizedBlock B C).rank = Fintype.card n ∧
    (partialTranspose (normalizedBlock B C)).rank = Fintype.card n := by
  obtain ⟨h,h'⟩ := both_defects_zero_of_small_rank B C hp hs
  simpa only [h,h',Matrix.rank_zero,Nat.add_zero] using normalized_ranks B C

/-- In every quantum dimension, a rank at most the dimension gives a finite CE product sum. -/
theorem normalized_ppt_small_rank_sep (B C : M) (hp : IsPPT (normalizedBlock B C))
    (hs : (normalizedBlock B C).rank ≤ Fintype.card n ∨
      (partialTranspose (normalizedBlock B C)).rank ≤ Fintype.card n) :
    IsSEP (normalizedBlock B C) := by
  obtain ⟨h,h'⟩ := both_defects_zero_of_small_rank B C hp hs
  have hc : C = B*Bᴴ := sub_eq_zero.mp h
  have hn : Bᴴ*B = B*Bᴴ := (sub_eq_zero.mp h').symm.trans hc
  have hh := normal_compression_sep B hn (Function.Embedding.refl n)
  simpa [normalizedBlock,moment,hc] using hh

/-- Raw normalized PPT suffices when both 6-by-6 ranks are at most four. -/
theorem normalized_ppt_rank_four_sep (B C : Mat3) (hp : IsPPT (normalizedBlock B C))
    (hr : (normalizedBlock B C).rank ≤ 4)
    (hs : (partialTranspose (normalizedBlock B C)).rank ≤ 4) :
    IsSEP (normalizedBlock B C) := by
  obtain ⟨hp₁,hp₂⟩ := normalized_defect_psd B C hp
  obtain ⟨hr₁,hr₂⟩ := normalized_ranks B C
  simp only [Fintype.card_fin] at hr₁ hr₂
  obtain ⟨x,hx⟩ := psd_rank_le_one_outer _ hp₁ (by omega)
  obtain ⟨y,hy⟩ := psd_rank_le_one_outer _ hp₂ (by omega)
  exact normalized_defects_sep B C x y hx hy

end CEPPT