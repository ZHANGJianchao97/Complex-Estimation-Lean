import ComplexEstimation.Cones.SEPCone
import ComplexEstimation.LinearAlgebra.NormalSpectrum
import ComplexEstimation.LinearAlgebra.NormalCompletion

noncomputable section
namespace CEPPT
open Matrix ComplexEstimation
open scoped Matrix ComplexConjugate ComplexOrder

theorem fin_compression_sep {n : Type*} [Fintype n] [DecidableEq n]
    (d : ℕ) (W : Matrix (Fin d) (Fin d) ℂ) (hn : Wᴴ*W = W*Wᴴ) (f : n ↪ Fin d) :
    IsSEP (moment (Wᴴ.submatrix f f) ((W*Wᴴ).submatrix f f)) := by
  obtain ⟨U,c,hU,hU',hWU⟩ := normal_eigenbasis d W hn
  let q (k : Fin d) : n → ℂ := fun i => U (f i) k
  let Q (k : Fin d) := vecMulVec (q k) (star (q k))
  have hQ (k) : (Q k).PosSemidef := posSemidef_vecMulVec_self_star _
  have hw (t : Fin d → ℂ) : (∑ k, t k • Q k) =
      (U * diagonal t * Uᴴ).submatrix f f := by
    ext i j
    have entry : (U * diagonal t * Uᴴ) (f i) (f j) =
        ∑ k, U (f i) k * t k * star (U (f j) k) := by
      rw [Matrix.mul_apply]
      simp only [mul_diagonal, conjTranspose_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Q, vecMulVec_apply,
      Pi.star_apply, q, submatrix_apply, entry]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hI : ∑ k, Q k = 1 := by
    simpa [hU', submatrix_one_embedding] using hw (fun _ => 1)
  have he : U * diagonal c * Uᴴ = W := by rw [← hWU, Matrix.mul_assoc, hU', Matrix.mul_one]
  have ha : U * diagonal (star c) * Uᴴ = Wᴴ := by
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using congrArg Matrix.conjTranspose he
  have hs : U * diagonal (fun i => c i * star (c i)) * Uᴴ = W * Wᴴ := by
    calc
      _ = U * (diagonal c * diagonal (star c)) * Uᴴ := by rw [diagonal_mul_diagonal]; rfl
      _ = U * diagonal c * (Uᴴ * U) * diagonal (star c) * Uᴴ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U (diagonal c)]
      _ = (U * diagonal c * Uᴴ) * (U * diagonal (star c) * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [he, ha]
  have hf : physicalFirstMoment (star c) Q = Wᴴ.submatrix f f := (hw _).trans (congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.submatrix f f) ha)
  have hb : physicalSecondMoment (star c) Q = (W*Wᴴ).submatrix f f := by
    simpa only [physicalSecondMoment, Pi.star_apply, star_star] using
      (hw _).trans (congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.submatrix f f) hs)
  rw [← hf, ← hb]
  exact physical_moment_isSEP (star c) Q hQ hI

/-- Compression of the first and second moments of an arbitrary finite normal matrix has a CE product sum. -/
theorem normal_compression_sep {n s : Type*} [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s]
    (N : Matrix s s ℂ) (hn : Nᴴ*N = N*Nᴴ) (f : n ↪ s) :
    IsSEP (moment (Nᴴ.submatrix f f) ((N*Nᴴ).submatrix f f)) := by
  let e := Fintype.equivFin s
  let W := N.submatrix e.symm e.symm
  have hw : Wᴴ*W = W*Wᴴ := by
    simpa only [W,conjTranspose_submatrix,submatrix_mul_equiv] using
      congrArg (fun M : Matrix s s ℂ => M.submatrix e.symm e.symm) hn
  have hh := fin_compression_sep _ W hw (f.trans e.toEmbedding)
  have hf : e.symm ∘ (e ∘ f) = f := funext (fun i => e.symm_apply_apply (f i))
  simpa only [W,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_submatrix,
    Function.Embedding.coe_trans, Equiv.coe_toEmbedding, Function.comp_assoc,
    hf] using hh

theorem sep_add_product {n : Type*} [Fintype n] [DecidableEq n]
    {Y : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hY : IsSEP Y)
    (P : Matrix (Fin 2) (Fin 2) ℂ) (Q : Matrix n n ℂ) (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    IsSEP (tensorBlock P Q + Y) := by
  obtain ⟨r,A,M,ha,hy⟩ := hY
  refine ⟨r+1, Fin.cases P A, Fin.cases Q M, ?_, ?_⟩
  · intro k
    refine Fin.cases ⟨hp,hq⟩ (fun i => ha i) k
  · rw [Fin.sum_univ_succ, hy]
    rfl

/-- Includes independent, dependent and vanishing prescribed defects. -/
theorem normalized_defects_sep (B C : Mat3) (x y : Vec3)
    (h₁ : C - B * Bᴴ = outer x) (h₂ : C - Bᴴ * B = outer y) :
    IsSEP (fromBlocks (1 : Mat3) Bᴴ B C) := by
  classical
  by_cases hxy : LinearIndependent ℂ ![x,y]
  · obtain ⟨ν,z,_,hn,hB,_,hC⟩ := prescribed_normal_completion B C x y h₁ h₂ hxy
    let N := completion B x y ν z
    let f : Fin 3 ↪ Ext := ⟨Sum.inl, Sum.inl_injective⟩
    have hh := normal_compression_sep N hn f
    change IsSEP (moment (N.toBlocks₁₁)ᴴ ((N*Nᴴ).toBlocks₁₁)) at hh
    simpa only [hB, hC, moment, conjTranspose_conjTranspose, N] using hh
  · obtain ⟨_,hn⟩ := dependent_defects B C x y h₁ h₂ hxy
    have hh := normal_compression_sep B hn (Function.Embedding.refl _)
    have hb : IsSEP (fromBlocks (1 : Mat3) Bᴴ B (B*Bᴴ)) := by
      simpa [moment] using hh
    let p : Fin 2 → ℂ := ![0,1]
    let P := vecMulVec p (star p)
    have h := sep_add_product hb P (outer x) (posSemidef_vecMulVec_self_star _) (posSemidef_self_mul_conjTranspose _)
    have hc : outer x + B*Bᴴ = C := by rw [← h₁]; abel
    have he : tensorBlock P (outer x) + fromBlocks (1 : Mat3) Bᴴ B (B*Bᴴ) =
        fromBlocks (1 : Mat3) Bᴴ B C := by
      rw [tensorBlock, fromBlocks_add]
      simp [P,p,hc]
    rwa [he] at h
end CEPPT