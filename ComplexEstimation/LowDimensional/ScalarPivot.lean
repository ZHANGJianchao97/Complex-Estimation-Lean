import ComplexEstimation.LowDimensional.RankDescent

noncomputable section
namespace CEPPT
open Matrix ComplexEstimation
open scoped Matrix ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

omit [Fintype n] in
theorem coord_star (i : n) : star (Pi.single i 1 : n → ℂ) = Pi.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [Pi.single_apply,h]

theorem psd_column_at_zero (Z : M) (hp : Z.PosSemidef) (i : n) (h : Z i i = 0) :
    Z.col i = 0 := by
  rw [← mulVec_single_one]
  apply (hp.dotProduct_mulVec_zero_iff _).mp
  simp [coord_star,single_dotProduct,h]

theorem pivot_nonneg (Z : M) (hp : Z.PosSemidef) (i : n) : 0 ≤ Z i i := by
  simpa only [coord_star,mulVec_single_one,single_dotProduct,one_mul,col_apply] using
    hp.2 (Pi.single i 1)

def pivotTerm (Z : M) (i : n) := (Z i i)⁻¹ • vecMulVec (Z.col i) (Z.row i)

theorem pivot_column (Z : M) (hp : Z.PosSemidef) (i : n) : (Z-pivotTerm Z i).col i = 0 := by
  by_cases h : Z i i = 0
  · simpa [pivotTerm,h] using psd_column_at_zero Z hp i h
  · ext j
    change Z j i - (Z i i)⁻¹ * (Z j i * Z i i) = 0
    field_simp [h]
    simp

/-- Scalar Schur subtraction as a congruence, with the zero pivot covered by inverse zero. -/
theorem pivot_residual_psd (Z : M) (hp : Z.PosSemidef) (i : n) : (Z-pivotTerm Z i).PosSemidef := by
  let W := Z-pivotTerm Z i
  let L := (1 : M) - (Z i i)⁻¹ • vecMulVec (Z.col i) (Pi.single i (1 : ℂ))
  have he : L*Z = W := by
    simp only [L,W,pivotTerm,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,vecMulVec_mul,single_one_vecMul]
  have hz : W *ᵥ Pi.single i 1 = 0 := by rw [mulVec_single_one]; exact pivot_column Z hp i
  have he' : W*Lᴴ = W := by
    simp [L,conjTranspose_sub,conjTranspose_smul,conjTranspose_vecMulVec,coord_star,
      Matrix.mul_sub,mul_vecMulVec,hz]
  have h := hp.mul_mul_conjTranspose_same L
  rwa [he,he'] at h

omit [Fintype n] [DecidableEq n] in
theorem row_eq_star_col (Z : M) (hh : Z.IsHermitian) (i : n) : Z.row i = star (Z.col i) := by
  ext j
  exact (congrFun (congrFun hh.eq i) j).symm

end CEPPT