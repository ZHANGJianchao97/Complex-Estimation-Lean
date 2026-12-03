import ComplexEstimation.Approximation.OutcomeInfimum

set_option autoImplicit false
noncomputable section
namespace CEProjection
open Matrix ComplexEstimation CEWeighted CEGeneral CEApprox Filter Topology Set
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- In an orthonormal basis of its range, a Hermitian idempotent is JJ†.
The column index has exactly the matrix rank, including rank zero. -/
theorem range_isometry (P : CEGeneral.Op n) (hH : P.IsHermitian) (hP : P * P = P) :
    ∃ J : Matrix n (Fin P.rank) ℂ, Jᴴ * J = 1 ∧ J * Jᴴ = P := by
  classical
  let a := EuclideanSpace.basisFun n ℂ
  let T := Matrix.toLin a.toBasis a.toBasis P
  let S := LinearMap.range T
  have hdim : P.rank = Module.finrank ℂ S := P.rank_eq_finrank_range_toLin a.toBasis a.toBasis
  let b := (stdOrthonormalBasis ℂ S).reindex (finCongr hdim.symm)
  let J := LinearMap.toMatrix b.toBasis a.toBasis S.subtype
  let K := LinearMap.toMatrix a.toBasis b.toBasis T.rangeRestrict
  have hj (i j) : J i j = ((b j : S).val i) := by
    simp [J,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply,a]
  have isom : Jᴴ * J = 1 := by
    ext i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,hj,Matrix.one_apply,
      Submodule.coe_inner,PiLp.inner_apply, RCLike.inner_apply', RCLike.star_def] using h
  have factor : J * K = P := by
    rw [show J * K = _ from (LinearMap.toMatrix_comp a.toBasis b.toBasis a.toBasis S.subtype T.rangeRestrict).symm]
    exact LinearMap.toMatrix_toLin a.toBasis a.toBasis P
  have hcomp : T.comp S.subtype = S.subtype := by
    apply LinearMap.ext
    rintro ⟨x,y,hy⟩
    change T x = x
    rw [←hy]
    exact (Matrix.toLin_mul_apply a.toBasis a.toBasis a.toBasis P P y).symm.trans
      (congrArg (fun A => Matrix.toLin a.toBasis a.toBasis A y) hP)
  have fixed : P * J = J := by
    calc
      P * J = LinearMap.toMatrix a.toBasis a.toBasis T * J := by rw [LinearMap.toMatrix_toLin]
      _ = LinearMap.toMatrix b.toBasis a.toBasis (T.comp S.subtype) :=
        (LinearMap.toMatrix_comp b.toBasis a.toBasis a.toBasis _ _).symm
      _ = J := by rw [hcomp]
  have adj : Jᴴ * P = Jᴴ := by simpa only [Matrix.conjTranspose_mul,hH.eq] using congrArg Matrix.conjTranspose fixed
  refine ⟨J,isom,?_⟩
  calc
    J * Jᴴ = J * (Jᴴ * P) := by rw [adj]
    _ = J * (Jᴴ * (J * K)) := congrArg (fun A : CEGeneral.Op n => J * (Jᴴ * A)) factor.symm
    _ = J * ((Jᴴ * J) * K) := by rw [Matrix.mul_assoc Jᴴ]
    _ = P := by rw [isom,Matrix.one_mul,factor]

/-- Orthogonal range bases give the whole R40 partition without choices in the input.
Zero projections contribute a matrix with zero columns. -/
theorem partition_isometries {κ : Type*} [Fintype κ] (P : κ → CEGeneral.Op n)
    (hH : ∀ s, (P s).IsHermitian) (hP : ∀ s, P s * P s = P s)
    (horth : ∀ s t, s ≠ t → P s * P t = 0) (hsum : ∑ s, P s = 1) :
    ∃ J : (s : κ) → Matrix n (Fin (P s).rank) ℂ,
      (∀ s, (J s)ᴴ * J s = 1) ∧ (∀ s, J s * (J s)ᴴ = P s) ∧
      (∀ s t, s ≠ t → (J s)ᴴ * J t = 0) ∧ (∑ s, J s * (J s)ᴴ = 1) := by
  choose J hJ hJJ using fun s => range_isometry (P s) (hH s) (hP s)
  have fixed (s) : P s * J s = J s := by
    calc
      P s * J s = (J s * (J s)ᴴ) * J s := congrArg (· * J s) (hJJ s).symm
      _ = J s := by rw [Matrix.mul_assoc,hJ,Matrix.mul_one]
  have adj (s) : (J s)ᴴ * P s = (J s)ᴴ := by
    simpa only [Matrix.conjTranspose_mul,(hH s).eq] using congrArg Matrix.conjTranspose (fixed s)
  refine ⟨J,hJ,hJJ,?_,by simpa only [hJJ] using hsum⟩
  intro s t hst
  calc
    (J s)ᴴ * J t = ((J s)ᴴ * P s) * (P t * J t) := by rw [adj,fixed]
    _ = (J s)ᴴ * ((P s * P t) * J t) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [horth s t hst, Matrix.zero_mul, Matrix.mul_zero]

end CEProjection
