import ComplexEstimation.Weighted.WeightedWhitening
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false
noncomputable section
namespace CEGeneral
open Matrix Filter Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
abbrev Op (n : Type*) := Matrix n n ℂ
local instance : CStarAlgebra (Matrix n n ℂ) where

omit [DecidableEq n] in
private theorem psd_limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Op n} {A : Op n}
    (h : Tendsto f l (𝓝 A)) (hp : ∀ᶠ t in l, (f t).PosSemidef) : A.PosSemidef := by
  constructor
  · exact (isClosed_eq (continuous_id.matrix_conjTranspose : Continuous (fun B : Op n => Bᴴ))
        continuous_id).mem_of_tendsto h (hp.mono fun _ hB => hB.isHermitian.eq)
  · intro x
    have hc : Continuous (fun B : Op n => star x ⬝ᵥ (B *ᵥ x)) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact ge_of_tendsto (hc.continuousAt.tendsto.comp h) (hp.mono fun _ hB => hB.2 x)

/-- Compression to any subspace on which the reference state vanishes.
Right difference quotients are PSD and left difference quotients are NSD. -/
theorem kernel_compression {ρ : ℝ → Op n} {D : Op n} (hd : HasDerivAt ρ D 0)
    (hp : ∀ᶠ t in 𝓝 0, (ρ t).PosSemidef) (B : Op n) (hz : Bᴴ * ρ 0 * B = 0) :
    Bᴴ * D * B = 0 := by
  let f := fun t : ℝ => t⁻¹ • (Bᴴ * ρ t * B)
  have lim {l : Filter ℝ} (h : Tendsto (fun t : ℝ => t⁻¹ • (ρ (0+t) - ρ 0)) l (𝓝 D)) :
      Tendsto f l (𝓝 (Bᴴ * D * B)) := by
    have hh := (tendsto_const_nhds (x := Bᴴ) |>.mul h).mul (tendsto_const_nhds (x := B))
    simpa only [f, zero_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      hz, sub_zero] using hh
  apply le_antisymm
  · apply neg_nonneg.mp
    apply Matrix.PosSemidef.nonneg
    apply psd_limit (lim hd.tendsto_slope_zero_left).neg
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htneg
    have hpos := (ht.conjTranspose_mul_mul_same B).smul (neg_nonneg.mpr (inv_nonpos.mpr (le_of_lt (show t < 0 from htneg))))
    simpa only [f, neg_smul] using hpos
  · apply Matrix.PosSemidef.nonneg
    apply psd_limit (lim hd.tendsto_slope_zero_right)
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htpos
    exact ((ht.conjTranspose_mul_mul_same B).smul (inv_nonneg.mpr (le_of_lt (show 0 < t from htpos))))

private def zeroProj (eig : n → ℝ) : Op n :=
  diagonal (fun i => if eig i = 0 then (1 : ℂ) else 0)

private theorem diag_sld (eig : n → ℝ) (hp : ∀ i, 0 ≤ eig i) (T : Op n) (hT : T.IsHermitian)
    (hz : zeroProj eig * T * zeroProj eig = 0) :
    ∃ K : Op n, K.IsHermitian ∧ (2 : ℝ) • T =
      K * diagonal (fun i => (eig i : ℂ)) + diagonal (fun i => (eig i : ℂ)) * K := by
  let K : Op n := fun i j => 2 * T i j / ((eig i : ℂ) + eig j)
  refine ⟨K, ?_, ?_⟩
  · ext i j
    simp [K, conjTranspose_apply, hT.apply, add_comm]
  · ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_ofNat, Matrix.add_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, K]
    by_cases h : eig i + eig j = 0
    · have hi : eig i = 0 := by linarith [hp i, hp j]
      have hj : eig j = 0 := by linarith [hp i, hp j]
      have hij := congrArg (fun A : Op n => A i j) hz
      simp [zeroProj, Matrix.mul_diagonal, Matrix.diagonal_mul, hi, hj] at hij
      simp [hi, hj, hij]
    · have hn : (eig i : ℂ) + eig j ≠ 0 := by exact_mod_cast h
      field_simp
      ring

/-- Differentiating a locally PSD path automatically gives a Hermitian tangent. -/
theorem tangent_hermitian {ρ : ℝ → Op n} {D : Op n} (hd : HasDerivAt ρ D 0)
    (hp : ∀ᶠ t in 𝓝 0, (ρ t).PosSemidef) : D.IsHermitian := by
  apply (isClosed_eq (continuous_id.matrix_conjTranspose : Continuous (fun A : Op n => Aᴴ))
      continuous_id).mem_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with t ht
  change (t⁻¹ • (ρ (0+t) - ρ 0))ᴴ = _
  simp [ht.isHermitian.eq, hp.self_of_nhds.isHermitian.eq]

/-- Every two-sided differentiable local state path has a full-space SLD at zero. -/
theorem exists_sld {ρ : ℝ → Op n} {D : Op n} (hd : HasDerivAt ρ D 0)
    (hp : ∀ᶠ t in 𝓝 0, (ρ t).PosSemidef) :
    ∃ L : Op n, L.IsHermitian ∧ (2 : ℝ) • D = L * ρ 0 + ρ 0 * L := by
  have hD := tangent_hermitian hd hp
  have hρ := hp.self_of_nhds
  let U : Op n := hρ.isHermitian.eigenvectorUnitary
  let eig := hρ.isHermitian.eigenvalues
  let Λ : Op n := diagonal (fun i => (eig i : ℂ))
  let Q := zeroProj eig
  let T := Uᴴ * D * U
  have hU : Uᴴ * U = 1 := unitary.star_mul_self_of_mem hρ.isHermitian.eigenvectorUnitary.prop
  have hU' : U * Uᴴ = 1 := unitary.mul_star_self_of_mem hρ.isHermitian.eigenvectorUnitary.prop
  have hs : Uᴴ * ρ 0 * U = Λ := hρ.isHermitian.star_mul_self_mul_eq_diagonal
  have hQ : Qᴴ = Q := by classical simp [Q, zeroProj, apply_ite]
  have zero_diag : Q * Λ * Q = 0 := by
    classical
    ext i j
    by_cases he : i = j
    · subst j
      by_cases hi : eig i = 0 <;> simp [Q, Λ, zeroProj, hi]
    · simp [Q, Λ, zeroProj, he]
  have comp (A : Op n) : (U*Q)ᴴ * A * (U*Q) = Q * (Uᴴ * A * U) * Q := by
    rw [Matrix.conjTranspose_mul, hQ]
    simp only [Matrix.mul_assoc]
  have hnull := kernel_compression hd hp (U*Q) (by rw [comp, hs, zero_diag])
  rw [comp] at hnull
  obtain ⟨K,hK,heq⟩ := diag_sld eig hρ.eigenvalues_nonneg T
    (Matrix.isHermitian_conjTranspose_mul_mul U hD) hnull
  have back (A : Op n) : U * (Uᴴ * A * U) * Uᴴ = A := by
    calc
      _ = (U * Uᴴ) * A * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU']; simp
  have mulback (A B : Op n) :
      U * (A * B) * Uᴴ = (U*A*Uᴴ) * (U*B*Uᴴ) := by
    calc
      _ = U * A * (Uᴴ * U) * B * Uᴴ := by rw [hU]; simp [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  refine ⟨U*K*Uᴴ, ?_, ?_⟩
  · simpa using Matrix.isHermitian_conjTranspose_mul_mul Uᴴ hK
  · change (2 : ℝ) • T = K*Λ + Λ*K at heq
    have hΛ : U * Λ * Uᴴ = ρ 0 := hs ▸ back (ρ 0)
    have hh := congrArg (fun A : Op n => U * A * Uᴴ) heq
    simpa only [Matrix.mul_smul, Matrix.smul_mul, T, back, Matrix.mul_add, Matrix.add_mul,
      mulback K Λ, mulback Λ K, hΛ] using hh

/-- Compose the manuscript's two-parameter Fréchet derivative with a coordinate line. -/
theorem exists_sld_coordinate {ρ : (Fin 2 → ℝ) → Op n}
    {der : (Fin 2 → ℝ) →L[ℝ] Op n} (hd : HasFDerivAt ρ der 0)
    (hp : ∀ᶠ x in 𝓝 0, (ρ x).PosSemidef) (b : Fin 2) :
    ∃ L : Op n, L.IsHermitian ∧ (2 : ℝ) • der (Pi.single b 1) = L * ρ 0 + ρ 0 * L := by
  let e : Fin 2 → ℝ := Pi.single b 1
  have hline : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const e
  have hder : HasFDerivAt ρ der ((0 : ℝ) • e) := by simpa using hd
  have hpath := hder.comp_hasDerivAt 0 hline
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, (ρ (t • e)).PosSemidef :=
    hline.continuousAt.tendsto.eventually (by simpa using hp)
  simpa only [Function.comp_apply, zero_smul] using exists_sld hpath hpos

end CEGeneral
