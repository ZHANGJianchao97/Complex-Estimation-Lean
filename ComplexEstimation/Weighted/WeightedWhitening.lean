import ComplexEstimation.Blocks.FiniteBlockEquality
import Mathlib.Tactic.Module

set_option autoImplicit false
noncomputable section

namespace CEWeighted
open Matrix ComplexEstimation
open scoped Matrix ComplexOrder MatrixOrder
abbrev Weight := Matrix (Fin 2) (Fin 2) ℝ
variable {n : Type*} [Fintype n] [DecidableEq n]
abbrev Op (n : Type*) := Matrix n n ℂ

/-- The positive square root supplies an invertible real Gram factor. -/
theorem weight_factorization {W : Weight} (hW : W.PosDef) :
    ∃ G : Weight, Gᵀ * G = W ∧ G.det ≠ 0 := by
  let G := CFC.sqrt W
  have hG : G.PosDef := hW.posDef_sqrt
  have ht : Gᵀ = G := by simpa using hG.isHermitian.eq
  refine ⟨G, ?_, ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit).ne_zero⟩
  rw [ht]
  exact CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg

theorem sqrt_det_gram (G : Weight) : Real.sqrt (Gᵀ * G).det = |G.det| := by
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]

/-- Row action on a pair in any real module, including operator-valued moments. -/
def mix {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (A : Weight) (x : Fin 2 → V) (j : Fin 2) : V :=
  A j 0 • x 0 + A j 1 • x 1

theorem mix_mul {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (A B : Weight) (x : Fin 2 → V) : mix A (mix B x) = mix (A * B) x := by
  funext j
  simp only [mix, Matrix.mul_apply, Fin.sum_univ_two, add_smul, smul_add, smul_smul]
  module

@[simp] theorem mix_one {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (x : Fin 2 → V) : mix 1 x = x := by
  funext j
  fin_cases j <;> simp [mix, Matrix.one_apply]

omit [Fintype n] [DecidableEq n] in
theorem mix_hermitian (A : Weight) (X : Fin 2 → Op n) (hX : ∀ i, (X i).IsHermitian)
    (j : Fin 2) : (mix A X j).IsHermitian := by
  change (mix A X j)ᴴ = mix A X j
  simp [mix, (hX 0).eq, (hX 1).eq]

theorem mix_commute (A : Weight) (X : Fin 2 → Op n) (P : Op n)
    (h : ∀ j, Commute (X j) P) (j : Fin 2) : Commute (mix A X j) P := by
  change mix A X j * P = P * mix A X j
  simp [mix, Matrix.add_mul, Matrix.mul_add, (h 0).eq, (h 1).eq]

theorem commutant_iff (A B : Weight) (hBA : B * A = 1) (X : Fin 2 → Op n) (P : Op n) :
    (∀ j, Commute (mix A X j) P) ↔ ∀ j, Commute (X j) P := by
  constructor
  · intro h
    simpa only [mix_mul, hBA, mix_one] using mix_commute B (mix A X) P h
  · exact mix_commute A X P

def quadratic (W : Weight) (x : Fin 2 → ℝ) : ℝ :=
  ∑ i, ∑ j, W i j * x i * x j

theorem risk_gram (G : Weight) (x : Fin 2 → ℝ) :
    (mix G x 0)^2 + (mix G x 1)^2 = quadratic (Gᵀ * G) x := by
  simp only [mix, quadratic, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, smul_eq_mul]
  ring

def quadraticOperator (W : Weight) (X : Fin 2 → Op n) : Op n :=
  ∑ i, ∑ j, W i j • (X i * X j)

theorem squares_gram (G : Weight) (X : Fin 2 → Op n) :
    secondMoment (mix G X 0) (mix G X 1) = quadraticOperator (Gᵀ * G) X := by
  simp only [secondMoment, quadraticOperator, mix, pow_two, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two]
  module

omit [DecidableEq n] in
theorem commutator_det (G : Weight) (X : Fin 2 → Op n) :
    mix G X 0 * mix G X 1 - mix G X 1 * mix G X 0 =
      G.det • (X 0 * X 1 - X 1 * X 0) := by
  simp only [mix, Matrix.det_fin_two, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul]
  module


/-- CE's six real trace equations on a pair indexed by Fin 2. -/
abbrev affine (ρ : Op n) (D X : Fin 2 → Op n) :=
  RealAffine ρ (D 0) (D 1) (X 0) (X 1)

private theorem trace_mix_right (P : Op n) (A : Weight) (X : Fin 2 → Op n) (k : Fin 2) :
    realTrace (P * mix A X k) =
      A k 0 * realTrace (P * X 0) + A k 1 * realTrace (P * X 1) := by
  simp [mix, realTrace, Matrix.mul_add, Matrix.trace_smul, Complex.real_smul]

private theorem trace_mix_left (P : Op n) (A : Weight) (D : Fin 2 → Op n) (j : Fin 2) :
    realTrace (mix A D j * P) =
      A j 0 * realTrace (D 0 * P) + A j 1 * realTrace (D 1 * P) := by
  simp [mix, realTrace, Matrix.add_mul, Matrix.trace_smul, Complex.real_smul]

theorem affine_forward (G H : Weight) (hGH : G * H = 1) (ρ : Op n) (D X : Fin 2 → Op n)
    (ha : affine ρ D X) : affine ρ (mix Hᵀ D) (mix G X) := by
  obtain ⟨c₀, c₁, a, b, c, d⟩ := ha
  have entry (i j : Fin 2) := congrArg (fun A : Weight => A i j) hGH
  simp only [affine, RealAffine, trace_mix_right, trace_mix_left, Matrix.transpose_apply,
    c₀, c₁, a, b, c, d, mul_zero, mul_one, zero_add, add_zero]
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using entry 0 0
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using entry 1 0
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using entry 0 1
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using entry 1 1

theorem affine_iff (G H : Weight) (hGH : G * H = 1) (hHG : H * G = 1)
    (ρ : Op n) (D X : Fin 2 → Op n) :
    affine ρ D X ↔ affine ρ (mix Hᵀ D) (mix G X) := by
  refine ⟨affine_forward G H hGH ρ D X, ?_⟩
  intro h
  have ht : Gᵀ * Hᵀ = 1 := by rw [← Matrix.transpose_mul, hHG, Matrix.transpose_one]
  simpa only [mix_mul, hHG, ht, mix_one] using
    affine_forward H G hHG ρ (mix Hᵀ D) (mix G X) h

theorem matrixTraceNorm_real_smul (r : ℝ) (A : Op n) :
    matrixTraceNorm (r • A) = |r| * matrixTraceNorm A := by
  let S := CFC.sqrt (Aᴴ * A)
  have hS : 0 ≤ S := CFC.sqrt_nonneg _
  have hSS : S * S = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hs : CFC.sqrt ((r • A)ᴴ * (r • A)) = |r| • S := by
    apply CFC.sqrt_unique _ (smul_nonneg (abs_nonneg r) hS)
    have hc : |r| * |r| = r * r := by nlinarith [sq_abs r]
    simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hSS, hc]
  unfold matrixTraceNorm
  rw [hs]
  simp [S, realTrace, Matrix.trace_smul, Complex.real_smul]

def weightedNagaokaObjective (W : Weight) (ρ : Op n) (X : Fin 2 → Op n) : ℝ :=
  realTrace (ρ * quadraticOperator W X) +
    Real.sqrt W.det * matrixTraceNorm (sqrtSandwich ρ (commutatorTerm (X 0) (X 1)))

theorem objective_gram (G : Weight) (ρ : Op n) (X : Fin 2 → Op n) :
    nagaokaObjective ρ (mix G X 0) (mix G X 1) = weightedNagaokaObjective (Gᵀ * G) ρ X := by
  rw [nagaokaObjective, weightedNagaokaObjective, squares_gram, sqrt_det_gram]
  simp only [commutatorTerm, commutator_det, sqrtSandwich]
  rw [smul_comm Complex.I G.det, Matrix.mul_smul, Matrix.smul_mul, matrixTraceNorm_real_smul]


abbrev Label := Fin 2 → ℝ

def coordinateMoment {r : ℕ} (f : Fin r → Label) (M : Fin r → Op n) (j : Fin 2) : Op n :=
  ∑ k, f k j • M k

def finiteRisk {r : ℕ} (W : Weight) (ρ : Op n) (f : Fin r → Label) (M : Fin r → Op n) : ℝ :=
  ∑ k, quadratic W (f k) * realTrace (ρ * M k)

omit [Fintype n] [DecidableEq n] in
theorem moment_mix {r : ℕ} (G : Weight) (f : Fin r → Label) (M : Fin r → Op n) :
    coordinateMoment (fun k => mix G (f k)) M = mix G (coordinateMoment f M) := by
  funext j
  simp only [coordinateMoment, mix, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [smul_eq_mul, add_smul, smul_smul]

omit [Fintype n] [DecidableEq n] in
theorem moment_hermitian {r : ℕ} (f : Fin r → Label) (M : Fin r → Op n)
    (hM : ∀ k, (M k).IsHermitian) (j : Fin 2) : (coordinateMoment f M j).IsHermitian := by
  change (∑ k, f k j • M k)ᴴ = _
  simp [coordinateMoment, Matrix.conjTranspose_sum, (hM _).eq]

/-- Complex labels realize CE's existing finite POVM interface exactly. -/
def encode (x : Label) : ℂ := ⟨x 0, x 1⟩
def decode (z : ℂ) : Label := ![z.re, z.im]

@[simp] theorem encode_decode (z : ℂ) : encode (decode z) = z := rfl

omit [Fintype n] [DecidableEq n] in
theorem encode_first {r : ℕ} (f : Fin r → Label) (M : Fin r → Op n) :
    physicalFirstMoment (fun k => encode (f k)) M =
      complexEstimator (coordinateMoment f M 0) (coordinateMoment f M 1) := by
  simp only [physicalFirstMoment, complexEstimator, coordinateMoment, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]
  have he : encode (f k) = ((f k 0 : ℝ) : ℂ) + Complex.I * ((f k 1 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [encode]
  rw [he]
  ring

omit [DecidableEq n] in
theorem risk_encode {r : ℕ} (G : Weight) (ρ : Op n) (f : Fin r → Label) (M : Fin r → Op n) :
    realTrace (ρ * physicalSecondMoment (fun k => encode (mix G (f k))) M) =
      finiteRisk (Gᵀ * G) ρ f M := by
  simp only [physicalSecondMoment, finiteRisk, Matrix.mul_sum, Matrix.mul_smul, realTrace,
    Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul]
  rw [← risk_gram, Complex.normSq_apply]
  simp only [encode, pow_two]

def weightedFiniteValues (W : Weight) (ρ : Op n) (D : Fin 2 → Op n) : Set ℝ :=
  {v | ∃ r : ℕ, ∃ f : Fin r → Label, ∃ M : Fin r → Op n,
    (∀ k, (M k).PosSemidef) ∧ (∑ k, M k = 1) ∧ affine ρ D (coordinateMoment f M) ∧
    v = finiteRisk W ρ f M}

def weightedNagaokaValues (W : Weight) (ρ : Op n) (D : Fin 2 → Op n) : Set ℝ :=
  {v | ∃ X : Fin 2 → Op n, (∀ j, (X j).IsHermitian) ∧ affine ρ D X ∧
    v = weightedNagaokaObjective W ρ X}

private theorem complex_affine_encode_iff {r : ℕ} {ρ : Op n} (hρ : ρ.IsHermitian)
    (E : Fin 2 → Op n) (hE : ∀ j, (E j).IsHermitian) (f : Fin r → Label) (M : Fin r → Op n)
    (hM : ∀ k, (M k).PosSemidef) :
    ComplexAffine ρ (wirtingerMinus (E 0) (E 1)) (wirtingerPlus (E 0) (E 1))
      (physicalFirstMoment (fun k => encode (f k)) M) ↔ affine ρ E (coordinateMoment f M) := by
  rw [encode_first]
  exact real_complex_affine_iff hρ (hE 0) (hE 1)
    (moment_hermitian f M (fun k => (hM k).isHermitian) 0)
    (moment_hermitian f M (fun k => (hM k).isHermitian) 1)

/-- The outcome set and every POVM effect stay fixed. -/
def estimatorEquiv {r : ℕ} (G H : Weight) (hGH : G * H = 1) (hHG : H * G = 1)
    (ρ : Op n) (D : Fin 2 → Op n) (M : Fin r → Op n) :
    {f : Fin r → Label // affine ρ D (coordinateMoment f M)} ≃
      {g : Fin r → Label // affine ρ (mix Hᵀ D) (coordinateMoment g M)} where
  toFun f := ⟨fun k => mix G (f.val k), by
    rw [moment_mix]
    exact (affine_iff G H hGH hHG ρ D _).mp f.property⟩
  invFun g := ⟨fun k => mix H (g.val k), by
    rw [moment_mix]
    apply (affine_iff G H hGH hHG ρ D _).mpr
    simpa only [mix_mul, hGH, mix_one] using g.property⟩
  left_inv f := by
    apply Subtype.ext
    funext k
    exact (mix_mul H G (f.val k)).trans (by rw [hHG, mix_one])
  right_inv g := by
    apply Subtype.ext
    funext k
    exact (mix_mul G H (g.val k)).trans (by rw [hGH, mix_one])



theorem finite_values_gram (G H : Weight) (hGH : G * H = 1) (hHG : H * G = 1)
    {ρ : Op n} (hρ : ρ.IsHermitian) (D : Fin 2 → Op n) (hD : ∀ j, (D j).IsHermitian) :
    weightedFiniteValues (Gᵀ * G) ρ D =
      finitePhysicalValues ρ (wirtingerMinus (mix Hᵀ D 0) (mix Hᵀ D 1))
        (wirtingerPlus (mix Hᵀ D 0) (mix Hᵀ D 1)) := by
  let E := mix Hᵀ D
  have hE := mix_hermitian Hᵀ D hD
  ext v
  constructor
  · rintro ⟨r, f, M, hp, hn, ha, hv⟩
    let g := fun k => mix G (f k)
    refine ⟨r, fun k => encode (g k), M, hp, hn, ?_, hv.trans (risk_encode G ρ f M).symm⟩
    apply (complex_affine_encode_iff hρ E hE g M hp).mpr
    exact (estimatorEquiv G H hGH hHG ρ D M ⟨f, ha⟩).property
  · rintro ⟨r, η, M, hp, hn, ha, hv⟩
    let g := fun k => decode (η k)
    have hg : affine ρ E (coordinateMoment g M) :=
      (complex_affine_encode_iff hρ E hE g M hp).mp (by simpa only [g, encode_decode] using ha)
    let f := fun k => mix H (g k)
    have back (k) : mix G (f k) = g k := by simp only [f, mix_mul, hGH, mix_one]
    refine ⟨r, f, M, hp, hn, ((estimatorEquiv G H hGH hHG ρ D M).symm ⟨g, hg⟩).property, ?_⟩
    rw [← risk_encode G ρ f M]
    simpa only [back, g, encode_decode] using hv

theorem nagaoka_values_gram (G H : Weight) (hGH : G * H = 1) (hHG : H * G = 1)
    (ρ : Op n) (D : Fin 2 → Op n) :
    weightedNagaokaValues (Gᵀ * G) ρ D =
      nagaokaProgramValues ρ (mix Hᵀ D 0) (mix Hᵀ D 1) := by
  ext v
  constructor
  · rintro ⟨X, hX, ha, hv⟩
    exact ⟨mix G X 0, mix G X 1, mix_hermitian G X hX 0, mix_hermitian G X hX 1,
      (affine_iff G H hGH hHG ρ D X).mp ha, hv.trans (objective_gram G ρ X).symm⟩
  · rintro ⟨U, V, hU, hV, ha, hv⟩
    let Y : Fin 2 → Op n := ![U, V]
    have hY (j) : (Y j).IsHermitian := by fin_cases j <;> assumption
    let X := mix H Y
    have back : mix G X = Y := by simp only [X, mix_mul, hGH, mix_one]
    refine ⟨X, mix_hermitian H Y hY, (affine_iff G H hGH hHG ρ D X).mpr ?_, ?_⟩
    · rw [back]
      exact ha
    · rw [← objective_gram, back]
      exact hv

/-- Finite common-block tightness for every positive-definite weight. -/
theorem finite_common_block_exactness {r : ℕ} (d : Fin r → ℕ) (hd : ∀ s, d s ≤ 3)
    (J : (s : Fin r) → Matrix n (Fin (d s)) ℂ)
    (hiso : ∀ s, (J s)ᴴ * J s = 1)
    (horth : ∀ s t, s ≠ t → (J s)ᴴ * J t = 0)
    (hsum : ∑ s, J s * (J s)ᴴ = 1)
    {ρ : Op n} (D : Fin 2 → Op n) (W : Weight)
    (hρ : ρ.PosSemidef) (hD : ∀ j, (D j).IsHermitian) (hW : W.PosDef)
    (hcρ : ∀ s, Commute ρ (J s * (J s)ᴴ))
    (hcD : ∀ j s, Commute (D j) (J s * (J s)ᴴ))
    (hfeas : (weightedFiniteValues W ρ D).Nonempty) :
    sInf (weightedFiniteValues W ρ D) = sInf (weightedNagaokaValues W ρ D) := by
  obtain ⟨G, rfl, hdet⟩ := weight_factorization hW
  let H := G⁻¹
  have hGH : G * H = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hdet)
  have hHG : H * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hdet)
  have hf := finite_values_gram G H hGH hHG hρ.isHermitian D hD
  rw [hf] at hfeas ⊢
  rw [nagaoka_values_gram G H hGH hHG]
  exact CEPPT.finite_common_block_exactness d hd J hiso horth hsum hρ
    (mix_hermitian Hᵀ D hD 0) (mix_hermitian Hᵀ D hD 1) hcρ
    (fun s => mix_commute Hᵀ D _ (fun j => hcD j s) 0)
    (fun s => mix_commute Hᵀ D _ (fun j => hcD j s) 1) hfeas


/-- For Hermitian model data and moments, the real parts used by R22 encode the
full complex trace equations in the manuscript. -/
theorem trace_affine_iff {ρ : Op n} (D X : Fin 2 → Op n)
    (hρ : ρ.IsHermitian) (hD : ∀ j, (D j).IsHermitian) (hX : ∀ j, (X j).IsHermitian) :
    affine ρ D X ↔
      (∀ j, (ρ * X j).trace = 0) ∧
        (∀ b j, (D b * X j).trace = ((1 : Matrix (Fin 2) (Fin 2) ℂ) b j)) := by
  constructor
  · rintro ⟨c₀, c₁, a, b, c, d⟩
    constructor
    · intro j
      rw [hermitian_trace_product_real hρ (hX j)]
      fin_cases j <;> simp [c₀, c₁]
    · intro i j
      rw [hermitian_trace_product_real (hD i) (hX j)]
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d]
  · rintro ⟨h, k⟩
    refine ⟨congrArg Complex.re (h 0), congrArg Complex.re (h 1), ?_, ?_, ?_, ?_⟩
    · simpa [realTrace] using congrArg Complex.re (k 0 0)
    · simpa [realTrace] using congrArg Complex.re (k 0 1)
    · simpa [realTrace] using congrArg Complex.re (k 1 0)
    · simpa [realTrace] using congrArg Complex.re (k 1 1)


theorem weighted_quadratic_trace_real (W : Weight) (hW : W.PosDef)
    {ρ : Op n} (hρ : ρ.IsHermitian) (X : Fin 2 → Op n) (hX : ∀ j, (X j).IsHermitian) :
    (ρ * quadraticOperator W X).trace = (realTrace (ρ * quadraticOperator W X) : ℂ) := by
  obtain ⟨G, rfl, _⟩ := weight_factorization hW
  rw [← squares_gram]
  exact hermitian_trace_product_real hρ
    (secondMoment_hermitian (mix_hermitian G X hX 0) (mix_hermitian G X hX 1))

end CEWeighted
