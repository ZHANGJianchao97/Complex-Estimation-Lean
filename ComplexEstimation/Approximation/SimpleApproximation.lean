import ComplexEstimation.Approximation.CoarseGraining

set_option autoImplicit false
noncomputable section
namespace CEApprox
open Matrix ComplexEstimation CEWeighted CEGeneral MeasureTheory Filter Topology Set
open scoped Matrix ComplexOrder MatrixOrder ENNReal
variable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]

/-- Finite weighted risk controls both original coordinates by R28's inverse Gram factor. -/
theorem memLp_of_weighted_risk {μ : Measure Ω} {W : Weight} (hW : W.PosDef)
    {f : Ω → Label} (hm : ∀ j, Measurable (fun x => f x j))
    (hr : Integrable (fun x => quadratic W (f x)) μ) (j : Fin 2) :
    MemLp (fun x => f x j) 2 μ := by
  obtain ⟨G,rfl,hdet⟩ := weight_factorization hW
  let y (i : Fin 2) (x : Ω) := mix G (f x) i
  have ym (i) : Measurable (y i) :=
    ((hm 0).const_mul _).add ((hm 1).const_mul _)
  have hy (i) : MemLp (y i) 2 μ := by
    apply (memLp_two_iff_integrable_sq (ym i).aestronglyMeasurable).mpr
    apply hr.mono' ((ym i).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← risk_gram]
    fin_cases i <;> dsimp [y] <;> linarith only [sq_nonneg (mix G (f x) 0),sq_nonneg (mix G (f x) 1)]
  have hG := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hdet)
  have back : (fun x => f x j) = G⁻¹ j 0 • y 0 + G⁻¹ j 1 • y 1 := by
    funext x
    exact (congrFun ((mix_mul G⁻¹ G (f x)).trans (by rw [hG,mix_one])) j).symm
  rw [back]
  exact ((hy 0).const_smul _).add ((hy 1).const_smul _)

theorem response_toLp {μ : Measure Ω} {u h : Ω → ℝ} (hu : MemLp u 2 μ) (hh : MemLp h 2 μ) :
    responseFunctional hh (hu.toLp u) = ∫ x, u x * h x ∂μ := by
  rw [responseFunctional_apply]
  exact integral_congr_ae (hu.coeFn_toLp.mono fun x hx => congrArg (· * h x) hx)

theorem product_toLp {μ : Measure Ω} {u v : Ω → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    inner ℝ (hv.toLp v) (hu.toLp u) = ∫ x, u x * v x ∂μ := response_toLp hu hv

theorem quadratic_toLp {μ : Measure Ω} (W : Weight) {f : Ω → Label}
    (hf : ∀ j, MemLp (fun x => f x j) 2 μ) :
    (∫ x, quadratic W (f x) ∂μ) =
      ∑ i, ∑ j, W i j * inner ℝ ((hf j).toLp _) ((hf i).toLp _) := by
  have hi (i j) : Integrable (fun x => W i j * (f x i * f x j)) μ :=
    ((hf i).integrable_mul (hf j)).const_mul _
  simp only [quadratic, mul_assoc]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, product_toLp]

/-- The pointwise labels carried by each finite POVM and their classes in the reference L² space. -/
structure Approximation {μ : Measure Ω} (f : Ω → Label) (hf : ∀ j, MemLp (fun x => f x j) 2 μ) where
  partition : ℕ → Cells Ω
  labels : (k : ℕ) → Fin (partition k).count → Label
  mem : ∀ k j, MemLp (fun x => labels k ((partition k).code x) j) 2 μ
  converges : ∀ j, Tendsto (fun k => (mem k j).toLp _) atTop (𝓝 ((hf j).toLp _))

def approximate {μ : Measure Ω} {f : Ω → Label} (hm : ∀ j, Measurable (fun x => f x j))
    (hf : ∀ j, MemLp (fun x => f x j) 2 μ) : Approximation f hf := by
  classical
  let s (k : ℕ) (j : Fin 2) := SimpleFunc.approxOn (fun x => f x j) (hm j)
    (range (fun x => f x j) ∪ {0}) 0 (by simp) k
  choose P z he using fun k => pair_cells (s k)
  have hz (k j) : (fun x => z k ((P k).code x) j) = (s k j : Ω → ℝ) := funext fun x => he k x j
  have mem (k j) : MemLp (fun x => z k ((P k).code x) j) 2 μ := by
    rw [hz]
    exact SimpleFunc.memLp_approxOn_range (hm j) (hf j) k
  refine ⟨P,z,mem,?_⟩
  intro j
  apply (SimpleFunc.tendsto_approxOn_range_Lp (by norm_num : (2:ℝ≥0∞) ≠ ∞) (hm j) (hf j)).congr
  intro k
  exact Lp.ext (by filter_upwards [(SimpleFunc.memLp_approxOn_range (hm j) (hf j) k).coeFn_toLp,
    (mem k j).coeFn_toLp] with x h₁ h₂; exact h₁.trans ((he k x j).symm.trans h₂.symm))

variable {μ : Measure Ω} {f : Ω → Label} {hf : ∀ j, MemLp (fun x => f x j) 2 μ}

theorem Approximation.response (A : Approximation f hf) {h : Ω → ℝ} (hh : MemLp h 2 μ) (j) :
    Tendsto (fun k => ∫ x, A.labels k ((A.partition k).code x) j * h x ∂μ) atTop
      (𝓝 (∫ x, f x j * h x ∂μ)) := by
  simpa only [Function.comp_def,response_toLp] using
    (responseFunctional hh).continuous.continuousAt.tendsto.comp (A.converges j)

theorem Approximation.mean [IsFiniteMeasure μ] (A : Approximation f hf) (j) :
    Tendsto (fun k => ∫ x, A.labels k ((A.partition k).code x) j ∂μ) atTop
      (𝓝 (∫ x, f x j ∂μ)) := by
  simpa using A.response (memLp_const (1:ℝ)) j

theorem Approximation.risk (A : Approximation f hf) (W : Weight) :
    Tendsto (fun k => ∫ x, quadratic W (A.labels k ((A.partition k).code x)) ∂μ) atTop
      (𝓝 (∫ x, quadratic W (f x) ∂μ)) := by
  simp_rw [quadratic_toLp W (A.mem _), quadratic_toLp W hf]
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    tendsto_const_nhds.mul ((A.converges j).inner (A.converges i))

end CEApprox
