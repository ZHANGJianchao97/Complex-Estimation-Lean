import ComplexEstimation.Measurement.ScalarPOVM
import ComplexEstimation.Measurement.TangentSLD
import ComplexEstimation.Weighted.WeightWhiteningChecks
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false
noncomputable section
namespace CEGeneral
open Matrix ComplexEstimation MeasureTheory Filter Set Topology
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A scalar cellwise quadratic bound forces the signed response to have an L²
density with the sharp second-moment bound. The positive control may be singular. -/
theorem score_of_cells (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (σ : SignedMeasure Ω)
    (cells : ∀ s, MeasurableSet s → ∀ t : ℝ,
      0 ≤ μ.real s * (t*t) + (-2*σ s)*t + ν.real s) :
    σ ≪ᵥ μ.toENNRealVectorMeasure ∧
      MemLp (σ.rnDeriv μ) 2 μ ∧ μ.withDensityᵥ (σ.rnDeriv μ) = σ ∧
      (∫ x, (σ.rnDeriv μ x)^2 ∂μ) ≤ ν.real univ := by
  have hac : σ ≪ᵥ μ.toENNRealVectorMeasure := by
    intro s hs
    by_cases hm : MeasurableSet s
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hm] at hs
      have hc := discrim_le_zero (cells s hm)
      have h0 : μ.real s = 0 := by simp [measureReal_def, hs]
      simp only [discrim, h0, mul_zero, zero_mul, sub_zero] at hc
      nlinarith [sq_nonneg (σ s)]
    · exact σ.not_measurable hm
  let h := σ.rnDeriv μ
  have hi : Integrable h μ := σ.integrable_rnDeriv μ
  have hσ : μ.withDensityᵥ h = σ := σ.withDensityᵥ_rnDeriv_eq μ hac
  let m := μ + ν
  have hμ : μ ≪ m := by
    intro s hs
    exact (add_eq_zero.mp (show μ s + ν s = 0 by simpa [m] using hs)).1
  have hν : ν ≪ m := by
    intro s hs
    exact (add_eq_zero.mp (show μ s + ν s = 0 by simpa [m] using hs)).2
  let p := fun x => (μ.rnDeriv m x).toReal
  let v := fun x => (ν.rnDeriv m x).toReal
  have ip : Integrable p m := by
    simpa only [integrableOn_univ] using
      (Measure.integrableOn_toReal_rnDeriv (ν := m) (measure_ne_top μ univ))
  have iv : Integrable v m := by
    simpa only [integrableOn_univ] using
      (Measure.integrableOn_toReal_rnDeriv (ν := m) (measure_ne_top ν univ))
  have iq : Integrable (fun x => p x * h x) m :=
    (integrable_rnDeriv_smul_iff hμ).mpr hi
  have set_q (s : Set Ω) (hs : MeasurableSet s) : ∫ x in s, p x * h x ∂m = σ s := by
    rw [← hσ]
    exact (setIntegral_rnDeriv_smul (f := h) hμ hs).trans (withDensityᵥ_apply hi hs).symm
  have each (r : ℚ) : ∀ᵐ x ∂m, 0 ≤ (r:ℝ)^2 * p x + (-2*(r:ℝ))*(p x*h x) + v x := by
    apply ae_nonneg_of_forall_setIntegral_nonneg
      (((ip.const_mul ((r:ℝ)^2)).add (iq.const_mul (-2*(r:ℝ)))).add iv)
    intro s hs _
    simp only [Pi.add_apply]
    have i₁ : IntegrableOn (fun x => (r:ℝ)^2 * p x) s m := (ip.const_mul _).integrableOn
    have i₂ : IntegrableOn (fun x => (-2*(r:ℝ)) * (p x * h x)) s m := (iq.const_mul _).integrableOn
    have i₃ : IntegrableOn (fun x => (r:ℝ)^2 * p x + (-2*(r:ℝ)) * (p x*h x)) s m := i₁.add i₂
    rw [integral_add i₃ iv.integrableOn, integral_add i₁ i₂,
      integral_const_mul, integral_const_mul, set_q s hs]
    change 0 ≤ (r:ℝ)^2 * (∫ x in s, (μ.rnDeriv m x).toReal ∂m) +
      (-2*(r:ℝ)) * σ s + ∫ x in s, (ν.rnDeriv m x).toReal ∂m
    rw [Measure.setIntegral_toReal_rnDeriv hμ, Measure.setIntegral_toReal_rnDeriv hν]
    nlinarith only [cells s hs (r:ℝ)]
  have bound : ∀ᵐ x ∂m, p x * (h x)^2 ≤ v x := by
    filter_upwards [ae_all_iff.mpr each] with x hx
    have at_h : 0 ≤ (h x)^2 * p x + (-2*h x)*(p x*h x) + v x :=
      Rat.denseRange_cast.induction_on (p := fun t : ℝ =>
        0 ≤ t^2 * p x + (-2*t)*(p x*h x) + v x) (h x)
        (isClosed_le continuous_const (by fun_prop)) hx
    nlinarith only [at_h]
  have pos (x) : 0 ≤ p x * (h x)^2 := mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have major : Integrable (fun x => p x * (h x)^2) m := by
    apply iv.mono' (((Measure.measurable_rnDeriv μ m).ennreal_toReal.mul
      ((σ.measurable_rnDeriv μ).pow_const 2)).aestronglyMeasurable)
    filter_upwards [bound] with x hx
    rw [Real.norm_eq_abs]
    change |p x * (h x)^2| ≤ v x
    rwa [abs_of_nonneg (pos x)]
  have sqint : Integrable (fun x => (h x)^2) μ :=
    (integrable_rnDeriv_smul_iff hμ).mp major
  refine ⟨hac, (memLp_two_iff_integrable_sq (σ.measurable_rnDeriv μ).aestronglyMeasurable).mpr sqint,
    hσ, ?_⟩
  calc
    ∫ x, h x ^ 2 ∂μ = ∫ x, p x * (h x)^2 ∂m := (integral_rnDeriv_smul hμ).symm
    _ ≤ ∫ x, v x ∂m := integral_mono_ae major iv bound
    _ = ν.real univ := Measure.integral_toReal_rnDeriv hν

/-- The real tangent integral on L², represented by its scalar score. -/
def responseFunctional {μ : Measure Ω} {h : Ω → ℝ} (hh : MemLp h 2 μ) :
    Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (hh.toLp h)

theorem responseFunctional_apply {μ : Measure Ω} {h : Ω → ℝ} (hh : MemLp h 2 μ)
    (f : Lp ℝ 2 μ) : responseFunctional hh f = ∫ x, f x * h x ∂μ := by
  change inner ℝ (hh.toLp h) f = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp] with x hx
  simp [hx]

theorem response_integrable {μ : Measure Ω} {h f : Ω → ℝ}
    (hh : MemLp h 2 μ) (hf : MemLp f 2 μ) : Integrable (fun x => f x * h x) μ :=
  hf.integrable_mul hh

theorem response_tendsto {μ : Measure Ω} {h : Ω → ℝ} (hh : MemLp h 2 μ)
    {ι : Type*} {l : Filter ι} {f : ι → Lp ℝ 2 μ} {g : Lp ℝ 2 μ}
    (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => ∫ x, f i x * h x ∂μ) l (𝓝 (∫ x, g x * h x ∂μ)) := by
  simpa only [Function.comp_def, responseFunctional_apply] using
    (responseFunctional hh).continuous.continuousAt.tendsto.comp hf

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Appendix B's density lemma at a coordinate of a differentiable local model,
for an arbitrary measurable outcome space. L is constructed from the model. -/
theorem POVM.coordinate_score (M : POVM Ω n) {state : (Fin 2 → ℝ) → Op n}
    {der : (Fin 2 → ℝ) →L[ℝ] Op n} (hd : HasFDerivAt state der 0)
    (hp : ∀ᶠ x in 𝓝 0, (state x).PosSemidef) (b : Fin 2) :
    let ρ := state 0
    let D := der (Pi.single b 1)
    let μ := M.law hp.self_of_nhds
    let σ := M.scalar D
    ∃ L : Op n, L.IsHermitian ∧ (2 : ℝ) • D = L * ρ + ρ * L ∧
      σ ≪ᵥ μ.toENNRealVectorMeasure ∧ MemLp (σ.rnDeriv μ) 2 μ ∧
      μ.withDensityᵥ (σ.rnDeriv μ) = σ ∧
      (∫ x, (σ.rnDeriv μ x)^2 ∂μ) ≤ realTrace (ρ * L^2) := by
  dsimp only
  obtain ⟨L,hL,he⟩ := exists_sld_coordinate hd hp b
  have hρ := hp.self_of_nhds
  have hv : (L * state 0 * L).PosSemidef := by
    simpa only [hL.eq] using hρ.conjTranspose_mul_mul_same L
  obtain ⟨hac,hmem,hdens,hb⟩ := score_of_cells (M.law hρ) (M.law hv)
    (M.scalar (der (Pi.single b 1))) (by
      intro s hs t
      rw [M.law_apply hρ hs, M.law_apply hv hs, M.scalar_apply]
      exact Checkpoint.sld_cell_quadratic hρ hL (M.positive s hs) he t)
  refine ⟨L,hL,he,hac,hmem,hdens,?_⟩
  rw [M.law_univ hv] at hb
  apply hb.trans_eq
  unfold realTrace
  rw [Matrix.mul_assoc L (state 0) L, Matrix.trace_mul_comm L (state 0 * L), Matrix.mul_assoc, pow_two]

end CEGeneral
