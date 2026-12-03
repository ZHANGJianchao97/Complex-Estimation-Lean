import ComplexEstimation.Approximation.FiniteCorrection

set_option autoImplicit false
noncomputable section
namespace CEApprox
open Matrix ComplexEstimation CEWeighted CEGeneral MeasureTheory Filter Topology Set
open scoped Matrix ComplexOrder MatrixOrder ENNReal Matrix.Norms.L2Operator
variable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]

/-- A locally trace-one model has zero tangent trace in every direction. -/
theorem trace_derivative {state : Label → CEGeneral.Op n} {der : Label →L[ℝ] CEGeneral.Op n}
    (hd : HasFDerivAt state der 0) (ht : ∀ᶠ x in 𝓝 0, (state x).trace = 1) (v : Label) :
    realTrace (der v) = 0 := by
  let tr : CEGeneral.Op n →L[ℝ] ℝ :=
    { toFun := realTrace
      map_add' := by intro A B; simp [realTrace]
      map_smul' := by intro a A; simp [realTrace, Matrix.trace_smul, Complex.real_smul]
      cont := continuous_realTrace }
  have hc : HasFDerivAt (fun _ : Label => (1:ℝ)) (tr.comp der) 0 := by
    apply (tr.hasFDerivAt.comp 0 hd).congr_of_eventuallyEq
    filter_upwards [ht] with x hx
    simp [Function.comp, tr, realTrace, hx]
  have he := hc.unique (hasFDerivAt_const _ _)
  exact congrArg (fun L : Label →L[ℝ] ℝ => L v) he

theorem total_masses (M : POVM Ω n) {state : Label → CEGeneral.Op n} {der : Label →L[ℝ] CEGeneral.Op n}
    (hd : HasFDerivAt state der 0) (hp : ∀ᶠ x in 𝓝 0, (state x).PosSemidef)
    (ht : ∀ᶠ x in 𝓝 0, (state x).trace = 1) :
    (M.law hp.self_of_nhds).real univ = 1 ∧ ∀ b : Fin 2, M.scalar (der (Pi.single b 1)) univ = 0 := by
  constructor
  · rw [M.law_univ,realTrace,ht.self_of_nhds,Complex.one_re]
  · intro b
    rw [M.scalar_univ,trace_derivative hd ht]

/-- The input LU integrals are taken against the reference measure and the signed tangent scores.
R34 identifies the latter densities with the signed trace measures on every measurable set. -/
structure GeneralLU (M : POVM Ω n) {ρ : CEGeneral.Op n} (hρ : ρ.PosSemidef)
    (D : Fin 2 → CEGeneral.Op n) (W : Weight) (f : Ω → Label) : Prop where
  measurable : ∀ j, Measurable (fun x => f x j)
  finite_risk : Integrable (fun x => quadratic W (f x)) (M.law hρ)
  centered : ∀ j, (∫ x, f x j ∂M.law hρ) = 0
  response : ∀ b j, (∫ x, f x j * (M.scalar (D b)).rnDeriv (M.law hρ) x ∂M.law hρ) = (1:Weight) b j

theorem finite_limits (M : POVM Ω n) {state : Label → CEGeneral.Op n} {der : Label →L[ℝ] CEGeneral.Op n}
    (hd : HasFDerivAt state der 0) (hp : ∀ᶠ x in 𝓝 0, (state x).PosSemidef)
    {W : Weight} {f : Ω → Label} (lu : GeneralLU M hp.self_of_nhds (fun b => der (Pi.single b 1)) W f)
    {hf : ∀ j, MemLp (fun x => f x j) 2 (M.law hp.self_of_nhds)} (A : Approximation f hf) :
    Tendsto (fun k => moments (state 0) (A.labels k) ((A.partition k).effects M)) atTop (𝓝 0) ∧
    Tendsto (fun k => responseMatrix (fun b => der (Pi.single b 1)) (A.labels k)
      ((A.partition k).effects M)) atTop (𝓝 1) := by
  constructor
  · apply tendsto_pi_nhds.mpr
    intro j
    simpa only [moments, Cells.mean_eq _ M hp.self_of_nhds, lu.centered, Pi.zero_apply] using A.mean j
  · apply tendsto_pi_nhds.mpr
    intro b
    apply tendsto_pi_nhds.mpr
    intro j
    obtain ⟨_,_,_,_,hh,he,_⟩ := M.coordinate_score hd hp b
    have hi := hh.integrable (by norm_num)
    have hlim := A.response hh j
    rw [lu.response] at hlim
    simpa only [responseMatrix,moments,Cells.response_eq _ M _ hi he] using hlim

/-- Every finite-risk general LU strategy is approximated by exactly LU finite strategies
for the same state, tangents and positive weight, on the cells of its simple approximants. -/
theorem finite_approximation (M : POVM Ω n) {state : Label → CEGeneral.Op n}
    {der : Label →L[ℝ] CEGeneral.Op n} (hd : HasFDerivAt state der 0)
    (hp : ∀ᶠ x in 𝓝 0, (state x).PosSemidef) (ht : ∀ᶠ x in 𝓝 0, (state x).trace = 1)
    {W : Weight} (hW : W.PosDef) (f : Ω → Label)
    (lu : GeneralLU M hp.self_of_nhds (fun b => der (Pi.single b 1)) W f) :
    ∃ (P : ℕ → Cells Ω) (g : (k : ℕ) → Fin (P k).count → Label),
      (∀ᶠ k in atTop, affine (state 0) (fun b => der (Pi.single b 1)) (coordinateMoment (g k) ((P k).effects M))) ∧
      Tendsto (fun k => finiteRisk W (state 0) (g k) ((P k).effects M)) atTop
        (𝓝 (∫ x, quadratic W (f x) ∂M.law hp.self_of_nhds)) := by
  let D (b : Fin 2) := der (Pi.single b 1)
  have hρ := hp.self_of_nhds
  have hf := memLp_of_weighted_risk hW lu.measurable lu.finite_risk
  let A := approximate lu.measurable hf
  let E k := (A.partition k).effects M
  let m k := moments (state 0) (A.labels k) (E k)
  let R k := responseMatrix D (A.labels k) (E k)
  obtain ⟨hm,hR⟩ := finite_limits M hd hp lu A
  obtain ⟨B,_,hz⟩ := A.correct (m := m) (R := R) hm hR
  have mass := total_masses M hd hp ht
  have h1 : realTrace (state 0) = 1 := (M.law_univ hρ).symm.trans mass.1
  have h0 (b) : realTrace (D b) = 0 := (M.scalar_univ (D b)).symm.trans (mass.2 b)
  refine ⟨A.partition,fun k => corrected (R k) (m k) (A.labels k),?_,?_⟩
  · filter_upwards [(inverse_limits hR).1] with k hk
    exact corrected_affine h1 h0 _ _ ((A.partition k).normalized M) hk
  · apply (B.risk W).congr
    intro k
    rw [(A.partition k).risk_eq M hρ]
    exact integral_congr_ae (ae_of_all _ fun x => congrArg (quadratic W) (hz k x))

theorem risk_mem_closure_finite (M : POVM Ω n) {state : Label → CEGeneral.Op n}
    {der : Label →L[ℝ] CEGeneral.Op n} (hd : HasFDerivAt state der 0)
    (hp : ∀ᶠ x in 𝓝 0, (state x).PosSemidef) (ht : ∀ᶠ x in 𝓝 0, (state x).trace = 1)
    {W : Weight} (hW : W.PosDef) (f : Ω → Label)
    (lu : GeneralLU M hp.self_of_nhds (fun b => der (Pi.single b 1)) W f) :
    (∫ x, quadratic W (f x) ∂M.law hp.self_of_nhds) ∈
      closure (weightedFiniteValues W (state 0) (fun b => der (Pi.single b 1))) := by
  obtain ⟨P,g,hg,hr⟩ := finite_approximation M hd hp ht hW f lu
  apply isClosed_closure.mem_of_tendsto hr
  filter_upwards [hg] with k hk
  exact subset_closure ⟨(P k).count,g k,(P k).effects M,(P k).positive M,(P k).normalized M,hk,rfl⟩

end CEApprox
