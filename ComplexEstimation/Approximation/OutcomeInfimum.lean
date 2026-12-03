import ComplexEstimation.Approximation.GeneralOutcomeApproximation

set_option autoImplicit false
noncomputable section
universe u
namespace CEApprox
open Matrix ComplexEstimation CEWeighted CEGeneral MeasureTheory Filter Topology Set
open scoped Matrix ComplexOrder MatrixOrder ENNReal Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A finite list of effects defines a weakly countably additive POVM on a discrete space. -/
def discretePOVM {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (E : ι → CEGeneral.Op n) (hp : ∀ i, (E i).PosSemidef) (hs : ∑ i, E i = 1) : POVM ι n where
  effect := Measure.count.withDensityᵥ E
  positive := by
    classical
    intro s h
    rw [withDensityᵥ_apply Integrable.of_finite h, ← s.toFinite.coe_toFinset,
      integral_finset _ _ Integrable.of_finite.integrableOn]
    simp only [count_real_singleton,one_smul]
    exact Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ => (hp i).nonneg)
  normalized := by
    rw [withDensityᵥ_apply Integrable.of_finite MeasurableSet.univ, Measure.restrict_univ,
      integral_fintype _ Integrable.of_finite]
    simpa only [count_real_singleton,one_smul] using hs

theorem discretePOVM_singleton {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (E : ι → CEGeneral.Op n) (hp hs) (i : ι) : (discretePOVM E hp hs).effect {i} = E i := by
  change Measure.count.withDensityᵥ E {i} = E i
  rw [withDensityᵥ_apply Integrable.of_finite (measurableSet_singleton i), integral_singleton]
  simp

/-- The universe parameter permits each choice of outcome space size. -/
def weightedGeneralValues (W : Weight) {ρ : CEGeneral.Op n} (hρ : ρ.PosSemidef)
    (D : Fin 2 → CEGeneral.Op n) : Set ℝ :=
  {v | ∃ (Ω : Type u) (space : MeasurableSpace Ω) (M : @POVM Ω n space _ _) (f : Ω → Label),
    @GeneralLU Ω n space _ _ M ρ hρ D W f ∧ v = ∫ x, quadratic W (f x) ∂M.law hρ}

theorem finite_subset_general {state : Label → CEGeneral.Op n} {der : Label →L[ℝ] CEGeneral.Op n}
    (hd : HasFDerivAt state der 0) (hp : ∀ᶠ x in 𝓝 0, (state x).PosSemidef) (W : Weight) :
    weightedFiniteValues W (state 0) (fun b => der (Pi.single b 1)) ⊆
      weightedGeneralValues.{u} W hp.self_of_nhds (fun b => der (Pi.single b 1)) := by
  classical
  rintro _ ⟨r,z,E,hE,hs,ha,rfl⟩
  let Ω := ULift.{u} (Fin r)
  letI : MeasurableSpace Ω := ⊤
  letI : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let P : Cells Ω := ⟨r, ULift.down, fun _ => trivial⟩
  have hu : ∑ i : Ω, E i.down = 1 := ((Equiv.ulift : Ω ≃ Fin r).sum_comp E).trans hs
  let M := discretePOVM (fun i : Ω => E i.down) (fun i => hE i.down) hu
  have hcell (k) : P.cell k = {ULift.up k} := by
    ext x
    change x.down = k ↔ x = ULift.up k
    exact ⟨fun h => ULift.ext _ _ h, fun h => congrArg ULift.down h⟩
  have hPE : P.effects M = E := by
    funext k
    exact (congrArg M.effect (hcell k)).trans (discretePOVM_singleton _ _ _ _)
  let f (x : Ω) := z (P.code x)
  refine ⟨Ω, inferInstance,M,f,⟨fun _ => measurable_of_countable _, Integrable.of_finite,?_,?_⟩,?_⟩
  · intro j
    change (∫ x, z (P.code x) j ∂M.law _) = 0
    rw [← P.mean_eq M hp.self_of_nhds,hPE]
    fin_cases j
    · exact ha.1
    · exact ha.2.1
  · intro b j
    obtain ⟨_,_,_,_,hh,he,_⟩ := M.coordinate_score hd hp b
    change (∫ x, z (P.code x) j * _ ∂M.law _) = _
    rw [← P.response_eq M _ (hh.integrable (by norm_num)) he z j,hPE]
    rcases ha with ⟨_,_,a,b',c,d⟩
    fin_cases b <;> fin_cases j <;> simp_all
  · simpa only [hPE] using P.risk_eq M hp.self_of_nhds W z

theorem general_subset_closure_finite {state : Label → CEGeneral.Op n} {der : Label →L[ℝ] CEGeneral.Op n}
    (hd : HasFDerivAt state der 0) (hp : ∀ᶠ x in 𝓝 0, (state x).PosSemidef)
    (ht : ∀ᶠ x in 𝓝 0, (state x).trace = 1) {W : Weight} (hW : W.PosDef) :
    weightedGeneralValues.{u} W hp.self_of_nhds (fun b => der (Pi.single b 1)) ⊆
      closure (weightedFiniteValues W (state 0) (fun b => der (Pi.single b 1))) := by
  rintro _ ⟨Ω,space,M,f,lu,rfl⟩
  exact risk_mem_closure_finite M hd hp ht hW f lu

/-- Appendix B, equality of weighted tight infima in a differentiable two-parameter
density model. Feasibility is unnecessary for this comparison of the same empty-set convention. -/
theorem general_finite_infimum {state : Label → CEGeneral.Op n} {der : Label →L[ℝ] CEGeneral.Op n}
    (hd : HasFDerivAt state der 0) (hp : ∀ᶠ x in 𝓝 0, (state x).PosSemidef)
    (ht : ∀ᶠ x in 𝓝 0, (state x).trace = 1) {W : Weight} (hW : W.PosDef) :
    sInf (weightedGeneralValues.{u} W hp.self_of_nhds (fun b => der (Pi.single b 1))) =
      sInf (weightedFiniteValues W (state 0) (fun b => der (Pi.single b 1))) := by
  let F := weightedFiniteValues W (state 0) (fun b => der (Pi.single b 1))
  let G := weightedGeneralValues.{u} W hp.self_of_nhds (fun b => der (Pi.single b 1))
  have sub : F ⊆ G := finite_subset_general hd hp W
  have dense : G ⊆ closure F := general_subset_closure_finite hd hp ht hW
  by_cases he : F.Nonempty
  · have lb : (0:ℝ) ∈ lowerBounds F := by
      rintro _ ⟨r,z,E,hE,_,_,rfl⟩
      obtain ⟨T,hT,_⟩ := weight_factorization hW
      apply Finset.sum_nonneg
      intro k _
      apply mul_nonneg _ (realTrace_product_nonneg hp.self_of_nhds (hE k))
      rw [← hT,← risk_gram]
      positivity
    have lbs : lowerBounds G = lowerBounds F :=
      le_antisymm (lowerBounds_mono_set sub) ((lowerBounds_closure F) ▸ lowerBounds_mono_set dense)
    have bG : BddBelow G := ⟨0,lbs.symm ▸ lb⟩
    apply le_antisymm (csInf_le_csInf bG he sub)
    apply le_csInf (he.mono sub)
    show sInf F ∈ lowerBounds G
    rw [lbs]
    exact fun _ hx => csInf_le ⟨0,lb⟩ hx
  · have hF : F = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    have hG : G = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a ha => by simpa [hF] using dense ha
    change sInf G = sInf F
    rw [hG,hF]

theorem feasible_finite_iff_general {state : Label → CEGeneral.Op n} {der : Label →L[ℝ] CEGeneral.Op n}
    (hd : HasFDerivAt state der 0) (hp : ∀ᶠ x in 𝓝 0, (state x).PosSemidef)
    (ht : ∀ᶠ x in 𝓝 0, (state x).trace = 1) {W : Weight} (hW : W.PosDef) :
    (weightedFiniteValues W (state 0) (fun b => der (Pi.single b 1))).Nonempty ↔
      (weightedGeneralValues.{u} W hp.self_of_nhds (fun b => der (Pi.single b 1))).Nonempty := by
  refine ⟨fun h => h.mono (finite_subset_general hd hp W), fun h => ?_⟩
  exact closure_nonempty_iff.mp (h.mono (general_subset_closure_finite hd hp ht hW))

/-- Reindex the eventually feasible cell strategies to obtain an exact strategy at every index. -/
theorem finite_strategy_sequence {Ω : Type*} [MeasurableSpace Ω] (M : POVM Ω n)
    {state : Label → CEGeneral.Op n} {der : Label →L[ℝ] CEGeneral.Op n} (hd : HasFDerivAt state der 0)
    (hp : ∀ᶠ x in 𝓝 0, (state x).PosSemidef) (ht : ∀ᶠ x in 𝓝 0, (state x).trace = 1)
    {W : Weight} (hW : W.PosDef) (f : Ω → Label)
    (lu : GeneralLU M hp.self_of_nhds (fun b => der (Pi.single b 1)) W f) :
    ∃ (P : ℕ → Cells Ω) (g : (k : ℕ) → Fin (P k).count → Label),
      (∀ k, affine (state 0) (fun b => der (Pi.single b 1)) (coordinateMoment (g k) ((P k).effects M))) ∧
      Tendsto (fun k => finiteRisk W (state 0) (g k) ((P k).effects M)) atTop
        (𝓝 (∫ x, quadratic W (f x) ∂M.law hp.self_of_nhds)) := by
  obtain ⟨P,g,ha,hr⟩ := finite_approximation M hd hp ht hW f lu
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha
  exact ⟨fun k => P (k+N), fun k => g (k+N), fun k => hN (k+N) (Nat.le_add_left _ _),
    hr.comp (tendsto_add_atTop_nat N)⟩

/-- Common-block equality on the existing isometry interface with feasible general strategies. -/
theorem general_common_block_isometries {r : ℕ} (d : Fin r → ℕ) (hsmall : ∀ s, d s ≤ 3)
    (J : (s : Fin r) → Matrix n (Fin (d s)) ℂ) (hiso : ∀ s, (J s)ᴴ * J s = 1)
    (horth : ∀ s t, s ≠ t → (J s)ᴴ * J t = 0) (hsum : ∑ s, J s * (J s)ᴴ = 1)
    {state : Label → CEGeneral.Op n} {der : Label →L[ℝ] CEGeneral.Op n} (hd : HasFDerivAt state der 0)
    (hp : ∀ᶠ x in 𝓝 0, (state x).PosSemidef) (ht : ∀ᶠ x in 𝓝 0, (state x).trace = 1)
    {W : Weight} (hW : W.PosDef) (hcρ : ∀ s, Commute (state 0) (J s * (J s)ᴴ))
    (hcD : ∀ b s, Commute (der (Pi.single b 1)) (J s * (J s)ᴴ))
    (hfeas : (weightedGeneralValues.{u} W hp.self_of_nhds (fun b => der (Pi.single b 1))).Nonempty) :
    sInf (weightedGeneralValues.{u} W hp.self_of_nhds (fun b => der (Pi.single b 1))) =
      sInf (weightedNagaokaValues W (state 0) (fun b => der (Pi.single b 1))) := by
  rw [general_finite_infimum hd hp ht hW]
  apply CEWeighted.finite_common_block_exactness d hsmall J hiso horth hsum (fun b => der (Pi.single b 1)) W hp.self_of_nhds _ hW hcρ hcD
    ((feasible_finite_iff_general hd hp ht hW).mpr hfeas)
  intro b
  let e : Label := Pi.single b 1
  have line : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const e
  have atzero : HasFDerivAt state der ((0:ℝ) • e) := by simpa using hd
  exact tangent_hermitian (atzero.comp_hasDerivAt 0 line)
    (line.continuousAt.tendsto.eventually (by simpa using hp))

end CEApprox
