import ComplexEstimation.Blocks.ProjectionPartition

set_option autoImplicit false
noncomputable section
universe u v
namespace CETheorem
open Matrix ComplexEstimation CEWeighted CEGeneral CEApprox CEProjection Filter Topology Set
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A finite feasible measurement and its estimators can be kept for every weight. -/
theorem finite_feasible_change_weight {ρ : CEGeneral.Op n} {D : Fin 2 → CEGeneral.Op n}
    (U W : Weight) (hf : (weightedFiniteValues U ρ D).Nonempty) :
    (weightedFiniteValues W ρ D).Nonempty := by
  obtain ⟨_,r,z,E,he,hs,ha,rfl⟩ := hf
  exact ⟨finiteRisk W ρ z E,r,z,E,he,hs,ha,rfl⟩

/-- General feasibility is independent of positive weight and outcome universe:
a finite witness embeds discretely in every outcome universe. -/
theorem general_feasible_change_weight {state : Label → CEGeneral.Op n} {der : Label →L[ℝ] CEGeneral.Op n}
    (hd : HasFDerivAt state der 0) (hp : ∀ᶠ x in 𝓝 0, (state x).PosSemidef)
    (ht : ∀ᶠ x in 𝓝 0, (state x).trace = 1) {U W : Weight} (hU : U.PosDef) (hW : W.PosDef)
    (hf : (weightedGeneralValues.{v} U hp.self_of_nhds (fun b => der (Pi.single b 1))).Nonempty) :
    (weightedGeneralValues.{u} W hp.self_of_nhds (fun b => der (Pi.single b 1))).Nonempty :=
  (feasible_finite_iff_general hd hp ht hW).mp (finite_feasible_change_weight U W
    ((feasible_finite_iff_general hd hp ht hU).mpr hf))

/-- Integrated v2, Theorem 4.1, in finite-dimensional orthonormal coordinates.
The input consists of the common projections themselves and feasibility at identity
weight. The two arbitrary outcome universes may be chosen independently. -/
theorem theorem_4_1 {κ : Type*} [Fintype κ] (P : κ → CEGeneral.Op n)
    (hH : ∀ s, (P s).IsHermitian) (hP : ∀ s, P s * P s = P s)
    (horth : ∀ s t, s ≠ t → P s * P t = 0) (hsum : ∑ s, P s = 1)
    (hsmall : ∀ s, (P s).rank ≤ 3)
    {Θ : Set Label} (hopen : IsOpen Θ) (h0 : 0 ∈ Θ)
    {state : Label → CEGeneral.Op n} {der : Label →L[ℝ] CEGeneral.Op n}
    (hd : HasFDerivWithinAt state der Θ 0) (hp : ∀ x ∈ Θ, (state x).PosSemidef)
    (ht : ∀ x ∈ Θ, (state x).trace = 1)
    (hcρ : ∀ s, Commute (P s) (state 0)) (hcD : ∀ s b, Commute (P s) (der (Pi.single b 1)))
    (hfeas : (weightedGeneralValues.{v} 1 (hp 0 h0) (fun b => der (Pi.single b 1))).Nonempty) :
    ∀ W : Weight, W.PosDef →
      sInf (weightedGeneralValues.{u} W (hp 0 h0) (fun b => der (Pi.single b 1))) =
        sInf (weightedNagaokaValues W (state 0) (fun b => der (Pi.single b 1))) := by
  classical
  intro W hW
  have hn := hopen.mem_nhds h0
  have hm := hd.hasFDerivAt hn
  have pos : ∀ᶠ x in 𝓝 0, (state x).PosSemidef := by filter_upwards [hn] with x hx using hp x hx
  have tr : ∀ᶠ x in 𝓝 0, (state x).trace = 1 := by filter_upwards [hn] with x hx using ht x hx
  obtain ⟨J,hJ,hJJ,ho,hnorm⟩ := partition_isometries P hH hP horth hsum
  let e := (Fintype.equivFin κ).symm
  apply general_common_block_isometries (fun s => (P (e s)).rank) (fun s => hsmall (e s))
    (fun s => J (e s)) (fun s => hJ (e s))
    (fun s t hst => ho (e s) (e t) (e.injective.ne hst))
    ((e.sum_comp (fun s => J s * (J s)ᴴ)).trans hnorm) hm pos tr hW
  · intro s
    rw [hJJ]
    exact (hcρ _).symm
  · intro b s
    rw [hJJ]
    exact (hcD _ _).symm
  · exact general_feasible_change_weight hm pos tr Matrix.PosDef.one hW hfeas

end CETheorem
