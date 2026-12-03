import ComplexEstimation.Measurement.ScalarResponse
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

set_option autoImplicit false
noncomputable section
namespace CEApprox
open Matrix ComplexEstimation CEWeighted CEGeneral MeasureTheory Filter Topology Set
open scoped Matrix ComplexOrder MatrixOrder Function
variable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]

/-- A finite measurable partition, numbered for the R28 finite strategy interface. -/
structure Cells (Ω : Type*) [MeasurableSpace Ω] where
  count : ℕ
  code : Ω → Fin count
  measurable_cell : ∀ k, MeasurableSet {x | code x = k}

def Cells.cell (P : Cells Ω) (k : Fin P.count) := {x | P.code x = k}
def Cells.effects (P : Cells Ω) (M : POVM Ω n) (k : Fin P.count) := M.effect (P.cell k)

theorem Cells.measurable (P : Cells Ω) (k : Fin P.count) : MeasurableSet (P.cell k) := P.measurable_cell k

theorem Cells.positive (P : Cells Ω) (M : POVM Ω n) (k) : (P.effects M k).PosSemidef :=
  M.positive _ (P.measurable k)

theorem Cells.normalized (P : Cells Ω) (M : POVM Ω n) : ∑ k, P.effects M k = 1 := by
  have hu : ⋃ k, P.cell k = univ := by ext x; simp [cell]
  have hd : Pairwise (Disjoint on P.cell) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.symm.trans hj)
  have h := M.effect.of_disjoint_iUnion P.measurable hd
  simpa only [hu, M.normalized, tsum_fintype, Cells.effects] using h.symm

theorem pair_cells (f : Fin 2 → SimpleFunc Ω ℝ) :
    ∃ (P : Cells Ω) (z : Fin P.count → Label), ∀ x j, z (P.code x) j = f j x := by
  classical
  let pair := (f 0).pair (f 1)
  let e := Fintype.equivFin (↑pair.range : Type)
  let code := fun x => e ⟨pair x, pair.mem_range_self x⟩
  have hm (k) : MeasurableSet {x | code x = k} := by
    convert pair.measurableSet_preimage {((e.symm k).val)} using 1
    ext x
    change e ⟨pair x, _⟩ = k ↔ pair x = (e.symm k).val
    rw [Equiv.apply_eq_iff_eq_symm_apply, Subtype.ext_iff]
  refine ⟨⟨_,code,hm⟩, fun k => ![(e.symm k).val.1,(e.symm k).val.2], ?_⟩
  intro x j
  fin_cases j <;> simp [code, pair, SimpleFunc.pair_apply]

theorem Cells.integral_label_mul (P : Cells Ω) (c : Fin P.count → ℝ)
    {μ : Measure Ω} {w : Ω → ℝ} (hw : Integrable w μ) :
    (∫ x, c (P.code x) * w x ∂μ) = ∑ k, c k * ∫ x in P.cell k, w x ∂μ := by
  classical
  have he (x) : c (P.code x) * w x =
      ∑ k, (P.cell k).indicator (fun y => c k * w y) x := by
    simp [cell, Set.indicator]
  simp_rw [he]
  rw [integral_finset_sum _ (fun k _ => (hw.const_mul _).indicator (P.measurable k))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_indicator (P.measurable k), integral_const_mul]

theorem Cells.integral_label (P : Cells Ω) (c : Fin P.count → ℝ)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    (∫ x, c (P.code x) ∂μ) = ∑ k, c k * μ.real (P.cell k) := by
  simpa using P.integral_label_mul c (μ := μ) (w := fun _ => (1:ℝ)) (integrable_const _)

theorem trace_coordinate {r : ℕ} (z : Fin r → Label) (M : Fin r → CEGeneral.Op n)
    (T : CEGeneral.Op n) (j : Fin 2) :
    realTrace (T * coordinateMoment z M j) = ∑ k, z k j * realTrace (T * M k) := by
  simp [coordinateMoment, realTrace, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_smul, Complex.real_smul]

theorem Cells.mean_eq (P : Cells Ω) (M : POVM Ω n) {ρ : CEGeneral.Op n} (hρ : ρ.PosSemidef)
    (z : Fin P.count → Label) (j : Fin 2) :
    realTrace (ρ * coordinateMoment z (P.effects M) j) = ∫ x, z (P.code x) j ∂M.law hρ := by
  rw [trace_coordinate, P.integral_label (fun k => z k j)]
  exact Finset.sum_congr rfl fun k _ => congrArg (z k j * ·) (M.law_apply hρ (P.measurable k)).symm

theorem Cells.response_eq (P : Cells Ω) (M : POVM Ω n) {μ : Measure Ω}
    (D : CEGeneral.Op n) {h : Ω → ℝ} (hi : Integrable h μ) (hd : μ.withDensityᵥ h = M.scalar D)
    (z : Fin P.count → Label) (j : Fin 2) :
    realTrace (D * coordinateMoment z (P.effects M) j) = ∫ x, z (P.code x) j * h x ∂μ := by
  rw [trace_coordinate, P.integral_label_mul (fun k => z k j) hi]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  exact (congrArg (fun σ : SignedMeasure Ω => σ (P.cell k)) hd.symm).trans
    (withDensityᵥ_apply hi (P.measurable k))

theorem Cells.risk_eq (P : Cells Ω) (M : POVM Ω n) {ρ : CEGeneral.Op n} (hρ : ρ.PosSemidef)
    (W : Weight) (z : Fin P.count → Label) :
    finiteRisk W ρ z (P.effects M) = ∫ x, quadratic W (z (P.code x)) ∂M.law hρ := by
  rw [P.integral_label (fun k => quadratic W (z k))]
  exact Finset.sum_congr rfl fun k _ => congrArg (quadratic W (z k) * ·) (M.law_apply hρ (P.measurable k)).symm

theorem Cells.null_tangent (P : Cells Ω) (M : POVM Ω n) {μ : Measure Ω} {D : CEGeneral.Op n}
    (hac : M.scalar D ≪ᵥ μ.toENNRealVectorMeasure) {k} (hk : μ (P.cell k) = 0) :
    realTrace (D * P.effects M k) = 0 :=
  hac (by rw [Measure.toENNRealVectorMeasure_apply_measurable (P.measurable k), hk])

end CEApprox
