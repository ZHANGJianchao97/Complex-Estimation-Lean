import ComplexEstimation.Weighted.WeightedWhitening
import Mathlib.MeasureTheory.VectorMeasure.Basic

set_option autoImplicit false
noncomputable section
namespace CEGeneral
open Matrix ComplexEstimation MeasureTheory Filter Set Topology
open scoped Matrix ComplexOrder MatrixOrder Function
variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

/-- Normalized matrix-valued POVM in finite dimension, using the product topology. -/
structure POVM (Ω n : Type*) [MeasurableSpace Ω] [Fintype n] [DecidableEq n] where
  effect : VectorMeasure Ω (Matrix n n ℂ)
  positive : ∀ s, MeasurableSet s → (effect s).PosSemidef
  normalized : effect univ = 1

/-- Entrywise weak countable additivity is sufficient to construct the bundled measure.
Nonmeasurable sets are extended by zero as required by VectorMeasure. -/
def POVM.ofWeak (F : (s : Set Ω) → MeasurableSet s → Matrix n n ℂ)
    (hp : ∀ s hs, (F s hs).PosSemidef) (h1 : F univ MeasurableSet.univ = 1)
    (hweak : ∀ (s : ℕ → Set Ω) (hs : ∀ k, MeasurableSet (s k)),
      Pairwise (Disjoint on s) → ∀ i j, HasSum (fun k => F (s k) (hs k) i j)
        (F (⋃ k, s k) (MeasurableSet.iUnion hs) i j)) : POVM Ω n := by
  classical
  have hzero : F ∅ MeasurableSet.empty = 0 := by
    ext i j
    exact (summable_const_iff (β := ℕ) _).mp
      (hweak (fun _ => ∅) (fun _ => MeasurableSet.empty) (fun _ _ _ => by simp) i j).summable
  let E : Set Ω → Matrix n n ℂ := fun s => if hs : MeasurableSet s then F s hs else 0
  refine ⟨⟨E, by simp [E, hzero], fun _ hs => by simp [E, hs], ?_⟩, ?_, ?_⟩
  · intro s hs hd
    change HasSum (fun k => E (s k)) (E (⋃ k, s k))
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [HasSum, E, hs, MeasurableSet.iUnion hs, Matrix.sum_apply] using hweak s hs hd i j
  · intro s hs
    simpa [E, hs] using hp s hs
  · simpa [E] using h1

/-- Weak-operator countable additivity tested on arbitrary vectors implies the
coordinate version by specializing to the two standard basis vectors. -/
def POVM.ofWeakOperator (F : (s : Set Ω) → MeasurableSet s → Matrix n n ℂ)
    (hp : ∀ s hs, (F s hs).PosSemidef) (h1 : F univ MeasurableSet.univ = 1)
    (hw : ∀ (s : ℕ → Set Ω) (hs : ∀ k, MeasurableSet (s k)),
      Pairwise (Disjoint on s) → ∀ u v : n → ℂ,
      HasSum (fun k => star u ⬝ᵥ (F (s k) (hs k) *ᵥ v))
        (star u ⬝ᵥ (F (⋃ k, s k) (MeasurableSet.iUnion hs) *ᵥ v))) : POVM Ω n :=
  ofWeak F hp h1 (fun s hs hd i j => by
    simpa only [Matrix.mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct,
      one_mul, Matrix.col_apply] using hw s hs hd (Pi.single i 1) (Pi.single j 1))

theorem POVM.ofWeakOperator_apply (F : (s : Set Ω) → MeasurableSet s → Matrix n n ℂ)
    (hp h1 hw) {s : Set Ω} (hs : MeasurableSet s) :
    (POVM.ofWeakOperator F hp h1 hw).effect s = F s hs := by
  classical
  change (if h : MeasurableSet s then F s h else 0) = _
  rw [dif_pos hs]

/-- The real trace pairing gives a signed scalar measure for every matrix. -/
def POVM.scalar (M : POVM Ω n) (T : Matrix n n ℂ) : SignedMeasure Ω :=
  M.effect.mapRange
    { toFun := fun F => realTrace (T * F)
      map_zero' := by simp [realTrace]
      map_add' := by intro A B; simp [realTrace, Matrix.mul_add] }
    (continuous_realTrace.comp (continuous_const.mul continuous_id))

theorem POVM.scalar_apply (M : POVM Ω n) (T : Matrix n n ℂ) (s : Set Ω) :
    M.scalar T s = realTrace (T * M.effect s) := rfl

theorem POVM.scalar_univ (M : POVM Ω n) (T : Matrix n n ℂ) :
    M.scalar T univ = realTrace T := by rw [M.scalar_apply, M.normalized, Matrix.mul_one]

theorem POVM.scalar_nonneg (M : POVM Ω n) {T : Matrix n n ℂ} (hT : T.PosSemidef) :
    0 ≤[univ] M.scalar T := by
  apply (VectorMeasure.le_restrict_univ_iff_le _ _).mpr
  apply VectorMeasure.le_iff.mpr
  intro s hs
  exact realTrace_product_nonneg hT (M.positive s hs)

/-- Positive specialization, with the original physical normalization. -/
def POVM.law (M : POVM Ω n) {T : Matrix n n ℂ} (hT : T.PosSemidef) : Measure Ω :=
  (M.scalar T).toMeasureOfZeroLE univ MeasurableSet.univ (M.scalar_nonneg hT)

instance (M : POVM Ω n) {T : Matrix n n ℂ} (hT : T.PosSemidef) : IsFiniteMeasure (M.law hT) := by
  unfold POVM.law
  infer_instance

theorem POVM.law_apply (M : POVM Ω n) {T : Matrix n n ℂ} (hT : T.PosSemidef)
    {s : Set Ω} (hs : MeasurableSet s) :
    (M.law hT).real s = realTrace (T * M.effect s) := by
  simpa only [POVM.law, univ_inter] using (M.scalar T).toMeasureOfZeroLE_real_apply
    (M.scalar_nonneg hT) MeasurableSet.univ hs

theorem POVM.law_univ (M : POVM Ω n) {T : Matrix n n ℂ} (hT : T.PosSemidef) :
    (M.law hT).real univ = realTrace T := by rw [M.law_apply hT MeasurableSet.univ, M.normalized, Matrix.mul_one]

end CEGeneral
