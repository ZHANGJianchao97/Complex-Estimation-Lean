import ComplexEstimation.Approximation.SimpleApproximation

set_option autoImplicit false
noncomputable section
namespace CEApprox
open Matrix ComplexEstimation CEWeighted CEGeneral MeasureTheory Filter Topology Set
open scoped Matrix ComplexOrder MatrixOrder ENNReal
variable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]

def moments {r : ℕ} (T : CEGeneral.Op n) (z : Fin r → Label) (E : Fin r → CEGeneral.Op n) : Label :=
  fun j => realTrace (T * coordinateMoment z E j)

def responseMatrix {r : ℕ} (D : Fin 2 → CEGeneral.Op n) (z : Fin r → Label) (E : Fin r → CEGeneral.Op n) : Weight :=
  fun b => moments (D b) z E

def corrected {r : ℕ} (R : Weight) (m : Label) (z : Fin r → Label) : Fin r → Label :=
  fun k => mix (R⁻¹)ᵀ (z k - m)

theorem centered_moment {r : ℕ} (T : CEGeneral.Op n) (z : Fin r → Label) (E : Fin r → CEGeneral.Op n)
    (hs : ∑ k, E k = 1) (m : Label) (j : Fin 2) :
    moments T (fun k => z k - m) E j = moments T z E j - m j * realTrace T := by
  have hsum : ∑ k, realTrace (T * E k) = realTrace T := by
    unfold realTrace
    simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hs, Matrix.mul_one]
  simp only [moments, trace_coordinate, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]

theorem mix_moment {r : ℕ} (T : CEGeneral.Op n) (A : Weight) (z : Fin r → Label) (E : Fin r → CEGeneral.Op n)
    (j : Fin 2) : moments T (fun k => mix A (z k)) E j = mix A (moments T z E) j := by
  simp [moments, moment_mix, mix, realTrace, Matrix.mul_add, Matrix.trace_smul, Complex.real_smul]

/-- The inverse acts on the right of the response matrix since its rows index tangents. -/
theorem corrected_affine {r : ℕ} {ρ : CEGeneral.Op n} {D : Fin 2 → CEGeneral.Op n}
    (hρ : realTrace ρ = 1) (hD : ∀ b, realTrace (D b) = 0)
    (z : Fin r → Label) (E : Fin r → CEGeneral.Op n) (hs : ∑ k, E k = 1)
    (hi : (responseMatrix D z E).det ≠ 0) :
    affine ρ D (coordinateMoment (corrected (responseMatrix D z E) (moments ρ z E) z) E) := by
  let R := responseMatrix D z E
  let m := moments ρ z E
  let g := corrected R m z
  have mean (j) : moments ρ g E j = 0 := by
    rw [show moments ρ g E j = _ from mix_moment ρ (R⁻¹)ᵀ (fun k => z k - m) E j]
    simp [mix, centered_moment ρ z E hs, hρ, m]
  have resp (b j) : moments (D b) g E j = (1 : Weight) b j := by
    have h := congrArg (fun A : Weight => A b j) (Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hi))
    rw [show moments (D b) g E j = _ from mix_moment (D b) (R⁻¹)ᵀ (fun k => z k - m) E j]
    simp only [mix, centered_moment (D b) z E hs, hD, mul_zero, sub_zero, smul_eq_mul, Matrix.transpose_apply]
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using h
  exact ⟨mean 0,mean 1,by simpa using resp 0 0,by simpa using resp 0 1,
    by simpa using resp 1 0,by simpa using resp 1 1⟩

theorem inverse_limits {R : ℕ → Weight} (hR : Tendsto R atTop (𝓝 1)) :
    (∀ᶠ k in atTop, (R k).det ≠ 0) ∧ Tendsto (fun k => (R k)⁻¹) atTop (𝓝 1) := by
  have detlim : Tendsto (fun k => (R k).det) atTop (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, Matrix.det_one] using continuous_id.matrix_det.continuousAt.tendsto.comp hR
  refine ⟨detlim.eventually_ne one_ne_zero,?_⟩
  have hc : ContinuousAt Ring.inverse ((1 : Weight).det) := by
    simp
  simpa only [Function.comp_def, inv_one] using (continuousAt_matrix_inv (1:Weight) hc).tendsto.comp hR

theorem Approximation.correct {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → Label}
    {hf : ∀ j, MemLp (fun x => f x j) 2 μ} (A : Approximation f hf)
    {m : ℕ → Label} {R : ℕ → Weight} (hm : Tendsto m atTop (𝓝 0)) (hR : Tendsto R atTop (𝓝 1)) :
    ∃ B : Approximation f hf, B.partition = A.partition ∧
      (∀ k x, B.labels k ((B.partition k).code x) =
        corrected (R k) (m k) (A.labels k) ((A.partition k).code x)) := by
  let u (k : ℕ) (j : Fin 2) (x : Ω) := A.labels k ((A.partition k).code x) j
  let one : Ω → ℝ := fun _ => 1
  have hone : MemLp one 2 μ := memLp_const _
  let sub (k : ℕ) (j : Fin 2) := u k j - m k j • one
  have hs (k j) : MemLp (sub k j) 2 μ := (A.mem k j).sub (hone.const_smul _)
  have hsub (j) : Tendsto (fun k => (hs k j).toLp _) atTop (𝓝 ((hf j).toLp _)) := by
    have hh := (tendsto_pi_nhds.mp hm j).smul (tendsto_const_nhds (x := hone.toLp one))
    simpa only [Pi.zero_apply, zero_smul, sub_zero] using (A.converges j).sub hh
  let v (k : ℕ) (j : Fin 2) := (R k)⁻¹ 0 j • sub k 0 + (R k)⁻¹ 1 j • sub k 1
  have hv (k j) : MemLp (v k j) 2 μ :=
    ((hs k 0).const_smul _).add ((hs k 1).const_smul _)
  let z (k : ℕ) := corrected (R k) (m k) (A.labels k)
  have hz (k j) : (fun x => z k ((A.partition k).code x) j) = v k j := by
    funext x
    simp [z, corrected, mix, v, sub, u, one]
  have hmem (k j) : MemLp (fun x => z k ((A.partition k).code x) j) 2 μ := hz k j ▸ hv k j
  have hlim (j) : Tendsto (fun k => (hv k j).toLp _) atTop (𝓝 ((hf j).toLp _)) := by
    have entry (i j) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (inverse_limits hR).2 i) j
    have hh := ((entry 0 j).smul (hsub 0)).add ((entry 1 j).smul (hsub 1))
    fin_cases j <;> simpa [Matrix.one_apply] using hh
  refine ⟨⟨A.partition,z,hmem,?_⟩,rfl,fun _ _ => rfl⟩
  intro j
  apply (hlim j).congr
  intro k
  apply Lp.ext
  filter_upwards [(hv k j).coeFn_toLp,(hmem k j).coeFn_toLp] with x hx hy
  exact hx.trans ((congrFun (hz k j).symm x).trans hy.symm)

end CEApprox
