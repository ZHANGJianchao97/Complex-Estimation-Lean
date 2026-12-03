import ComplexEstimation.Theorem41

set_option autoImplicit false
noncomputable section
universe u v
open Matrix ComplexEstimation CEWeighted CEGeneral CEApprox CEProjection CETheorem Filter Topology Set
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

#check CEProjection.range_isometry
#print axioms CEProjection.range_isometry
#check CEProjection.partition_isometries
#print axioms CEProjection.partition_isometries
#check CETheorem.finite_feasible_change_weight
#print axioms CETheorem.finite_feasible_change_weight
#check CETheorem.general_feasible_change_weight
#print axioms CETheorem.general_feasible_change_weight
#check CETheorem.theorem_4_1
#print axioms CETheorem.theorem_4_1
#check CEApprox.finite_subset_general
#print axioms CEApprox.finite_subset_general
#check CEApprox.general_subset_closure_finite
#print axioms CEApprox.general_subset_closure_finite
#check CEApprox.general_finite_infimum
#print axioms CEApprox.general_finite_infimum
#check CEApprox.finite_strategy_sequence
#print axioms CEApprox.finite_strategy_sequence
#check CEApprox.general_common_block_isometries
#print axioms CEApprox.general_common_block_isometries
#check CEGeneral.POVM.coordinate_score
#print axioms CEGeneral.POVM.coordinate_score
#check CEWeighted.finite_common_block_exactness
#print axioms CEWeighted.finite_common_block_exactness
#check CEPPT.finite_common_block_exactness
#print axioms CEPPT.finite_common_block_exactness

/-- The range construction on the zero projection has no columns. -/
example {n : Type*} [Fintype n] [DecidableEq n] :
    ∃ J : Matrix n (Fin 0) ℂ, Jᴴ * J = 1 ∧ J * Jᴴ = 0 := by
  have h : (0 : CEGeneral.Op n).rank = 0 := Matrix.rank_zero
  exact (congrArg (fun d : ℕ => ∃ J : Matrix n (Fin d) ℂ, Jᴴ * J = 1 ∧ J * Jᴴ = 0) h).mp
    (range_isometry (0 : CEGeneral.Op n) Matrix.isHermitian_zero (by simp))

/-- A dimension-one identity projection produces an isometry with one column. -/
example : ∃ J : Matrix (Fin 1) (Fin 1) ℂ, Jᴴ * J = 1 ∧ J * Jᴴ = 1 := by
  have h : (1 : CEGeneral.Op (Fin 1)).rank = 1 := Matrix.rank_one.trans (Fintype.card_fin _)
  exact (congrArg (fun d : ℕ => ∃ J : Matrix (Fin 1) (Fin d) ℂ, Jᴴ * J = 1 ∧ J * Jᴴ = 1) h).mp
    (range_isometry (1 : CEGeneral.Op (Fin 1)) Matrix.isHermitian_one (by simp))

/-- Test the whole partition, retaining a zero block alongside the one-dimensional identity. -/
example :
    let P : Fin 2 → CEGeneral.Op (Fin 1) := ![1,0]
    ∃ J : (s : Fin 2) → Matrix (Fin 1) (Fin (P s).rank) ℂ,
      (∀ s, (J s)ᴴ * J s = 1) ∧ (∀ s, J s * (J s)ᴴ = P s) ∧
      (∀ s t, s ≠ t → (J s)ᴴ * J t = 0) ∧ (∑ s, J s * (J s)ᴴ = 1) := by
  dsimp only
  apply partition_isometries
  · intro s
    fin_cases s
    · exact Matrix.isHermitian_one
    · exact Matrix.isHermitian_zero
  · intro s
    fin_cases s <;> simp
  · intro s t h
    fin_cases s <;> fin_cases t <;> simp_all
  · simp [Fin.sum_univ_two]

/-- One common block on a two-dimensional model. This consumes the actual final
theorem with feasibility in universe v and risks in universe u. -/
example {Θ : Set Label} (hopen : IsOpen Θ) (h0 : 0 ∈ Θ)
    {state : Label → CEGeneral.Op (Fin 2)} {der : Label →L[ℝ] CEGeneral.Op (Fin 2)}
    (hd : HasFDerivWithinAt state der Θ 0) (hp : ∀ x ∈ Θ, (state x).PosSemidef)
    (ht : ∀ x ∈ Θ, (state x).trace = 1)
    (hf : (weightedGeneralValues.{v} 1 (hp 0 h0) (fun b => der (Pi.single b 1))).Nonempty)
    (W : Weight) (hW : W.PosDef) :
    sInf (weightedGeneralValues.{u} W (hp 0 h0) (fun b => der (Pi.single b 1))) =
      sInf (weightedNagaokaValues W (state 0) (fun b => der (Pi.single b 1))) := by
  apply theorem_4_1 (fun _ : Unit => (1 : CEGeneral.Op (Fin 2))) (fun _ => Matrix.isHermitian_one)
    (by simp) (fun s t h => (h (Subsingleton.elim s t)).elim) (by simp)
    (fun _ => by simp) hopen h0 hd hp ht (fun _ => Commute.one_left _)
    (fun _ _ => Commute.one_left _) hf W hW

/-- In dimension one, unit trace makes the model locally constant. The
two-parameter LU feasibility premise is then impossible. -/
example {state : Label → CEGeneral.Op (Fin 1)} {der : Label →L[ℝ] CEGeneral.Op (Fin 1)}
    (hd : HasFDerivAt state der 0) (hp : ∀ᶠ x in 𝓝 0, (state x).PosSemidef)
    (ht : ∀ᶠ x in 𝓝 0, (state x).trace = 1) :
    ¬ (weightedGeneralValues.{u} 1 hp.self_of_nhds (fun b => der (Pi.single b 1))).Nonempty := by
  have he : (fun _ : Label => (1 : CEGeneral.Op (Fin 1))) =ᶠ[𝓝 0] state := by
    filter_upwards [ht] with x hx
    ext i j
    fin_cases i
    fin_cases j
    simpa [Matrix.trace] using hx.symm
  have hz : der = 0 := (hd.congr_of_eventuallyEq he).unique (hasFDerivAt_const _ _)
  intro h
  obtain ⟨_,r,z,E,_,_,ha,_⟩ := (feasible_finite_iff_general hd hp ht Matrix.PosDef.one).mpr h
  have hbad := ha.2.2.1
  simp [hz,realTrace] at hbad
