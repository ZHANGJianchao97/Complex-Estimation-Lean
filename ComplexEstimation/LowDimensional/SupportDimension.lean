import ComplexEstimation.LinearAlgebra.NormalSpectrum
import ComplexEstimation.Cones.PPTCone
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace CEPPT
open Matrix Module ComplexEstimation
open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The intersection is counted over ℂ. Taking Hermitian real or imaginary parts preserves
    both support constraints and converts a complex traceless direction to a Hermitian one. -/
theorem traceless_direction_of_dimension
    (P Q : Submodule ℂ (Matrix n n ℂ))
    (hadj : ∀ Z ∈ P ⊓ Q, Zᴴ ∈ P ⊓ Q)
    (hd : (Fintype.card n)^2 + 2 ≤ finrank ℂ P + finrank ℂ Q) :
    ∃ H ∈ P ⊓ Q, H ≠ 0 ∧ H.IsHermitian ∧ H.trace = 0 := by
  let S := P ⊓ Q
  let T := (traceLinearMap n ℂ ℂ).comp S.subtype
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have hamb := Submodule.finrank_le (P ⊔ Q)
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one, ← pow_two] at hamb
  have hnull := LinearMap.finrank_range_add_finrank_ker T
  have htr := Submodule.finrank_le (LinearMap.range T)
  simp only [Module.finrank_self] at htr
  have hS : 2 ≤ finrank ℂ S := by dsimp only [S]; omega
  have hk : 0 < finrank ℂ (LinearMap.ker T) := by omega
  obtain ⟨z,hz⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := ↥(LinearMap.ker T))).mp hk
  let Z := z.val.val
  have hn : Z ≠ 0 := fun he => hz (Subtype.ext (Subtype.ext he))
  have ht : Z.trace = 0 := z.property
  have hm : Z ∈ S := z.val.property
  have hm' : Zᴴ ∈ S := hadj Z hm
  let A := (1/2 : ℂ) • (Z + Zᴴ)
  let B := (-Complex.I/2) • (Z - Zᴴ)
  have hAB : A + Complex.I • B = Z := cartesian_reconstruct Z
  by_cases ha : A = 0
  · have hb : B ≠ 0 := fun he => hn (by simpa [ha,he] using hAB.symm)
    exact ⟨B,S.smul_mem _ (S.sub_mem hm hm'),hb,cartesian_im_hermitian Z,
      by simp [B,trace_conjTranspose,ht]⟩
  · exact ⟨A,S.smul_mem _ (S.add_mem hm hm'),ha,cartesian_re_hermitian Z,
      by simp [A,trace_conjTranspose,ht]⟩

def frameMap {p m : Type*} [Fintype p] [Fintype m] (J : Matrix p m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix p p ℂ where
  toFun K := J*K*Jᴴ
  map_add' x y := by simp [Matrix.add_mul,Matrix.mul_add]
  map_smul' a x := by simp [Matrix.smul_mul,Matrix.mul_smul]

theorem frameMap_injective {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (J : Matrix p m ℂ) (hJ : Jᴴ*J = 1) : Function.Injective (frameMap J) := by
  have cancel (K : Matrix m m ℂ) : Jᴴ * frameMap J K * J = K := by
    change Jᴴ * (J*K*Jᴴ) * J = K
    calc
      _ = (Jᴴ*J) * K * (Jᴴ*J) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hJ]
  intro K L h
  rw [← cancel K, ← cancel L,h]

def ptLinear : Matrix (n ⊕ n) (n ⊕ n) ℂ →ₗ[ℂ] Matrix (n ⊕ n) (n ⊕ n) ℂ where
  toFun := partialTranspose
  map_add' := partialTranspose_add
  map_smul' := partialTranspose_smul

omit [Fintype n] [DecidableEq n] in
theorem pt_adjoint (Y : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    partialTranspose Yᴴ = (partialTranspose Y)ᴴ := by
  ext (i | i) (j | j) <;> rfl

/-- Given orthonormal support frames of sizes r,s, the high-rank inequality produces
    a nonzero traceless Hermitian matrix lying in both prescribed support spaces. -/
theorem simultaneous_frame_direction {r s : ℕ}
    (U : Matrix (n ⊕ n) (Fin r) ℂ) (V : Matrix (n ⊕ n) (Fin s) ℂ)
    (hU : Uᴴ*U = 1) (hV : Vᴴ*V = 1)
    (hd : (Fintype.card (n ⊕ n))^2 + 2 ≤ r^2+s^2) :
    ∃ H : Matrix (n ⊕ n) (n ⊕ n) ℂ, H ≠ 0 ∧ H.IsHermitian ∧ H.trace = 0 ∧
      (∃ K, U*K*Uᴴ = H) ∧ (∃ L, V*L*Vᴴ = partialTranspose H) := by
  let P := LinearMap.range (frameMap U)
  let G := ptLinear.comp (frameMap V)
  let Q := LinearMap.range G
  have hP : finrank ℂ P = r^2 := by
    dsimp only [P]
    rw [LinearMap.finrank_range_of_inj (frameMap_injective U hU)]
    simp [Module.finrank_matrix,pow_two]
  have hi : Function.Injective G := by
    intro X Y h
    apply frameMap_injective V hV
    simpa only [G,LinearMap.comp_apply,ptLinear,LinearMap.coe_mk,AddHom.coe_mk,
      partialTranspose_involutive] using congrArg partialTranspose h
  have hQ : finrank ℂ Q = s^2 := by
    dsimp only [Q]
    rw [LinearMap.finrank_range_of_inj hi]
    simp [Module.finrank_matrix,pow_two]
  have hadj (Z) (hz : Z ∈ P ⊓ Q) : Zᴴ ∈ P ⊓ Q := by
    obtain ⟨⟨K,hk⟩,⟨L,hl⟩⟩ := hz
    constructor
    · refine ⟨Kᴴ,?_⟩
      rw [← hk]
      simp [frameMap,conjTranspose_mul,Matrix.mul_assoc]
    · refine ⟨Lᴴ,?_⟩
      rw [← hl]
      change partialTranspose (V*Lᴴ*Vᴴ) = (partialTranspose (V*L*Vᴴ))ᴴ
      rw [← pt_adjoint]
      simp [conjTranspose_mul,Matrix.mul_assoc]
  obtain ⟨H,hm,hn,hh,ht⟩ := traceless_direction_of_dimension P Q hadj (by simpa [hP,hQ] using hd)
  obtain ⟨⟨K,hk⟩,⟨L,hl⟩⟩ := hm
  refine ⟨H,hn,hh,ht,⟨K,hk⟩,L,?_⟩
  rw [← hl]
  exact (partialTranspose_involutive _).symm
end CEPPT