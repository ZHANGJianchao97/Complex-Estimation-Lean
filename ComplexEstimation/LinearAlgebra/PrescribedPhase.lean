import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 1200000
noncomputable section
namespace CEPPT
open Submodule Module Matrix
open scoped ComplexConjugate InnerProductSpace
abbrev V := EuclideanSpace ℂ (Fin 3)
local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem phase_on_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (h : finrank ℂ E = 1) (r s : E) (hrs : ‖r‖ = ‖s‖) :
    ∃ ν : ℂ, ‖ν‖ = 1 ∧ ν • r = s := by
  by_cases hr : r = 0
  · subst r
    have hs : s = 0 := norm_eq_zero.mp (by simpa using hrs.symm)
    exact ⟨1, norm_one, by simp [hs]⟩
  have htop := (finrank_eq_one_iff_of_nonzero (K := ℂ) r hr).mp h
  have hs : s ∈ span ℂ ({r} : Set E) := by rw [htop]; trivial
  obtain ⟨ν, hn⟩ := mem_span_singleton.mp hs
  refine ⟨ν, ?_, hn⟩
  rw [← hn, norm_smul] at hrs
  nlinarith [norm_pos_iff.mpr hr]

theorem phase_in_submodule (S : Submodule ℂ V) (h : finrank ℂ S = 1)
    (r s : V) (hr : r ∈ S) (hs : s ∈ S) (hn : ‖r‖ = ‖s‖) :
    ∃ ν : ℂ, ‖ν‖ = 1 ∧ ν • r = s := by
  obtain ⟨ν,hν,he⟩ := phase_on_line (E := S) h ⟨r,hr⟩ ⟨s,hs⟩ hn
  exact ⟨ν,hν,congrArg Subtype.val he⟩

theorem prescribed_phase (x y u v : V)
    (hxy : LinearIndependent ℂ ![x,y]) (hg : ⟪x,x⟫ = ⟪y,y⟫)
    (hx : ⟪x,v⟫ = ⟪u,y⟫) (hy : ⟪y,v⟫ = ⟪u,x⟫)
    (hn : ⟪u,u⟫ = ⟪v,v⟫) :
    ∃ ν z : ℂ, ‖ν‖ = 1 ∧ ν • u + z • y = v + (ν * conj z) • x := by
  let K := span ℂ ({x,y} : Set V)
  have hK : finrank ℂ K = 2 := by
    have e : Set.range ![x,y] = ({x,y} : Set V) := by
      ext t
      simp [or_comm]
    change finrank ℂ (span ℂ ({x,y} : Set V)) = 2
    rw [← e]
    exact finrank_span_eq_card hxy
  have hdim := finrank_add_finrank_orthogonal K
  have ht : finrank ℂ V = 3 := by simp [V]
  have hd : finrank ℂ Kᗮ = 1 := by omega
  have hxm : x ∈ K := subset_span (by simp)
  have hym : y ∈ K := subset_span (by simp)
  obtain ⟨p,hp,r,hr,hu⟩ := K.exists_add_mem_mem_orthogonal u
  obtain ⟨a,b,hab⟩ := mem_span_pair.mp hp
  subst p
  let q := conj b • x + conj a • y
  have hq : q ∈ K := K.add_mem (K.smul_mem _ hxm) (K.smul_mem _ hym)
  have hrx : ⟪r,x⟫ = 0 := by rw [← inner_conj_symm]; simp [hr x hxm]
  have hry : ⟪r,y⟫ = 0 := by rw [← inner_conj_symm]; simp [hr y hym]
  have hsx : ⟪x,v-q⟫ = 0 := by
    simp only [inner_sub_right, hx, hu, q, inner_add_right, inner_add_left,
      inner_smul_right, inner_smul_left, hry, hg]
    ring
  have hsy : ⟪y,v-q⟫ = 0 := by
    simp only [inner_sub_right, hy, hu, q, inner_add_right, inner_add_left,
      inner_smul_right, inner_smul_left, hrx, hg]
    ring
  have hs : v-q ∈ Kᗮ := by
    intro w hw
    obtain ⟨c,d,rfl⟩ := mem_span_pair.mp hw
    simp [inner_add_left, inner_smul_left, hsx, hsy]
  have hpq : ⟪a • x + b • y,a • x + b • y⟫ = ⟪q,q⟫ := by
    simp only [q, inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
      starRingEnd_apply, star_star, hg]
    ring
  have hpp := K.add_mem (K.smul_mem a hxm) (K.smul_mem b hym)
  have hpr := hr _ hpp
  have hqs := hs _ hq
  have hrp : ⟪r,a • x + b • y⟫ = 0 := by rw [← inner_conj_symm]; simp [hpr]
  have hsq : ⟪v-q,q⟫ = 0 := by rw [← inner_conj_symm]; simp [hqs]
  have hv : v = q + (v-q) := by abel
  have hin : ⟪r,r⟫ = ⟪v-q,v-q⟫ := by
    conv at hn => lhs; rw [hu]
    conv at hn => rhs; rw [hv]
    let p := a • x + b • y
    change ⟪p+r,p+r⟫ = ⟪q+(v-q),q+(v-q)⟫ at hn
    change ⟪p,r⟫ = 0 at hpr
    change ⟪r,p⟫ = 0 at hrp
    change ⟪p,p⟫ = ⟪q,q⟫ at hpq
    simpa only [inner_add_left, inner_add_right, hpr, hrp, hqs, hsq,
      zero_add, add_zero, hpq, add_right_inj] using hn
  have hnorm : ‖r‖ = ‖v-q‖ := by
    have e := congrArg (RCLike.re (K := ℂ)) hin
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ)] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
  obtain ⟨ν,hν,he⟩ := phase_in_submodule Kᗮ hd r (v-q) hr hs hnorm
  have hc : ν * conj ν = 1 := by rw [RCLike.mul_conj, hν]; norm_num
  refine ⟨ν,conj a - ν*b,hν,?_⟩
  rw [hu, smul_add, he]
  have hcoef : ν * conj (conj a - ν*b) = ν*a - conj b := by
    simp only [map_sub, map_mul, starRingEnd_apply, star_star] at hc ⊢
    linear_combination -(star b) * hc
  rw [hcoef]
  dsimp only [q]
  module
end CEPPT