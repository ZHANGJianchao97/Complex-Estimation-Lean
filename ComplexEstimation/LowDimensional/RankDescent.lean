import ComplexEstimation.LowDimensional.SpectralEndpoints
import ComplexEstimation.LowDimensional.WhitenPPT
import ComplexEstimation.Blocks.AuditInterface
import Mathlib.Analysis.Convex.Combination

noncomputable section
namespace CEPPT
open Matrix ComplexEstimation
open scoped Matrix ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix (n ⊕ n) (n ⊕ n) ℂ

def rankSum (Y : M) := Y.rank + (partialTranspose Y).rank

omit [DecidableEq n] in
theorem RankEndpoint.smaller {Y X : M} (h : RankEndpoint Y X) : rankSum X < rankSum Y := by
  obtain ⟨_,ha,hb,hh⟩ := h
  unfold rankSum
  omega

omit [Fintype n] [DecidableEq n] in
theorem point_real (Y H : M) (t : ℝ) : pointOnLine Y H t = Y + t • H := by
  ext i j
  change Y i j + (t : ℂ) * H i j = Y i j + t • H i j
  rw [Complex.real_smul]

/-- A strict two-point convex split from a raw high-rank PPT input, with no supplied direction. -/
theorem raw_ppt_convex_split (Y : M) (hp : IsPPT Y)
    (hd : (Fintype.card (n ⊕ n))^2+2 ≤ Y.rank^2+(partialTranspose Y).rank^2) :
    ∃ (A B : M) (a b : ℝ), 0 < a ∧ 0 < b ∧ a+b=1 ∧ Y = a • A + b • B ∧
      RankEndpoint Y A ∧ RankEndpoint Y B := by
  obtain ⟨H,_,_,_,l,u,hl,hu,ha,hb⟩ := raw_ppt_rank_endpoints Y hp hd
  let a := u/(u-l)
  let b := -l/(u-l)
  have hd' : 0 < u-l := by linarith
  have h1 : a+b=1 := by dsimp [a,b]; field_simp [hd'.ne']; ring
  have h0 : a*l+b*u=0 := by dsimp [a,b]; field_simp [hd'.ne']; ring
  refine ⟨pointOnLine Y H l,pointOnLine Y H u,a,b,div_pos hu hd',
    div_pos (neg_pos.mpr hl) hd',h1,?_,ha,hb⟩
  rw [point_real,point_real]
  calc
    Y = (a+b) • Y + (a*l+b*u) • H := by rw [h1,h0,one_smul,zero_smul,add_zero]
    _ = _ := by simp only [add_smul,smul_add,smul_smul]; abel

def terminalPPT : Set M := {Y | IsPPT Y ∧
  Y.rank^2 + (partialTranspose Y).rank^2 ≤ (Fintype.card (n ⊕ n))^2 + 1}

theorem ppt_mem_terminal_hull (Y : M) (hp : IsPPT Y) :
    Y ∈ convexHull ℝ (terminalPPT (n := n)) := by
  suffices h : ∀ k : ℕ, ∀ Z : M, rankSum Z = k → IsPPT Z →
      Z ∈ convexHull ℝ (terminalPPT (n := n)) from h _ Y rfl hp
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Z hk hZ
    by_cases hlow : Z.rank^2 + (partialTranspose Z).rank^2 ≤ (Fintype.card (n ⊕ n))^2 + 1
    · exact subset_convexHull ℝ _ ⟨hZ,hlow⟩
    obtain ⟨A,B,a,b,ha,hb,h1,he,hA,hB⟩ := raw_ppt_convex_split Z hZ (by omega)
    have hA' := ih _ (hk ▸ hA.smaller) A rfl hA.1
    have hB' := ih _ (hk ▸ hB.smaller) B rfl hB.1
    rw [he]
    exact (convex_iff_add_mem.mp (convex_convexHull ℝ _)) hA' hB' ha.le hb.le h1

/-- Finite convex decomposition into terminal PPT inputs on the same quantum space. -/
theorem finite_terminal_decomposition (Y : M) (hp : IsPPT Y) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (Z : Fin k → M), (∀ i, 0 ≤ w i) ∧
      ∑ i, w i = 1 ∧ (∀ i, Z i ∈ terminalPPT) ∧ (∑ i, w i • Z i) = Y := by
  obtain ⟨ι,fi,w,Z,hw,h1,hZ,he⟩ := mem_convexHull_iff_exists_fintype.mp (ppt_mem_terminal_hull Y hp)
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,w ∘ e,Z ∘ e,fun i => hw _,?_,fun i => hZ _,?_⟩
  · exact (e.sum_comp w).trans h1
  · exact (e.sum_comp (fun i => w i • Z i)).trans he

omit [DecidableEq n] in
theorem sep_real_smul {Y : M} (h : IsSEP Y) (c : ℝ) (hc : 0 ≤ c) : IsSEP (c • Y) := by
  obtain ⟨r,A,Q,hp,rfl⟩ := h
  refine ⟨r,fun k => c • A k,Q,fun k => ⟨(hp k).1.smul hc,(hp k).2⟩,?_⟩
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ext (i | i) (j | j) <;> simp [tensorBlock,Complex.real_smul,smul_eq_mul,mul_assoc]

/-- Induction reduces global sufficiency to a rank-bounded terminal condition. -/
theorem ppt_sep_of_terminal (hterm : ∀ Z ∈ terminalPPT (n := n), IsSEP Z)
    (Y : M) (hp : IsPPT Y) : IsSEP Y := by
  obtain ⟨k,w,Z,hw,_,hZ,he⟩ := finite_terminal_decomposition Y hp
  rw [← he]
  exact sep_finite_sum _ (fun i => sep_real_smul (hterm _ (hZ i)) _ (hw i))

abbrev Bip (d : ℕ) := Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ

theorem sep_dim_one_of_psd (Y : Bip 1) (hY : Y.PosSemidef) : IsSEP Y := by
  let f : Fin 2 → Fin 1 ⊕ Fin 1 := ![Sum.inl 0,Sum.inr 0]
  let A := Y.submatrix f f
  refine ⟨1,fun _ => A,fun _ => 1,fun _ => ⟨hY.submatrix f,Matrix.PosSemidef.one⟩,?_⟩
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [A,f,tensorBlock]

/-- The only terminal cases deferred by this checkpoint in dimensions two and three. -/
def SingularTerminal (d : ℕ) : Prop := ∀ Y : Bip d, Y ∈ terminalPPT →
  ¬ IsUnit Y.toBlocks₁₁ → IsSEP Y

theorem two_by_two_of_singular_terminal (h₂ : SingularTerminal 2)
    (Y : Bip 2) (hp : IsPPT Y) : IsSEP Y := by
  apply ppt_sep_of_terminal _ Y hp
  intro Z hz
  by_cases hi : IsUnit Z.toBlocks₁₁
  · apply ppt_small_rank_sep_of_unit_lead Z hz.1 hi
    have hb := hz.2
    norm_num [Fintype.card_sum] at hb ⊢
    by_contra! h
    have h1 : 3 ≤ Z.rank := h.1
    have h2 : 3 ≤ (partialTranspose Z).rank := h.2
    nlinarith only [Nat.mul_le_mul h1 h1,Nat.mul_le_mul h2 h2,hb]
  · exact h₂ Z hz hi

theorem two_by_three_of_singular_terminal (h₃ : SingularTerminal 3)
    (Y : Bip 3) (hp : IsPPT Y) : IsSEP Y := by
  apply ppt_sep_of_terminal _ Y hp
  intro Z hz
  by_cases hi : IsUnit Z.toBlocks₁₁
  · exact ppt_face_bound_sep_of_unit_lead Z hz.1 hi (by simpa [Fintype.card_sum] using hz.2)
  · exact h₃ Z hz hi

theorem low_dim_of_singular_terminals (h₂ : SingularTerminal 2) (h₃ : SingularTerminal 3) :
    LowDimPPTToSEP := by
  intro d hd Y hp
  have dd : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
  rcases dd with rfl | rfl | rfl | rfl
  · exact CEPPTAudit.sep_dim_zero Y
  · exact sep_dim_one_of_psd Y hp.1
  · exact two_by_two_of_singular_terminal h₂ Y hp
  · exact two_by_three_of_singular_terminal h₃ Y hp
end CEPPT