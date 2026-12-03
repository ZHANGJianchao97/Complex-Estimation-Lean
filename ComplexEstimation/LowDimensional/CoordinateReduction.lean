import ComplexEstimation.LowDimensional.ScalarPivot

noncomputable section
namespace CEPPT
open Matrix ComplexEstimation
open scoped Matrix ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "H" => Matrix (n ⊕ n) (n ⊕ n) ℂ

/-- A zero leading diagonal coordinate for both positive matrices isolates a bottom-only pivot. -/
theorem common_coordinate_pivot (Y : H) (hp : IsPPT Y) (i : n)
    (hi : Y (.inl i) (.inl i) = 0) :
    ∃ (Z : H) (P : Matrix (Fin 2) (Fin 2) ℂ) (Q : Matrix n n ℂ),
      IsPPT Z ∧ P.PosSemidef ∧ Q.PosSemidef ∧ Y = tensorBlock P Q + Z ∧
      Z.col (.inl i) = 0 ∧ Z.col (.inr i) = 0 := by
  let g : n ⊕ n := .inl i
  let f : n ⊕ n := .inr i
  let T := partialTranspose Y
  have hg : Y.col g = 0 := psd_column_at_zero Y hp.1 g hi
  have hg' : T.col g = 0 := psd_column_at_zero T hp.2 g hi
  have htop (j : n) : Y (.inl j) f = 0 := congrFun hg' (.inr j)
  have hw : T.col f = Y.col f := by
    funext j
    cases j with
    | inl j => exact (congrFun hg (.inr j)).trans (htop j).symm
    | inr j => rfl
  have hs : pivotTerm T f = pivotTerm Y f := by
    have hf : T f f = Y f f := rfl
    simp only [pivotTerm,row_eq_star_col T hp.2.isHermitian,row_eq_star_col Y hp.1.isHermitian,hw,hf]
  let v : n → ℂ := fun j => Y (.inr j) f
  let p : Fin 2 → ℂ := ![0,1]
  let P := vecMulVec p (star p)
  let Q := (Y f f)⁻¹ • vecMulVec v (star v)
  have hP : P.PosSemidef := posSemidef_vecMulVec_self_star _
  have hα := pivot_nonneg Y hp.1 f
  have hinv : 0 ≤ (Y f f)⁻¹ := by
    have hr := RCLike.nonneg_iff.mp hα
    have he : Y f f = ((Y f f).re : ℂ) := Complex.ext rfl (by simpa using hr.2)
    rw [he,← Complex.ofReal_inv]
    exact_mod_cast inv_nonneg.mpr hr.1
  have hQ : Q.PosSemidef := (posSemidef_vecMulVec_self_star v).smul hinv
  have he : pivotTerm Y f = tensorBlock P Q := by
    rw [pivotTerm,row_eq_star_col Y hp.1.isHermitian]
    ext (a|a) (b|b) <;> simp [tensorBlock,P,p,Q,v,vecMulVec_apply,htop]
  have hsym : Pᵀ = P := by ext a b; fin_cases a <;> fin_cases b <;> simp [P,p,transpose_apply]
  let Z := Y-pivotTerm Y f
  have hpt : partialTranspose Z = T-pivotTerm T f := by
    rw [hs]
    change ptLinear (Y-pivotTerm Y f) = partialTranspose Y-pivotTerm Y f
    rw [map_sub,he]
    change partialTranspose Y - partialTranspose (tensorBlock P Q) = _
    rw [partialTranspose_tensorBlock,hsym]
  refine ⟨Z,P,Q,⟨pivot_residual_psd Y hp.1 f,hpt ▸ pivot_residual_psd T hp.2 f⟩,hP,hQ,?_,?_,pivot_column Y hp.1 f⟩
  · rw [← he]; dsimp only [Z]; abel
  · have hfg : Y f g = 0 := congrFun hg f
    funext j
    change Y j g - (Y f f)⁻¹ * (Y j f * Y f g) = 0
    rw [hfg,show Y j g = 0 from congrFun hg j]
    ring

def omitColumn {d : ℕ} (i : Fin (d+1)) : Matrix (Fin (d+1)) (Fin d) ℂ :=
  fun a k => if a = i.succAbove k then 1 else 0

theorem omitColumn_projection {d : ℕ} (i : Fin (d+1)) :
    omitColumn i * (omitColumn i)ᴴ = diagonal (fun a => if a=i then 0 else 1) := by
  ext a b
  refine i.succAboveCases ?_ (fun a => ?_) a <;> refine i.succAboveCases ?_ (fun b => ?_) b
  all_goals simp [omitColumn,Matrix.mul_apply,conjTranspose_apply,diagonal_apply,Fin.succAbove_ne,
    Fin.ne_succAbove]

theorem reconstruct_omitted {d : ℕ} (Z : Bip (d+1)) (hp : Z.PosSemidef) (i : Fin (d+1))
    (hl : Z.col (.inl i)=0) (hr : Z.col (.inr i)=0) :
    embedQuantum (omitColumn i) (embedQuantum (omitColumn i)ᴴ Z) = Z := by
  let cut (j : Fin (d+1) ⊕ Fin (d+1)) := j = .inl i ∨ j = .inr i
  let mask (j : Fin (d+1) ⊕ Fin (d+1)) : ℂ := if cut j then 0 else 1
  have ha : auxiliaryLift (diagonal (fun a => if a=i then (0:ℂ) else 1)) = diagonal mask := by
    ext (a|a) (b|b) <;> by_cases h : a=b <;> simp [auxiliaryLift,mask,cut,h]
  have hc (x y) (hy : cut y) : Z x y = 0 := by
    rcases hy with rfl | rfl
    · exact congrFun hl x
    · exact congrFun hr x
  have hrow (x y) (hx : cut x) : Z x y = 0 := by
    rw [← hp.isHermitian.eq,conjTranspose_apply,hc y x hx,star_zero]
  rw [embedQuantum_compression,omitColumn_projection,ha]
  ext x y
  rw [mul_diagonal,diagonal_mul]
  by_cases hx : cut x
  · simp [mask,hx,hrow x y hx]
  · by_cases hy : cut y
    · simp [mask,hy,hc x y hy]
    · simp [mask,hx,hy]

theorem sep_of_zero_lead_coordinate {d : ℕ}
    (lower : ∀ X : Bip d, IsPPT X → IsSEP X)
    (Y : Bip (d+1)) (hp : IsPPT Y) (i : Fin (d+1)) (hi : Y (.inl i) (.inl i)=0) : IsSEP Y := by
  obtain ⟨Z,P,Q,hZ,hP,hQ,hY,hl,hr⟩ := common_coordinate_pivot Y hp i hi
  let J := omitColumn i
  have h := sep_quantum_embedding J (lower _ (embedQuantum_ppt Jᴴ hZ))
  rw [reconstruct_omitted Z hZ.1 i hl hr] at h
  rw [hY]
  exact sep_add_product h P Q hP hQ
end CEPPT