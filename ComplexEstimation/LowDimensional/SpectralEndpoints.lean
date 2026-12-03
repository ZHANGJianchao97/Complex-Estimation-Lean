import ComplexEstimation.LowDimensional.SupportPencil

noncomputable section
namespace CEPPT
open Matrix ComplexEstimation
open scoped Matrix ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix (n ⊕ n) (n ⊕ n) ℂ

def pointOnLine (Y H : M) (t : ℝ) := Y + (t : ℂ) • H

omit [Fintype n] [DecidableEq n] in
theorem point_pt (Y H : M) (t : ℝ) :
    partialTranspose (pointOnLine Y H t) = pointOnLine (partialTranspose Y) (partialTranspose H) t := by
  classical
  unfold pointOnLine
  ext (i | i) (j | j) <;> rfl

/-- At a feasible endpoint neither support grows and at least one rank is strictly smaller. -/
def RankEndpoint (Y X : M) : Prop :=
  IsPPT X ∧ X.rank ≤ Y.rank ∧ (partialTranspose X).rank ≤ (partialTranspose Y).rank ∧
    (X.rank < Y.rank ∨ (partialTranspose X).rank < (partialTranspose Y).rank)

omit [DecidableEq n] in
theorem endpoint_of_weights (Y H : M)
    (P : SpectralPencil Y H Y.rank)
    (Q : SpectralPencil (partialTranspose Y) (partialTranspose H) (partialTranspose Y).rank)
    (t : ℝ) (hP : ∀ i, 0 ≤ 1+t*P.values i) (hQ : ∀ i, 0 ≤ 1+t*Q.values i)
    (hz : (∃ i, 1+t*P.values i=0) ∨ (∃ j, 1+t*Q.values j=0)) :
    RankEndpoint Y (pointOnLine Y H t) := by
  have pp := point_pt Y H t
  unfold RankEndpoint IsPPT
  rw [pp]
  refine ⟨⟨P.psd t hP,Q.psd t hQ⟩,P.rank_le t,Q.rank_le t,?_⟩
  rcases hz with ⟨i,hi⟩ | ⟨j,hj⟩
  · exact Or.inl (P.rank_lt t i hi)
  · exact Or.inr (Q.rank_lt t j hj)

theorem reciprocal_weight (c x : ℝ) (hc : c ≠ 0) :
    1 + (-(1/c))*x = (c-x)/c := by field_simp; ring

omit [DecidableEq n] in
/-- Each extremum of the combined spectrum may belong to either support. -/
theorem spectral_ppt_endpoints (Y H : M) (hn : H ≠ 0) (ht : H.trace = 0)
    (P : SpectralPencil Y H Y.rank)
    (Q : SpectralPencil (partialTranspose Y) (partialTranspose H) (partialTranspose Y).rank) :
    ∃ l u : ℝ, l < 0 ∧ 0 < u ∧ RankEndpoint Y (pointOnLine Y H l) ∧
      RankEndpoint Y (pointOnLine Y H u) := by
  classical
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := P.both_signs hn ht
  let f := Sum.elim P.values Q.values
  have hne : (Finset.univ : Finset (Fin Y.rank ⊕ Fin (partialTranspose Y).rank)).Nonempty :=
    ⟨.inl i,Finset.mem_univ _⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ f hne
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ f hne
  have ha' (k) := ha k (Finset.mem_univ k)
  have hb' (k) := hb k (Finset.mem_univ k)
  have ha0 : f a < 0 := lt_of_le_of_lt (ha' (.inl i)) hi
  have hb0 : 0 < f b := lt_of_lt_of_le hj (hb' (.inl j))
  let l := -(1/f b)
  let u := -(1/f a)
  have hL (k) : 0 ≤ 1+l*f k := by
    dsimp only [l]
    rw [reciprocal_weight _ _ hb0.ne']
    exact div_nonneg (sub_nonneg.mpr (hb' k)) hb0.le
  have hU (k) : 0 ≤ 1+u*f k := by
    dsimp only [u]
    rw [reciprocal_weight _ _ ha0.ne]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (ha' k)) ha0.le
  have eqL : 1+l*f b=0 := by dsimp only [l]; rw [reciprocal_weight _ _ hb0.ne']; simp
  have eqU : 1+u*f a=0 := by dsimp only [u]; rw [reciprocal_weight _ _ ha0.ne]; simp
  have split (k) (t : ℝ) (h : 1+t*f k=0) :
      (∃ i, 1+t*P.values i=0) ∨ (∃ j, 1+t*Q.values j=0) := by
    cases k with
    | inl i => exact Or.inl ⟨i,h⟩
    | inr j => exact Or.inr ⟨j,h⟩
  exact ⟨l,u,neg_neg_of_pos (one_div_pos.mpr hb0),neg_pos.mpr (one_div_neg.mpr ha0),
    endpoint_of_weights Y H P Q l (fun i => hL (.inl i)) (fun i => hL (.inr i)) (split b l eqL),
    endpoint_of_weights Y H P Q u (fun i => hU (.inl i)) (fun i => hU (.inr i)) (split a u eqU)⟩

/-- Directly from the raw input. No support, factor, direction or eigenvalue argument is supplied. -/
theorem raw_ppt_rank_endpoints (Y : M) (hp : IsPPT Y)
    (hd : (Fintype.card (n ⊕ n))^2+2 ≤ Y.rank^2+(partialTranspose Y).rank^2) :
    ∃ H : M, H ≠ 0 ∧ H.IsHermitian ∧ H.trace = 0 ∧
      ∃ l u : ℝ, l < 0 ∧ 0 < u ∧ RankEndpoint Y (pointOnLine Y H l) ∧
        RankEndpoint Y (pointOnLine Y H u) := by
  obtain ⟨U,D,hU,hD,hY⟩ := thin_positive_support Y hp.1
  obtain ⟨V,E,hV,hE,hΓ⟩ := thin_positive_support (partialTranspose Y) hp.2
  obtain ⟨H,hn,hh,ht,⟨K,hK⟩,⟨L,hL⟩⟩ := simultaneous_frame_direction U V hU hV hd
  obtain ⟨P⟩ := spectralPencil_of_support U D K hU hD hY hK hh
  have hγH : (partialTranspose H).IsHermitian := by
    change (partialTranspose H)ᴴ = partialTranspose H
    rw [← pt_adjoint,hh.eq]
  obtain ⟨Q⟩ := spectralPencil_of_support V E L hV hE hΓ hL hγH
  exact ⟨H,hn,hh,ht,spectral_ppt_endpoints Y H hn ht P Q⟩
end CEPPT