# Weighted whitening

All six Phase A criteria pass. The main declaration is `CEWeighted.finite_common_block_exactness`. Both optimization sets refer to original coordinates and contain actual feasible values. Their infimum equality uses the R22 theorem on the transformed model. [Source](WeightedWhitening.lean) · [Elaborated statements](signatures-axioms.log)

## Coordinates and Gram factor

For a real 2-by-2 weight, `weight_factorization` proves `W.PosDef → ∃ G, Gᵀ * G = W ∧ G.det ≠ 0`. It takes the positive square root from the pinned Mathlib, uses its Hermiticity over ℝ to identify its transpose, and obtains a unit from positive definiteness. For H = G⁻¹ the proof uses both GH = I and HG = I. The row action `mix A x j` is Aⱼ₀ x₀ + Aⱼ₁ x₁. Thus φ = Gθ, an estimator is relabeled Gf, moments transform by X′ = GX, and tangents by E = HᵀD. The outcome space and effects stay fixed throughout.

## Checked correspondences

| Lean declaration in CEWeighted | Content |
|---|---|
| `mix_mul`, `mix_one` | The action composes in matrix-multiplication order and the identity acts trivially. |
| `trace_affine_iff`, `affine_iff` | For Hermitian data the full complex trace equations agree with CE's real equations. The six equations hold for (D,X) iff they hold for (HᵀD,GX). The reverse direction uses the inverse action. |
| `risk_gram`, `moment_mix`, `estimatorEquiv` | Pointwise Euclidean square of Gf equals the original Gram-weighted quadratic. Real first moments commute with the map. Feasible labels on every fixed finite POVM form equivalent types. |
| `encode_first`, `risk_encode`, `finite_values_gram` | Re + i Im encodes the transformed labels for R22. The finite risk is the sum of the original weighted quadratic times the outcome masses Re Tr(ρMₖ). Both inclusions are witnessed, including decoding arbitrary R22 labels. |
| `squares_gram`, `commutator_det`, `sqrt_det_gram` | The quadratic operator is the double sum Wᵢⱼ Xᵢ Xⱼ, with ordered products. The commutator scales by det G and √det(GᵀG) = abs(det G). |
| `matrixTraceNorm_real_smul`, `objective_gram` | The trace norm defined by CE as Re Tr √(A†A) scales by the absolute value of a real scalar. The two complete objectives agree before taking infima. |
| `mix_hermitian`, `commutant_iff` | Real mixtures preserve Hermiticity. A matrix commutes with both original tangents iff it commutes with both transformed ones, using A = Hᵀ and B = Gᵀ in the commutant theorem. |
| `nagaoka_values_gram` | Each feasible Hermitian pair maps to a feasible pair of the same objective, in both directions. |
| `finite_common_block_exactness` | Whitening rewrites both sets, transfers nonemptiness and supplies the original R22 theorem with the transformed commutation and Hermiticity proofs. |

For the norm identity, take S = √(A†A). The positive operator |r|S squares to (rA)†(rA), even if r = 0. Uniqueness of the positive square root and trace linearity give the norm factor. The lemma `weighted_quadratic_trace_real` also identifies the quadratic term's full complex trace with its real value for Hermitian feasible moments. The proof of the quadratic identity retains X₀X₁ and X₁X₀ separately. The downstream checks include a negative-determinant reflection and a weight with a nonzero cross term.

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]
