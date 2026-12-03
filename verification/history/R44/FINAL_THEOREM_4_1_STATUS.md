# Theorem 4.1 · Final status at R44

**GO — Theorem 4.1 verified.** `CETheorem.theorem_4_1` proves equality of the general-outcome tight infimum and the weighted Nagaoka infimum for every real symmetric positive-definite weight. Its inputs include the mutually orthogonal common projections of rank at most three and feasibility of the local estimation problem. The proof constructs the isometries internally. [Lean theorem](Theorem41.lean) · [Elaborated signatures](R44Checks.log) · [Build and audit](VERIFICATION_REPORT.md)

## Scope of the declaration

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]
|---|---|
| Finite-dimensional complex Hilbert space | Complex matrices in orthonormal coordinates, indexed by any finite type n. |
| Open two-parameter domain with reference point shifted to zero | `Θ : Set Label` is open and contains zero. Here `Label = Fin 2 → ℝ`. The state is PSD and trace one on Θ and has a real Fréchet derivative at zero within Θ. The two tangent matrices are its values on the standard coordinate vectors. A total function represents the state on Θ. Its values outside Θ carry no hypotheses. |
| A feasible problem before W is chosen | The general strategy class is nonempty at identity weight. The checked change-of-weight lemma converts a feasible strategy for any positive-definite weight into existence for every other positive-definite weight. |
| Common orthogonal projections | A finite family of Hermitian idempotents, with distinct products zero and sum identity. Each has matrix rank at most three and commutes with the state and both tangents at zero. |
| General measurable outcomes | `weightedGeneralValues.{u}` ranges over every outcome type in a chosen universe u, its measurable space, its normalized POVM and its measurable estimator. For each tangent, R34 proves that the signed trace measure equals its L² score times the reference law. The feasibility witness may be in a different universe v. Finite witnesses embed into either universe. |
| Weighted conclusion | `W.PosDef` includes symmetry for a real matrix. The conclusion equates real infima of the general physical and Nagaoka risk sets. It includes singular reference states and makes no attainment assertion. |

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]

## Checked statement

With the namespaces, scopes and finite index instances declared in the source, the final statement is

```lean
theorem theorem_4_1 {κ : Type*} [Fintype κ] (P : κ → CEGeneral.Op n)
    (hH : ∀ s, (P s).IsHermitian) (hP : ∀ s, P s * P s = P s)
    (horth : ∀ s t, s ≠ t → P s * P t = 0) (hsum : ∑ s, P s = 1)
    (hsmall : ∀ s, (P s).rank ≤ 3)
    {Θ : Set Label} (hopen : IsOpen Θ) (h0 : 0 ∈ Θ)
    {state : Label → CEGeneral.Op n} {der : Label →L[ℝ] CEGeneral.Op n}
    (hd : HasFDerivWithinAt state der Θ 0) (hp : ∀ x ∈ Θ, (state x).PosSemidef)
    (ht : ∀ x ∈ Θ, (state x).trace = 1)
    (hcρ : ∀ s, Commute (P s) (state 0)) (hcD : ∀ s b, Commute (P s) (der (Pi.single b 1)))
    (hfeas : (weightedGeneralValues.{v} 1 (hp 0 h0) (fun b => der (Pi.single b 1))).Nonempty) :
    ∀ W : Weight, W.PosDef →
      sInf (weightedGeneralValues.{u} W (hp 0 h0) (fun b => der (Pi.single b 1))) =
        sInf (weightedNagaokaValues W (state 0) (fun b => der (Pi.single b 1)))
```

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]

## Round ledger

| Round | Checked result |
|---|---|
| R41 | An orthonormal basis of the projection range gives J with rank P columns, J†J = I and JJ† = P. |
| R42 | The whole projection family gives the orthogonal isometries and resolves the identity, including zero-rank blocks. |
[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]
| R44 | Downstream edge cases, kernel replay, both infimum directions, reference hashes and the reproducible build complete verification. |

The project stopped on success at R44.
