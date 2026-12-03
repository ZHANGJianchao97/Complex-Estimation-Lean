[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]

**The square-integrable tangent-density lemma is verified.** For either coordinate of a two-sided differentiable model, a normalized weakly countably additive POVM on an arbitrary measurable space has a signed tangent law absolutely continuous with respect to the reference law. Its signed Radon–Nikodym derivative belongs to real L², including at singular states. The finite-outcome approximation and general tight-value equality remain open. [Source](ScalarResponse.lean) · [Elaborated declarations](R34Checks.log)

## Model, kernel and SLD

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]

For any square matrix B with B†ρB = 0, the right difference quotients of the compressed path are positive semidefinite and the left quotients are negative semidefinite. Both converge to B†DB. Closedness of the positive cone gives B†DB = 0. Choosing B to be the projection onto the kernel gives QDQ = 0. Hermiticity of D is itself derived by taking limits in the adjoint equation.

In an orthonormal eigenbasis, write T = U†DU and let the eigenvalues of ρ be λᵢ. The construction uses Kᵢⱼ = 2Tᵢⱼ/(λᵢ+λⱼ). Division by zero in Lean gives zero, and the proof separately shows Tᵢⱼ = 0 whenever both eigenvalues vanish. Positive denominators include the mixed support–kernel case. Conjugating K back yields a Hermitian L such that 2D = Lρ + ρL. The downstream test includes a rank-one qubit state with a nonzero mixed tangent. [SLD source](TangentSLD.lean) · [Downstream test](R34Checks.lean)

## Scalarization and the density bound

The POVM is a Mathlib vector measure with PSD effects and total effect I. The public constructor `POVM.ofWeakOperator` takes countable additivity of every weak matrix coefficient ⟨u,M(·)v⟩. Testing it on basis vectors gives entrywise additivity, and repeated empty sets give effect zero on the empty set. The trace pairing is a continuous additive homomorphism, so it sends the matrix measure to a genuine signed measure. For PSD T, restriction/conversion of the positive signed measure gives a finite positive law with mass Re Tr(T M(E)) and total mass Re Tr(T). Thus state normalization gives total mass one, and a traceless tangent has total signed mass zero. [POVM source](ScalarPOVM.lean)

For a coordinate, put μ(E) = Re Tr(ρ M(E)), σ(E) = Re Tr(D M(E)) and ν(E) = Re Tr(LρL M(E)). The R28 cell inequality yields

```text
0 ≤ μ(E) t² − 2 σ(E) t + ν(E)   for all measurable E and all real t.
```

1. If μ(E) = 0, the discriminant inequality forces σ(E) = 0. This proves signed absolute continuity and immediately gives an integrable signed RN derivative h = dσ/dμ with μ.withDensityᵥ h = σ.
2. Set m = μ + ν. The scalar RN derivatives p = dμ/dm and v = dν/dm are nonnegative and integrable. Change of measure gives ∫_E p h dm = σ(E). The control law ν can charge sets of zero μ-mass.
3. For each rational r, the integrable function r²p − 2rph + v has nonnegative integral over every measurable set. Hence it is nonnegative almost everywhere. Countability gives a common conull set, and continuity of the polynomial extends the inequality to every real r at each point of that set.
[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]

This proof uses signed RN directly after establishing absolute continuity on cells. It needs two positive scalar RN derivatives with respect to their sum. Every step is proved for arbitrary measurable outcome spaces in `score_of_cells`; `POVM.coordinate_score` constructs the SLD and both laws and supplies the complete cell inequality. [Scalar proof](ScalarResponse.lean)

## Response and remaining obligations

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]

| Remaining obligation | Concrete next step |
|---|---|
| General strategy and general tight value | Define the measurable two-coordinate finite-risk strategy, exact reference means and tangent-integral responses; verify that its finite discrete specialization gives R28's objective and affine conditions. |
| Finite simple approximation and coarse graining | Use the pinned `MeasureTheory.SimpleFunc.tendsto_approxOn_range_Lp`, select measurable finite partitions, package the matrix effects, prove the finite-sum expectation and risk identities. |
| Exact correction | Use the checked response continuity to establish Rₙ → I and mₙ → 0. Prove eventual invertibility and exact unbiasedness of Rₙ⁻ᵀ(fₙ−mₙ), including μ(Ω)=1 and σᵦ(Ω)=0. |
| Infima and weights | Prove corrected L² and risk convergence, both infimum inequalities, and arbitrary-weight relabeling of general strategies. |
[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]

[REDACTED: manuscript-specific discussion or reference; retained in private raw evidence.]
