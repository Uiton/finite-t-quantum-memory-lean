# Passive quantum memory and protected logic at finite temperature

Lean 4 proofs for a storage experiment with two encoded registers. The registers wait for time $t_1$, undergo a transversal controlled-NOT pulse of duration $\tau$, and wait for time $t_2$. The same reservoir stays coupled throughout. A decoder acts once, after the second wait.

The three theorems below start from binary CSS check rows. Each constructs a decoder and a target gate and gives a bound on the decoded channel's distance from that gate. Choose an entry point by reservoir model.

## Three channel theorems

| Reservoir | Lean declaration in `MemoryProofs` | Conclusion to inspect |
| --- | --- | --- |
| Continuous Gaussian fields | [`CSSStaticStore.inherited_from_rows`](MemoryProofs/CSSStaticStore.lean#L76) | Complete positivity, trace preservation, joint cutoff convergence in diamond norm, and the [Gaussian error bound](MemoryProofs/NativeStoreLimit.lean#L111). |
| Finite bath with bounded contacts | [`CSSBoundedStore.channel_from_rows`](MemoryProofs/CSSBoundedStore.lean#L110) | One decoder and gate for every normalized clean root, with an [explicit error bound](MemoryProofs/CSSBoundedStore.lean#L35) on the exact joint evolution. |
| Normal Gibbs bath with bounded contacts | [`BoundedStoreLimit.normal_from_rows`](MemoryProofs/BoundedStoreLimit.lean#L120) | The finite-coordinate channels converge in diamond norm and the limit inherits the same bound. The energy basis may be infinite. |

Here a clean root $R_0$ represents a normalized density matrix $R_0R_0^\dagger$ supported at zero check energy. The Gaussian statement constructs a trial root. The two bounded-contact statements quantify over all such roots. Each theorem uses the [unhalved diamond norm](MemoryProofs/OperationalLimit.lean#L61), allowing a reference system.

### Reading the hypotheses

The two blocks share one pair of orthogonal binary check matrices. The inputs include [row weights and incidence bounds](MemoryProofs/CSSStaticHardware.lean#L70), soundness in both sectors, [distance tests](MemoryProofs/CSSBinaryDistance.lean#L112), a correction margin, local Hermitian field and coupling bounds, and a positive pulse duration. The waiting times are nonnegative. The [decoder proof](MemoryProofs/CSSDecoderOrbit.lean#L480) uses minimum-weight representatives.

The target $G$ in these statements is the restriction of the physical gate in the chosen zero-syndrome basis. To see why the transversal gate acts as logical binary addition in coset coordinates, read [`CSSLogicalCNOT.exact_coset_action`](MemoryProofs/CSSLogicalCNOT.lean#L26) alongside the [ideal-sector construction](MemoryProofs/CSSIdealGateSector.lean).

1. **Gaussian fields.** Check [`PulseBath.Spectrum`](MemoryProofs/PulseBath.lean#L38) and [`ReverseWords.Bath`](MemoryProofs/ReverseWords.lean#L12). The positive-frequency thermal measures have bounded mass and exponential moments at $2\beta$ and $\beta$. Follow the [pulse work moment](MemoryProofs/NativeCNOTWork.lean#L289), [equilibrium estimate](MemoryProofs/NativeStripClosure.lean#L117), [joint orbit](MemoryProofs/NativeOrbitCollar.lean#L183), [finite-cutoff channel](MemoryProofs/NativePulseChannel.lean#L206), then the [reservoir limit](MemoryProofs/NativeStoreLimit.lean#L165).
2. **Finite bounded contacts.** The [bath definition](MemoryProofs/BoundedCNOTWork.lean#L18) bounds the operator norm of each field by $m$ and its local energy width by $\Lambda$. The proof derives the thermal estimates from these data. The [channel calculation](MemoryProofs/BoundedChannel.lean) and [extensive estimate](MemoryProofs/CSSBoundedStore.lean#L38) give the bound below.
3. **Normal Gibbs bath.** The [model](MemoryProofs/NormalBath.lean#L18) requires summable Gibbs weights, uniform bounds on all finite field compressions and a local energy decomposition. [`BathTraceLimit`](MemoryProofs/BathTraceLimit.lean) transfers the bound through finite-coordinate exhaustion. The total bath energy need not be bounded.

For the two bounded-contact theorems, write $M$ for the total number of physical spins, $q$ for the incidence bound, and $\varepsilon,g$ for the local disorder and coupling bounds. With $\mathcal G$ the target channel, the estimate is

$$
\|\Phi-\mathcal G\|_\diamond \le
\left[4M\left((\varepsilon+3gm)(t_1+t_2+\tau)+q\tau\right)+4\right]e^{-sM}.
$$

The [definition of the decay factor](MemoryProofs/BoundedCarrier.lean#L33) fixes $s$. Exponential storage times follow from this expression for families with a uniform positive lower bound on $s$, controlled prefactors and the required code and bath hypotheses at each size. For example, with fixed local parameters and $s\ge s_0>0$, the bound tends to zero for $t_1,t_2\le e^{cM}$ with $0<c<s_0$. This last inference describes how to use the finite-size bound.

## Reproduce the checks

This release, `gj-7265`, uses [Lean 4.19.0](lean-toolchain) and the [locked dependency revisions](lake-manifest.json). Start in a clean checkout with Git, Lean via elan, and PowerShell 7. The first command obtains the matching third-party cache and builds the companion from source.

```sh
pwsh -NoProfile -File ./verify.ps1 -FetchCache
```

With dependencies and their build artifacts already available, run `pwsh -NoProfile -File ./verify.ps1`. For an offline file-integrity check without compiling Lean, use `pwsh -NoProfile -File ./verify.ps1 -CheckFilesOnly`. Preserve file bytes when copying the release. The [Git attributes](.gitattributes) prevent automatic newline conversion.

The full run checks SHA-512 digests, dependency revisions and the source inventory. It cleans this package's build products, rebuilds [`MemoryProofs`](MemoryProofs.lean) with warnings as errors, and executes [`AxiomAudit.lean`](AxiomAudit.lean). The expected inventory is in [`verification.json`](verification.json).

| Check | Expected result |
| --- | ---: |
| Proof modules loaded | 504 |
| Public theorem declarations examined in the namespace | 7,265 |
| Selected declarations with individual axiom reports | 2,103 |

The transitive audit permits only `propext`, `Classical.choice` and `Quot.sound`. Individual reports include selected definitions and instances. Inspect the audit entries for [Gaussian fields](AxiomAudit.lean#L1112), [finite baths](AxiomAudit.lean#L1207) and [normal Gibbs baths](AxiomAudit.lean#L1267) or search the generated `.local/last-audit.txt` for their full names. The build log is `.local/build.log`.

For a direct Lean run with dependencies installed, use the following commands. The PowerShell wrapper adds source and inventory checks.

```sh
lake clean memory-proofs
lake --no-ansi --wfail build MemoryProofs
lake env lean -DwarningAsError=true AxiomAudit.lean
```

## Scope of the formalization

The counts cover the entire proof library. They do not count independent physical results. The Gaussian theorem above uses exponential moments. The variance-only extension, the precision obstruction and the other analytic arguments in Supplementary Sections S9.7–S9.16 require separate proofs.

The [proof guide](PROOF_GUIDE.md) maps the thermal estimates, encoded readout and arithmetic constructions to their sources. The fresh-packet hypotheses in S15 differ from those of the three channel theorems. In particular, [`GJScheduledTilt.tensor_schedule_window`](MemoryProofs/GJScheduledTilt.lean#L91) bounds leakage into a disconnected low-energy component throughout a finite schedule. A growing lifetime requires additional uniform control. The global code-family hypotheses are listed [at the end of the guide](PROOF_GUIDE.md#remaining-hypotheses-for-the-full-manuscript-theorems).
