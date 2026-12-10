# Lean proofs for finite-temperature quantum memory

This companion formalizes seven algebraic components of the manuscript and the reservoir limits and analytic moment estimates used in Supplementary Sections S8–S10. The matrix inequalities use complex matrices and the Euclidean induced operator norm. The reservoir theorems take the frequency and occupation limits together. The complete decoded-channel statements for a finite chip under a driven pulse are in [InfiniteProtocol.lean](MemoryProofs/InfiniteProtocol.lean).

| Item | Machine-checked statement | Lean entry point |
| --- | --- | --- |
| 1 · Rounds 13–14 | A single-site Pauli commutes with the logical-reference swap on safe input columns. The full Hamiltonian has zero right-projected commutator for every allowed set of bath coefficients. | [SafeSwap.lean](MemoryProofs/SafeSwap.lean), `total_safe_commutes` · [CSSFrame.lean](MemoryProofs/CSSFrame.lean), `site_safe_commutes`, `corrects_of_stabilizer_section` · [BinarySection.lean](MemoryProofs/BinarySection.lean), `minimum_corrects`, `safe_of_kernel_dist` |
| 2 · Round 14 | Physical transversal CNOT on two identical CSS blocks obeys the energy order, commutation and inverse imaginary-time bound. A target-qubit Z gives a concrete strict example. | [PhysicalCNOT.lean](MemoryProofs/PhysicalCNOT.lean), `native_double_energy`, `native_commutes`, `native_imaginary_time` · [SingleZ.lean](MemoryProofs/SingleZ.lean), `energy_witness`, `energy_not_invariant` |
| 3 · Round 14 | Two trace Cauchy–Schwarz steps transfer a collar estimate along the exact joint post-pulse orbit for any two nonnegative hold times. | [Thermal.lean](MemoryProofs/Thermal.lean), `double_cs`, `collar_all_times` · [Gibbs.lean](MemoryProofs/Gibbs.lean), `exact_collar` |
| 4 · Rounds 2–3 | Linear soundness implies a lower bound on the compressed check energy. The separated Hermitian Sylvester equation gives dimension-independent geometric decay across shells. | [Barrier.lean](MemoryProofs/Barrier.lean), `compressed_barrier` · [Sylvester.lean](MemoryProofs/Sylvester.lean), `separated`, `shell_decay`, `eighth_rate` |
| 5 · Round 4 | A binary linear inner code of length $4\ell$ exists with the required distance. Concatenation with the stated Reed–Solomon code decodes every record with $80e<L$. | [InnerCode.lean](MemoryProofs/InnerCode.lean), `greedy_linear`, `round4_record` · [Readout.lean](MemoryProofs/Readout.lean), `rs_distance`, `rs_record_decodes` |
| 6 · Round 12b | The completed check energy is zero on the zero vector and $2^\ell$ on each nonzero vector. | [Characters.lean](MemoryProofs/Characters.lean), `completed_energy`, `raw_sum` |
| 7 · Round 9 | An ordered local cup product paired with the transferred chain gains a factor of the cover degree. Odd degree preserves the pairing in characteristic two. | [Cover.lean](MemoryProofs/Cover.lean), `transfer_pairing`, `odd_transfer` |

## Hypotheses and scope

**Safe columns.** The decoder chooses a single representative for each realizable syndrome and corrects errors with both sector weights below $\alpha d$. The sufficient physical condition is that the discrepancy between the word and this representative fixes the code, up to a common nonzero phase. The change-of-frame proof derives the corresponding matrix columns. The minimum-weight corollary allows any tie break below half the sector distance. The two shortest syndrome representatives may overlap. A $Y$ adds one to both word budgets and adds both syndrome columns. The inequality $cd+1<\alpha d$ controls every outgoing transition from a safe source, including transitions ending outside the safe region. The final projector acts on the right only. Entries can belong to any complex bath algebra, and scalar entries give the system-only Hamiltonian. The occupation-space construction below supplies the free energy domain for finitely many positive-frequency modes. On the continuous-frequency thermal space the coupled generator is self-adjoint on its strong derivative domain. [SpectralDyson.lean](MemoryProofs/SpectralDyson.lean)

**CNOT.** Each listed stabilizer contributes the unit penalty $(I-S)/2$ on each block. The computational-basis gate acts by $(x,y)\mapsto(x,y+x)$ over the binary alphabet. CSS orthogonality gives commuting checks, with dependent and repeated rows allowed. The proofs obtain both $G^\dagger H_0G\le 2H_0$ and $[G^\dagger H_0G,H_0]=0$ before bounding the actual matrix exponential for $\beta\ge0$. The witness uses one $X_0X_1$ check per block and a single $Z$ on target qubit 0 applied to the all-plus ground state. Its pre-gate energy is 1 and its post-gate energy is 2.

**Thermal transfer.** Write $W_t=e^{-itH}$, $\sigma=e^{-\beta H}/Z$, $A=\mathrm{Re}\,\mathrm{Tr}(K^2\sigma^{-1})$ and $B=\mathrm{Re}\,\mathrm{Tr}[(X\sigma X^\dagger)^2\sigma^{-1}]$. For the full joint state $\rho'=W_{t_2}XW_{t_1}K W_{t_1}^\dagger X^\dagger W_{t_2}^\dagger$, the formal quartic bound is $(\mathrm{Re}\,\mathrm{Tr}\,\rho'Q)^4\le A^2 B\,\mathrm{Re}\,\mathrm{Tr}\,\sigma Q$ for any orthogonal projection $Q$. Applying the three manuscript bounds yields $2^{1/4}\exp(-2sM)$ with $s=(h-2\ell_0-\ell_P)/8$. A positive exponent requires $h>2\ell_0+\ell_P$. Both hold times occur only on the left. The proof derives stationarity of the actual Gibbs exponential and unitarity of both holds. The original transfer lemma takes the three moment bounds as inputs. The analytic extension below derives their exponents and feeds the resulting bounds into the same joint orbit.

**Barrier and shells.** The barrier uses the $-\sum S$ convention, so one violated check costs two units above the ground energy. The unsafe subspace has some sector at syndrome distance at least $cd$. The order on that subspace is $H_0|_B\ge(E_0+2\kappa cd)I_B$. For rectangular $X_i$, a lower spectral separation $g>0$ gives $g\lVert X_i\rVert\le\lVert K_iX_i-X_iJ_i\rVert$. With the shell locality estimate $\lVert Y_i\rVert\le v\lVert X_{i+1}\rVert$, the resulting factor over $k$ shells is $(v/g)^k$. It decays for $v<g$ and equals $e^{-k\log 8}$ at $v/g=1/8$. Code-family soundness, spectral separation, and locality for a given Hamiltonian are the inputs.

**Readout.** The formal inner-code construction adjoins a coset one greedy step at a time and proves the ball-volume bound by integer arithmetic. Its $2^\ell$ words are closed under binary addition and have minimum distance at least $\lceil\ell/2\rceil$. The outer evaluations run over all nonzero elements of the supplied field of order $2^\ell$ with dimension $\lfloor(2^\ell-1)/2\rfloor$. The endpoint uses inner and outer nearest-word decoding guarantees and adversarial bit flips. The executable decoder runtime, coherent ancilla extraction and stochastic detector model are separate manuscript claims.

**Characters and covers.** For an ordinary sign character $\chi$, the sum over nonempty characters is $2^\ell-1$ at zero and $-1$ elsewhere. Summing $1-\chi$ gives the stated check-energy identity. For covers, the hypotheses supply degree-$m$ fibers, sheet bijections along front and back incidences, and pulled-back local coefficient products. Counting all sheets proves the pairing identity already on cochains and chains. Topological construction of a cover and descent to cohomology are beyond this local identity.

## Reservoir limits and analytic moments

The continuum theorem fixes the chip volume, protocol duration and inverse temperature. Let \(\nu_j=(2n_\beta+1)\mu_j\) be the thermal spectral measure of each independent reservoir. The forward contour assumes finite thermal mass and ordered imaginary-time separations in \([0,\beta]\). A reverse contour of width \(D\) uses a common bound on \(\int e^{D\omega}\,d\nu_j\). Both statements allow arbitrary real-time phases. [TensorReservoir.lean](MemoryProofs/TensorReservoir.lean) · [ThermalSpectrum.lean](MemoryProofs/ThermalSpectrum.lean)

| Question | Machine-checked result | Entry point |
| --- | --- | --- |
| What is the thermal word of the actual oscillator? | On the polynomial number core, differentiation and multiplication give the canonical commutator. Absolute summability and thermal cyclicity of the geometric number trace imply Wick's identity for any ordered word of creation and annihilation operators with complex coefficients. | [NumberCore.lean](MemoryProofs/NumberCore.lean) · [FreeOscillator.lean](MemoryProofs/FreeOscillator.lean), `oscillator_wick` |
| How are the two cutoffs removed? | Normalize every oscillator word by its actual finite geometric partition. The physical word converges to its continuum Wick value whenever the frequency grid and number of levels both tend to infinity, at arbitrary relative rates. The positive-frequency thermal measure can have atoms and can accumulate at zero. | [OccupationMajorant.lean](MemoryProofs/OccupationMajorant.lean), `finite_bound` · [JointWords.lean](MemoryProofs/JointWords.lean), `physical` · [JointBank.lean](MemoryProofs/JointBank.lean), `physical` |
| Does the full series converge? | For a finite bank of independent fields, bounded spin weights and measurable finite integrands, the full contour with any fixed number of pinned fields converges jointly. Finite thermal mass suffices for ordered forward pairs. A reverse strip of width \(D\) uses the exponential spectral moment at \(D\). Real-time phases can be arbitrary at the prescribed times. | [JointContour.lean](MemoryProofs/JointContour.lean), `ordered`, `forward`, `reverse` |
| What converges for the channel? | The exact finite joint evolution gives both real-time branches of every channel entry. The product and interacting Gibbs preparations converge in diamond norm, including after a finite chip decoder. The limiting channel is completely positive and trace preserving. | [ReservoirChannels.lean](MemoryProofs/ReservoirChannels.lean) · [InfiniteProtocol.lean](MemoryProofs/InfiniteProtocol.lean) |
| Which moments were derived? | With \(3M\) independent equal-label channels, exact pairing counts give \(\exp(3Mv_D x^2/2)\). Adding \(p\) pins gives the factor \(\mathbb E(Y+xv_D)^p\) for \(Y\sim\mathcal N(0,v_D)\). The derivation includes the full Gaussian integral, zero variance and the polynomial at \(p=8\). | [PinnedWick.lean](MemoryProofs/PinnedWick.lean), `label_sum`, `pinned_sum`, `eighth_moment` · [GaussianMoments.lean](MemoryProofs/GaussianMoments.lean), `gaussian_tilt` |
| Which microscopic estimates support the spin factors? | The finite-dimensional Duhamel expansion has a factorial remainder. Nested integration and branch interleavings give the ordered volume. Remote commuting checks cancel in imaginary time. A sequence of energy-banded insertions starting above the collar pays the full heat penalty while it stays above the specified floor. Jensen gives the partition lower bound on orthogonal trial vectors. | [Dyson.lean](MemoryProofs/Dyson.lean), `duhamel` · [OrderedVolume.lean](MemoryProofs/OrderedVolume.lean), `contour_volume`, `spin_trace` · [SpinWords.lean](MemoryProofs/SpinWords.lean) · [TraceEstimates.lean](MemoryProofs/TraceEstimates.lean) |
| Which spectral densities pass the reverse test? | Both Gaussian ultraviolet spectra in S10 have explicit integral upper bounds at any fixed \(\beta>0\), including \(D=\beta,2\beta\). The displaced spectrum can be calibrated and operated at different temperatures. Thermal mass also controls \(\int\omega^{-1}\,d\mu\) by \(\beta v/2\). A uniform positive lower bound on infinitely many diagonal entries precludes a finite Gibbs trace. | [GaussianUV.lean](MemoryProofs/GaussianUV.lean), `fixed_hardware`, `calibrated_hardware` · [FieldBounds.lean](MemoryProofs/FieldBounds.lean), `form_factor`, `infinite_trace` |

### The physical channel on a continuous-frequency thermal space

Fix a nonempty finite chip, a finite nonempty collection of independent positive-frequency Gaussian reservoirs, and \(\beta>0\). The chip Hamiltonian and its field coefficients are arbitrary Hermitian matrices. The protocol may prepare a logical message on the chip, alternate finitely many coupled evolutions and chip gates, and apply a final finite-dimensional decoder. In particular, for store–drive–store the chip Hamiltonian changes by \(C=C^\dagger\) for the middle interval. The bath and all its couplings persist through both changes of Hamiltonian. [ObservableProtocols.lean](MemoryProofs/ObservableProtocols.lean), `driven_joint`, `storage_pulse`

Write \(\Phi_{m,k}\) for the decoded channel of the finite oscillator matrices with mesh index \(m\) and \(k\geq1\) occupation levels per mode. For both a chip density tensored with the free thermal bath and the actual interacting chip–bath Gibbs preparation, the verified conclusion is
\[
  \lim_{m,k\to\infty}\|\Phi_{m,k}-\Phi_\infty\|_\diamond=0,
  \qquad \Phi_\infty\ \text{completely positive and trace preserving}.
\]
The two indices may diverge at any relative rates. The diamond norm includes arbitrary finite reference systems. Finite thermal mass suffices for the normalized contour formula for either preparation. The proof identifies the finite trace numerator on both real-time branches and the strictly positive relative partition limit for the interacting input. [ThermalProtocols.lean](MemoryProofs/ThermalProtocols.lean) · [ReservoirChannels.lean](MemoryProofs/ReservoirChannels.lean)

**Thermal representation.** For each label \(j\), use two copies of \(L^2(\nu_j)\). At frequency \(\omega>0\), set \(r=e^{-\beta\omega}\). The two components of the time-translated field vector are \(e^{it\omega}/\sqrt{1+r}\) and \(e^{-it\omega}\sqrt{r/(1+r)}\). Their inner products give the real-time thermal covariance. The pair kernel obeys \(K_\beta(\beta-z,\omega)=K_\beta(z,\omega)\). Completing the Wick polynomial vectors gives a cyclic Gaussian Hilbert space in which the fields are symmetric and satisfy the canonical commutation relations on a common dense polynomial domain. [DoubledSpectrum.lean](MemoryProofs/DoubledSpectrum.lean) · [GaussianFields.lean](MemoryProofs/GaussianFields.lean) · [ThermalCCR.lean](MemoryProofs/ThermalCCR.lean)

**Coupled dynamics.** For each constant Hamiltonian stage the vector Dyson integrals of these Gaussian fields converge in Hilbert norm on polynomial inputs. They agree with the limits of physical finite-bath histories under a unitary identification. The coupled stages act by strongly continuous unitary groups. Their generators are self-adjoint on the strong derivative domains and satisfy the Schrödinger equation there. In the thermally weighted amplitude representation, the right free-bath evolution cancels over the closed measurement history. This permits direct evaluation of the channel on the Gaussian space through the full pulse and both holds. [SpectralDyson.lean](MemoryProofs/SpectralDyson.lean), `on_polynomial`, `evolution_equation` · [UnitaryGenerator.lean](MemoryProofs/UnitaryGenerator.lean)

**Interacting Gibbs readout.** A sufficient condition for the Gibbs readout to be a bounded functional on this same space is \(\int e^{2\beta\omega}\,d\nu_j(\omega)<\infty\) for each label. Its Riesz vector paired with the spectral Dyson history, divided by the relative partition limit, gives the normalized Gibbs output. For the positive-frequency Ohmic Gaussian and displaced calibrated Gaussian spectra of S10, all real exponential moments are proved finite at every operating \(\beta>0\). The two spectra can be chosen independently by reservoir label. The theorem `InfiniteProtocol.hardware` combines the spectra, interacting preparation, finite spin encoding isometry, three coupled intervals and final decoder. [ThermalFunctional.lean](MemoryProofs/ThermalFunctional.lean) · [GaussianBath.lean](MemoryProofs/GaussianBath.lean) · [InfiniteProtocol.lean](MemoryProofs/InfiniteProtocol.lean)

### From Dyson orders to the S9 collar

For a Gaussian bath put \(F(v,x)=3vx^2/2\), \(A_0=e^{q\beta}\), \(A=e^{2\beta qd_0}\), and \(L=3\beta+2\tau\). The formal estimates recover the following exponents with the actual forward and reverse spectral moments \(v,v_\beta,v_{2\beta}\).

\[
\begin{aligned}
\ell_0 &= \log 2+\beta(1+A_0)\varepsilon+F(v,\beta g)+F(v_\beta,\beta g A_0),\\
\ell_P &= \log 2+\beta\varepsilon+L_B+A(L\varepsilon+2q\tau)+F(v_{2\beta},g A L),\\
h &= \min(Tb/2,\gamma\log z)-\log 2-(1+z)T\varepsilon-L_B-F(v,z\beta g).
\end{aligned}
\]

At finite cutoff the partition function, the reverse code trace, and the two signs of imaginary time in the order-two work moment come from the same Hamiltonian. The real branches use the physical drive and bath as their reference evolution. Expanding the difference keeps the bare checks, disorder and spin–bath terms in the moving generator. Both endpoint choices, the full pulse and the moving frame, give the corresponding exact Petz trace. The equilibrium strip is split at the actual count of insertions on its short part. Its high-count contribution vanishes below threshold. [DrivenContour.lean](MemoryProofs/DrivenContour.lean) · [ProtocolMoments.lean](MemoryProofs/ProtocolMoments.lean)

The proof integrates a fixed ordered matrix word over each of the four branches, including the adjoint branch. A pointwise trace bound is multiplied by the product of the four ordered simplex volumes. Tensor-product free evolution separates exactly, and a sampled elementary tensor word has the product of its spin and bath traces. From extensive bounds on the actual grouped coefficients, plus lower bounds on the relative partition functions, two Cauchy–Schwarz comparisons give the purified column estimate
\[
  \sqrt{\operatorname{Tr}(\rho Q B_j^2)}
  \le m\exp[-(h-2\ell_0-\ell_P)M/8],
  \qquad m^8\ge 2m_8.
\]
Here the field is Hermitian and commutes with the orthogonal projection \(Q\). The input state propagates through the entire pulse before the second hold. [ContourIntegrals.lean](MemoryProofs/ContourIntegrals.lean) · [TensorDynamics.lean](MemoryProofs/TensorDynamics.lean) · [AnalyticProtocol.lean](MemoryProofs/AnalyticProtocol.lean)

### The finite-duration decoded gate

For \(\tau>0\) the physical drive with pair generators \(\pi(I-\mathrm{CNOT}_j)/(2\tau)\) implements the native transversal CNOT, including its global phase. At all intermediate times each commuting remote pair cancels from the inverse conjugation. On any safe input syndrome a correctable local word has one logical-independent outgoing column, including a word containing \(Y\). If the endpoint columns on the safe band agree with the target gate times a syndrome operator, the projected twisted-swap intertwining identity follows. [NativeDrive.lean](MemoryProofs/NativeDrive.lean) · [DecodedSafety.lean](MemoryProofs/DecodedSafety.lean)

Let \(m\) bound the instantaneous commutator on the evolving purification during both holds and the moving pulse, and let \(e\) bound the square root of the unsafe probability just before the endpoint. For the normalized carrier and a unitary logical target, the full-protocol diamond error obeys
\[
  \|\Phi-\mathcal{G}\|_\diamond\le 2m(t_1+\tau+t_2)+4e .
\]
The last hold uses \(U_\tau W_{t_1}\) on the same carrier. A safe local decomposition gives the commutator bound from the sum of pinned column norms. The twisted output swap yields the target channel for every normalized carrier. The estimate includes arbitrary finite references and carries no logical dimension factor. Setting \(m=C M e^{-sM}\) and \(e=C_Q e^{-sM}\) yields the stated exponential dependence. [SwapTransport.lean](MemoryProofs/SwapTransport.lean) · [ReducedChannel.lean](MemoryProofs/ReducedChannel.lean) · [ProtocolSwapBound.lean](MemoryProofs/ProtocolSwapBound.lean)

### Unbounded occupation numbers and the reservoir limit

Fix a finite set of positive frequencies, a bounded Hermitian chip Hamiltonian and bounded spin coefficients for each mode. On the Hilbert space of square-summable spin vectors indexed by all occupation configurations, the interacting Hamiltonian is self-adjoint on the free energy domain. Its coordinate action gives the chip term, free oscillator energies and the physical square-root creation and annihilation coefficients, including the vacuum boundary. A positive shift makes the relative perturbation smaller than one. The shift may depend on the frequency grid and the couplings. [OccupationSpace.lean](MemoryProofs/OccupationSpace.lean) · [FiniteModes.lean](MemoryProofs/FiniteModes.lean) · [FockHamiltonian.lean](MemoryProofs/FockHamiltonian.lean)

The rectangular compression solves the projected shifted Hamiltonian equation for sources inside the box. With the free resolvent on the exterior, these operators converge strongly, on every vector, to the interacting resolvent at the chosen real shift. The independent operational limit then treats frequency-mesh refinement at fixed volume and time. The two-branch expansion identifies every physical channel entry with its normalized continuum contour. Complete positivity, trace preservation and any cutoff-uniform diamond error bound pass to the limiting channel. [OccupationLimit.lean](MemoryProofs/OccupationLimit.lean) · [ChannelHistories.lean](MemoryProofs/ChannelHistories.lean) · [ReducedLimits.lean](MemoryProofs/ReducedLimits.lean)

### The physical Gaussian Gibbs partition

Let \(H_S=H_0+\sum_{i=1}^{M} V_i\) act on \(d_S\) spin states. Assume \(H_0\geq0\), its zero-energy space contains \(D\) orthonormal states, and each Hermitian \(V_i\) has operator norm at most \(\varepsilon\). There are \(q\geq1\) independent field labels with Hermitian spin coefficients of norm at most \(g\). Each positive-frequency thermal measure \(\nu_j\) has mass at most \(v\). For fixed finite volume and \(\beta>0\), let \(Z_{m,k}\) and \(Z_{B,m,k}\) be the interacting and free-bath partition functions at frequency mesh \(m\) and rectangular number cutoff \(k\). Both bounds hold at every positive occupation cutoff and for the joint limit.
\[
\begin{aligned}
z &= \lim_{(m,k)\to(\infty,\infty)}\frac{Z_{m,k}}{Z_{B,m,k}},\\
D e^{-\beta M\varepsilon}
&\leq \operatorname{Tr}_S e^{-\beta H_S}
\leq z \leq
d_S \exp\!\left(\beta M\varepsilon+\frac{qv(\beta g)^2}{2}\right).
\end{aligned}
\]
The continuum Wick series defines the real number \(z\). The limits of both cutoffs may be taken along any two sequences diverging to infinity. Three independent, possibly noncommuting spin couplings per site correspond to \(q=3M\). [JointGibbs.lean](MemoryProofs/JointGibbs.lean) · [GibbsExhaustion.lean](MemoryProofs/GibbsExhaustion.lean) · [DisorderedPartition.lean](MemoryProofs/DisorderedPartition.lean)

For a truncation retaining insertion orders below \(2p\), put \(y=qv(\beta g)^2/2\). All odd coefficients vanish. With \(H_S\geq-\delta I\), the absolute error is at most
\[
d_S e^{\beta\delta}\left(e^y-\sum_{\ell=0}^{p-1}\frac{y^\ell}{\ell!}\right).
\]
This bound applies after both reservoir limits. [GibbsRemainder.lean](MemoryProofs/GibbsRemainder.lean)

Both finite bounds use the free partition \(Z_{B,m,k}\) of the same box. The Jensen lower bound uses the zero diagonal of the linear coupling in every bath number state. The Dyson upper bound uses the monotonicity of absolute path weights with the initial occupation. Conditioning the geometric occupation on being less than \(k\) reduces the expectation of each such weight. Every oscillator absent from a word contributes exactly one. [SpinPartition.lean](MemoryProofs/SpinPartition.lean) · [OccupationMajorant.lean](MemoryProofs/OccupationMajorant.lean) · [NormalizedSeries.lean](MemoryProofs/NormalizedSeries.lean)

Each ladder matrix is written in the orthonormal number basis with its physical square-root coefficients. For any finite number of independent reservoirs, its ordered matrix trace, including complex-time conjugations, equals the path expression in the Wick estimate. The proof covers reverse strips with a finite exponential spectral moment and forward strips with finite thermal mass. On the forward Gibbs contour, the spin propagators combine over adjacent time gaps. A spectral floor \(-\delta\) costs \(e^{\beta\delta}\) over the entire strip. Dominated convergence is applied to the sampled times in their actual order, then to the sum over all orders. [BoxOscillator.lean](MemoryProofs/BoxOscillator.lean) · [PhysicalBank.lean](MemoryProofs/PhysicalBank.lean) · [ForwardSamples.lean](MemoryProofs/ForwardSamples.lean) · [GibbsQuadrature.lean](MemoryProofs/GibbsQuadrature.lean)

### Joint cutoff convergence and the free partition ratio

At each fixed word order, a geometric tail estimate controls the difference between the physical truncated oscillator trace and the uncut trace. For \(r=e^{-\beta\omega}\) with \(\omega>0\), the relative majorant tends to zero as the occupation cutoff grows, even when the mesh representative varies and tends to \(\omega\). Summing over the occupied modes bounds the error by the difference of two real Wick polynomials. Their pair kernels differ by a weight bounded by nine and converging to one at each positive frequency. Dominated convergence first applies to the thermal measure, then to the insertion integrals and finally to the sum over all orders. No spectral gap above zero is assumed. An atom at zero is outside the spectral hypotheses. [OccupationLoss.lean](MemoryProofs/OccupationLoss.lean) · [OccupationAssignments.lean](MemoryProofs/OccupationAssignments.lean) · [JointCells.lean](MemoryProofs/JointCells.lean) · [JointContour.lean](MemoryProofs/JointContour.lean)

The auxiliary ratio \(R_{m,k}=Z_{B,m,\infty}/Z_{B,m,k}\) has a different cutoff dependence. For any fixed nonempty finite bank on the prescribed positive-frequency grid and positive meshes and cutoffs, \(R_{m,k}\to1\) along a sequence **if and only if** \(k/(m+1)\to\infty\). For one field and \(k=m+1\), the lowest mode alone gives \(R_{m,k}\ge(1-e^{-\beta})^{-1}>1\) for every \(m\ge1\). The normalized physical words, partition and clean Petz moment still converge along that sequence. [FreeCutoffRatio.lean](MemoryProofs/FreeCutoffRatio.lean) · [FreeCutoffRate.lean](MemoryProofs/FreeCutoffRate.lean)

### The clean Gaussian Petz moment

Fix a finite chip of \(M\) sites. Write \(H_0\) as a sum of commuting positive checks of norm at most one. Each site perturbation \(V_i\) and field coefficient \(A_j\) commutes with every check outside an incident set of size at most \(q\). Their norms are bounded by \(\varepsilon\) and \(g\), respectively. The independent positive-frequency thermal measures satisfy \(\nu_j(\mathbb R)\le v\) and \(\int e^{\beta\omega}\,d\nu_j\le v_\beta\) at fixed \(\beta>0\). For a chip density \(\eta\) supported on the bare zero-energy space, set \(K_{m,k}=\eta\otimes e^{-\beta H_{B,m,k}}/Z_{B,m,k}\). Let \(\sigma_{m,k}\) be the normalized Gibbs state of the coupled chip and bath. The verified finite trace is

\[
 P_{m,k}=\operatorname{Tr}(K_{m,k}^2\sigma_{m,k}^{-1})
 =\frac{Z_{m,k}}{Z_{B,m,k}}\,
   \frac{\operatorname{Tr}[(\eta^2\otimes e^{-2\beta H_{B,m,k}})e^{+\beta H_{m,k}}]}{Z_{B,m,k}}.
\]

Set \(A_0=e^{\beta q}\), let \(d_S\) be the chip dimension, and let \(F\) count the independent fields. For any positive occupation cutoff,

\[
 1\le P_{m,k}\le
 d_S\operatorname{Tr}(\eta^2)
 \exp\!\left[\beta M\varepsilon(1+A_0)
       +\frac{F}{2}(\beta g)^2(v+A_0^2 v_\beta)\right].
\]

The same estimate holds for the joint limit. Each physical finite trace uses its own normalized bath, and the limit is the real part of the product of the two continuum Wick series. The lower bound uses positivity and unit trace of the input density. [JointPetz.lean](MemoryProofs/JointPetz.lean) · [CleanPetz.lean](MemoryProofs/CleanPetz.lean) · [CleanHardware.lean](MemoryProofs/CleanHardware.lean)

The reverse expansion includes all site disorder in the spin Hamiltonian. The interaction-picture evolution on a gap of length \(u\) costs at most \(e^{u M\varepsilon A_0}\) by Grönwall’s inequality. The lengths of the gaps sum to \(\beta\). The clean weight contributes \(\operatorname{Tr}(\eta^2)\), and the independent field pairs use the reverse spectral moment for their signed imaginary-time differences. These estimates apply to each sampled physical matrix word before the ordered time integrals and the sum over orders. [ReverseLocality.lean](MemoryProofs/ReverseLocality.lean) · [ReverseSpin.lean](MemoryProofs/ReverseSpin.lean) · [ReverseWords.lean](MemoryProofs/ReverseWords.lean) · [ReverseGibbs.lean](MemoryProofs/ReverseGibbs.lean) · [ReverseExhaustion.lean](MemoryProofs/ReverseExhaustion.lean)

For \(M\) qubits and \(3M\) independent field labels, \(\operatorname{Tr}(\eta^2)\le 1\) gives the S9 clean-input bound \(e^{M\ell_0}\) for any code density. A normalized code projection of rank \(2^{k_{\rm log}}\) has \(\operatorname{Tr}(\eta^2)=2^{-k_{\rm log}}\) and obeys the S8.2 bound \(e^{M\ell_0-k_{\rm log}\log2}\). Each estimate holds in every finite box with at least one occupation level, and along the full product filter. [JointPetz.lean](MemoryProofs/JointPetz.lean) · [CodeWeights.lean](MemoryProofs/CodeWeights.lean)

### Remaining hypotheses for the full manuscript theorems

- **Microscopic coefficient bounds.** The Gaussian forward partition and clean-code Petz bounds follow from the physical matrices under the stated local and spectral hypotheses. The driven four-branch work sum and the pinned equilibrium collar still need their complete microscopic spin estimates. Each code family also needs its local decoder and endpoint hypotheses. The bounded-bath class also requires the noncommutative thermal Hölder estimate. [ProtocolMoments.lean](MemoryProofs/ProtocolMoments.lean) · [PhysicalMoments.lean](MemoryProofs/PhysicalMoments.lean)
- **Chip size and time.** The reservoir limit holds for each finite chip and each fixed finite protocol. A protection estimate for a sequence of growing chips or storage times must bound the finite-box errors uniformly over the reservoir cutoffs. Once that bound is available at each size and time, the decoded continuum channel inherits it with the same constant. [DecodedThermalLimit.lean](MemoryProofs/DecodedThermalLimit.lean), `inherited`

## Reproduce

Use Lean 4.19.0 and the dependency revisions in [lake-manifest.json](lake-manifest.json). A fresh machine needs Git and the Lean toolchain specified in [lean-toolchain](lean-toolchain). PowerShell 7 runs the same verifier on Windows, Linux and macOS.

```powershell
# First verification with the official cache for the imported mathlib modules
pwsh -NoProfile -File ./verify.ps1 -FetchCache

# Subsequent verification with installed dependencies
pwsh -NoProfile -File ./verify.ps1
```

The verifier checks the locked dependencies, rebuilds all companion modules with warnings treated as failures, runs [AxiomAudit.lean](AxiomAudit.lean), and compares the delivered source bytes against [verification.json](verification.json). The audit inspects transitive dependencies of all public theorem declarations using Lean's checked environment. It allows only `propext`, `Classical.choice`, and `Quot.sound`. Selected entry points also have individual `#print axioms` output. Each replay writes its transcript to `.local/last-audit.txt`. After an intentional source revision, `-WriteReport` records a new verification manifest. For a direct Lake build and axiom audit with the dependencies already installed, run

```sh
lake --wfail build MemoryProofs
lake env lean -DwarningAsError=true AxiomAudit.lean
```
