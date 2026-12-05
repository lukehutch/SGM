[← Back to Repository Overview](../README.md) · Next: [Paper II — Quaternionic Dirac →](../02_quaternionic_dirac/)

# Paper I: Spectral Gradient Mechanics

### *Force as the gradient of wave function frequency, and time dilation as the origin of gravity and inertia*

| Dimension | Scope |
| :--- | :--- |
| **Editions** | Full Reference (84 pp.) · Medium Journal Edition (19 pp.) · 4-Page PRL Summary |
| **Python Verification** | **[`verification/sgm_check.py`](verification/sgm_check.py)** — **`1,015 / 1,015`** passing SymPy/NumPy/SciPy checks across 203 blocks with negative-control mutants ([reproduction guide](verification/README.md)) |
| **Lean 4 Formalization** | **[`lean/`](lean/)** (`SGMPaper1`: 2 exclusive modules, **10** proofs) + shared **[`../common/lean/`](../common/lean/)** (`SGMCommon`: 5 modules used by Paper I) — sorry-free, standard axioms only |
| **Shared Bibliography** | [`../bib/references-sgm.bib`](../bib/references-sgm.bib) |

<table width="90%">
  <thead>
    <tr>
      <th width="33%" align="center">Full Paper (84 pp.)</th>
      <th width="33%" align="center">Medium Paper (19 pp.)</th>
      <th width="33%" align="center">4-Page PRL Summary</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td width="33%" align="center"><a href="sgm_full.pdf"><img src="sgm_full_thumb.png" alt="SGM Full Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="sgm_medium.pdf"><img src="sgm_medium_thumb.png" alt="SGM Medium Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="sgm_short.pdf"><img src="sgm_short_thumb.png" alt="SGM Short PRL Paper" width="220"></a></td>
    </tr>
    <tr>
      <td width="33%" align="center"><a href="sgm_full.pdf"><strong>PDF</strong></a> · <a href="sgm_full.tex">LaTeX</a><br><code>sgm_full.pdf</code></td>
      <td width="33%" align="center"><a href="sgm_medium.pdf"><strong>PDF</strong></a> · <a href="sgm_medium.tex">LaTeX</a><br><code>sgm_medium.pdf</code></td>
      <td width="33%" align="center"><a href="sgm_short.pdf"><strong>PDF</strong></a> · <a href="sgm_short.tex">LaTeX</a><br><code>sgm_short.pdf</code></td>
    </tr>
  </tbody>
</table>

---

## Overview

Flat-spacetime nonrelativistic quantum mechanics treats the rest-mass oscillation frequency $`\omega_0 = mc^2/\hbar`$ as spatially uniform and discards it ($`\nabla(\omega_0\alpha) \equiv \mathbf{0}`$). Once general relativity is restored, the proper-time rate $`\alpha(\mathbf{x}) = d\tau/dt = \sqrt{-g_{00}(\mathbf{x})}`$ varies with position, turning $`\omega_0\alpha(\mathbf{x})`$ into a physical frequency field. **Paper I** establishes the universal spectral-gradient force law

$$
\mathbf{F} = -\hbar\,\nabla\omega\big|_{\mathbf{p}}
$$

by four independent routes, shows that static Newtonian/strong-field gravity and Rindler inertia arise from the *same* rest-frequency gradient $`-mc^2\nabla\alpha`$ (deriving $`m_g = m_i`$ and the Weak Equivalence Principle on a prescribed metric without invoking the geodesic equation), organizes all 19 non-nuclear classical and relativistic forces and spin precessions through $`O(c^{-2})`$, compresses all four Maxwell equations into one biquaternion equation, proves that configuration-space pair gravity generates unitary Bose–Marletto–Vedral (BMV) entanglement without virtual gravitons, and excludes deterministic nonlinear mean-field gravity (both static Schrödinger–Newton and radiative $`h_{ij}^\text{TT}[\langle\hat{T}_{\mu\nu}\rangle]`$).

---

## Significant Findings (Full Manuscript Summary)

### 1. The Force–Frequency Identity, Box-Truncation Bound, and Universality
- **Four independent derivations of $`\mathbf{F} = -\hbar\nabla\omega|_{\mathbf{p}}`$ (Sec. II.A & Theorem 1):** Hamilton's canonical equations, $`C^2`$ eikonal convective/advective cancellation via symmetry of the phase Hessian (reproducing Whitham's ray law $`\dot{\mathbf{k}} = -\nabla\omega`$ at every speed), the exact Legendre bridge $`\partial L/\partial\mathbf{x}|_{\dot{\mathbf{x}}} = -\partial H/\partial\mathbf{x}|_{\mathbf{p}}`$, and Ehrenfest's commutator identity $`d\langle\hat{\mathbf{p}}\rangle/dt = -\hbar\langle\nabla\hat{\omega}\rangle`$ all converge on one universal force law. Theorem 1 proves this expectation-value identity for *every* Hermitian Hamiltonian under explicit operator-domain and vanishing-boundary-term conditions, cleanly separating the Madelung–Bohm quantum potential $`Q = -(\hbar^2/2m)\nabla^2|\psi|/|\psi|`$ (whose mean force $`\langle\nabla Q\rangle \equiv \mathbf{0}`$ vanishes for decaying states, and whose hard-wall boundary counterexample is worked out explicitly in Supplement S2).
- **Exact far-tail phase-perturbation & box-truncation trace-distance bounds (Sec. II):** For any normalized state $`\psi = \psi_\text{core} + \psi_\text{tail}`$ with tail probability $`P_\text{tail} \le 1/2`$, modifying the exterior phase arbitrarily changes the state by at most pure-state trace distance $`d_\text{tr}(\psi, \psi') \le 2\sqrt{P_\text{tail}}`$, while hard box truncation $`\psi_\text{box} = \psi_\text{core}/\sqrt{1 - P_\text{tail}}`$ obeys the exact identity $`d_\text{tr}(\psi, \psi_\text{box}) = \sqrt{P_\text{tail}}`$ — bounding every projective measurement probability shift uniformly at a single instant (with causal padding $`cT`$ over finite duration $`T`$).

### 2. Gravity, Rindler Inertia, Strong-Field Schwarzschild, and Optical Refraction
- **Static Newtonian & strong-field Schwarzschild gravity from time dilation alone (Sec. III.A & Corollary 1):** Local position invariance (Axiom 7) fixes coordinate rest frequency $`\omega(\mathbf{x}) = \omega_0\alpha(\mathbf{x})`$, immediately giving static gravitational force $`\mathbf{F}_\text{grav} = -mc^2\nabla\alpha`$ without invoking the geodesic equation. Given weak-field Gauss's law $`\oint \nabla\alpha \cdot d\boldsymbol{\mathcal{S}} = 4\pi G M_\text{enc}/c^2`$, this recovers Newton's $`-GMm\hat{\mathbf{r}}/r^2`$. In the exact vacuum Schwarzschild exterior ($`r > R_s`$, $`\alpha = \sqrt{1 - R_s/r}`$), the exact Komar–Gauss flux $`\oint_{S^2}(\nabla_\text{prop}\alpha)\cdot d\boldsymbol{\mathcal{S}} = 4\pi GM/c^2`$ holds at every radius, and the coordinate SGM force, local proper accelerometer weight, and rope force at infinity satisfy the **exact strong-field triad**:

  $`\displaystyle \mathbf{F}_\text{SGM} = \mathbf{F}_\text{prop} = \alpha^{-1}\mathbf{F}_\infty = -\frac{GMm}{r^2\alpha}\hat{\mathbf{r}}`$

  (generalizing on arbitrary static spatial metrics $`h_{jk}`$ to $`m a_\text{prop} = \alpha^{-1}\sqrt{h^{jk}F_j F_k}`$).
- **Rindler inertia, $`m_g = m_i`$, and the Weak Equivalence Principle (Secs. III.B–III.D & Remark 1):** Transforming to a uniformly accelerating Rindler frame produces exact fractional lapse shift $`\delta\alpha = \mathbf{a}\cdot\delta\mathbf{x}/c^2`$ (out to the Rindler horizon $`c^2/a`$), yielding dynamic spectral gradient $`\nabla\omega = \omega_0\mathbf{a}/c^2 = m\mathbf{a}/\hbar`$ and inertial reaction $`\mathbf{F}_\text{in} = -m\mathbf{a} = -mc^2\nabla\alpha`$ with the *identical* rest-frequency prefactor $`\omega_0 = mc^2/\hbar`$. Zero net frequency gradient in the co-accelerating rest frame yields $`\mathbf{F} = m\mathbf{a}`$ and exact instantaneous-rest geodesic free fall $`a_c^k = -c^2\alpha_0\gamma^{ki}\partial_i\alpha`$, deriving $`m_g = m_i`$ and universality of free fall (consistent with MICROSCOPE $`\eta = (-1.5 \pm 2.7)\times 10^{-15}`$ and ALPHA-g antihydrogen $`(0.75 \pm 0.21)g`$). Gravity and inertia agree at first order ($`\nabla\omega`$) and separate cleanly at second order via the tidal Hessian $`\omega_0\partial_i\partial_j\alpha \leftrightarrow \omega_0 R_{0i0j}`$ (zero for linear Rindler $`\alpha`$, nonzero for curved gravity).
- **Light bending, gravitational wave response, and Gordon–Plebański constitutive optics (Secs. III.E & VII):** On weak-field isotropic metrics, massless dispersion $`\omega = c|\mathbf{k}|/n_\text{r}`$ acquires $`n_\text{r} = 1/\alpha^2`$ (exact isotropic Schwarzschild $`n_\text{r} = 4/[\alpha(1+\alpha)^2]`$), reproducing full GR light deflection $`4GM/(c^2 b_\text{imp})`$ and Shapiro delay via Fermat ray refraction, while Plebański's constitutive map $`\varepsilon_r^{ij} = \mu_r^{ij} = -\sqrt{-g}\,g^{ij}/g_{00}`$ locks constant vacuum impedance $`\mathcal{Z}_0`$ (zero normal reflection and zero static birefringence). In a gravitational-wave detector's Fermi frame, $`\alpha = 1 - \frac{1}{4c^2}\ddot{h}_{ij}^\text{TT}x_i x_j`$ immediately reproduces the tidal force $`+\frac{1}{2}m\ddot{h}_{ij}^\text{TT}x_j`$.

### 3. Three Coupling Classes, 19-Force Dirac Catalog, and Single-Equation Maxwell
- **Three disjoint coupling classes & gauge-forced additivity (Sec. IV.A, Table I & Remark 2):** Separates *geometric* ($`\omega = \omega_0\alpha`$, universal acceleration), *charge/additive* ($`\omega = \omega_0 + V/\hbar`$, forced uniquely to be linear in $`\Phi`$ by local gauge rephasing $`\lambda = -t\,\delta\Phi`$), and *Lorentz-scalar* ($`m(\mathbf{x}) = m_0 + V_\text{sc}/c^2`$) couplings.
- **19-row $`O(c^{-2})`$ force & spin-precession catalog (Secs. IV.B–IV.E, Table II):** Importing the curved-spacetime quaternionic Dirac master frequency equation from [Paper II](../02_quaternionic_dirac/), expands $`\hat{h}`$ through $`O(c^{-2})`$ into 8 structured terms covering 19 distinct forces and precessions — Newtonian & 1PN gravity, inertia, Coulomb/Lorentz/ponderomotive forces, Lense–Thirring frame dragging, Coriolis/Euler/centrifugal forces, Stern–Gerlach & Larmor ($`g_s = 2`$), Mashhoon spin-rotation & Barnett ($`g_g = 1`$), relativistic mass-velocity, electric Darwin, Thomas spin-orbit ($`\frac{1}{2}`$), Fokker–de Sitter geodetic precession ($`\frac{1}{2} + \gamma_\text{PPN}`$), inertial spin-orbit, and nuclear scalar spin-orbit — highlighting exact structural breaks between electromagnetism and gravitomagnetism.
- **Single-biquaternion Maxwell & Bianchi/Jacobi identity (Sec. IV.F):** Operator Jacobi associativity of the right-acting gauge derivatives directly yields homogeneous Maxwell ($`\nabla\cdot\mathbf{B} = 0`$, $`\nabla\times\mathbf{E} + \partial_t\mathbf{B} = \mathbf{0}`$), while the Riemann–Silberstein biquaternion $`\mathcal{F} = \mathbf{E}\cdot\mathbf{e} + \mathsf{i}c\mathbf{B}\cdot\mathbf{e}`$ collapses all four Maxwell equations with sources into $`(\mathbf{e}\cdot\nabla - (\mathsf{i}/c)\partial_t)\mathcal{F} = -\rho_q/\varepsilon_0 + \mathsf{i}\mu_0 c\,\mathbf{J}_q\cdot\mathbf{e}`$, matching the massless Weyl operator and enforcing charge conservation $`\partial_t\rho_q + \nabla\cdot\mathbf{J}_q = 0`$ automatically.

### 4. Canonical Structure, Rotational Spectral Gradients, Aharonov–Bohm, and Experimental Benchmarks
- **Lagrangian, Hamiltonian, Noether, and four-component SGM laws (Secs. V.A–V.C):** Proves exact action-phase equivalence $`L = \hbar\,d\theta/dt`$, $`S = \hbar\,\Delta\theta`$ (requiring retention of $`-\hbar\omega_0`$), dual canonical gradients ($`\dot{\mathbf{p}} = -\hbar\nabla\omega`$, $`\dot{\mathbf{x}} = +\hbar\nabla_{\mathbf{p}}\omega`$), temporal work-energy $`dE/dt = +\hbar\partial_t\omega`$, and the componentwise four-law $`dp_\mu/dt = -\hbar\partial_\mu\omega|_{\mathbf{p}}`$.
- **Angular spectral gradient, spin Doppler shift, & Euler's equations (Sec. V.D & Table III):** Derives $`\hat{\mathbf{n}}\cdot d(\mathbf{L}+\mathbf{S})/dt = -\hbar\partial\omega/\partial\vartheta`$, rotational frequency shift $`-\boldsymbol{\Omega}\cdot(\mathbf{L}+\mathbf{S})`$ (with spin quaternion half-integer winding $`\pm\frac{1}{2}`$ needing no time dilation), rigid-body Euler equations $`\mathbf{N}_\text{app} = \mathcal{I}\dot{\boldsymbol{\Omega}} + \boldsymbol{\Omega}\times\mathcal{I}\boldsymbol{\Omega}`$, and azimuthal phase-winding rate (contrasting orbital inertia $`\propto \dot{\boldsymbol{\Omega}}`$ with spin's purely gyroscopic $`\mathbf{S}\times\boldsymbol{\Omega}`$).
- **Aharonov–Bohm holonomy vs. Sagnac & experimental benchmarks (Secs. V.E, VI & Supplement S5):** Treats $`\Delta\theta_\text{AB} = (q/\hbar)\Phi_B`$ as right-holonomy of a flat connection with unchanged $`\omega`$ at fixed $`\mathbf{v}`$ (matching Caprez's zero arrival-time delay) vs. rotational Sagnac ($`\mathbf{B}_g = 2\boldsymbol{\Omega} \neq \mathbf{0}`$). Extracts force quantitatively from COW neutron interferometry ($`59.6\text{ rad}`$ predicted vs. $`54.3\text{ rad}`$ measured, $`9\%`$ sag), Peters–Chung–Chu Cs fountain ($`3\times 10^{-9}`$ precision on $`g`$, $`3.70\times 10^6\text{ rad}`$), Dobkowski $`^{87}`$Rb cubic $`T_\text{fall}^3`$ interferometry, Bothwell $`1\text{ mm}`$ optical-clock redshift ($`\Delta\alpha \approx 10^{-19}`$), LAGEOS ($`99 \pm 5\%`$), Gravity Probe B ($`37.2 \pm 7.2`$ vs. $`39.2\text{ mas/yr}`$), and the AC Josephson volt standard.

### 5. Scale Separation, Configuration-Space Gravity, BMV Entanglement, and Mean-Field Exclusions
- **Particle reach, Planck-force dimensional uniqueness, & Compton–Planck separation (Secs. VIII.A–VIII.B, Propositions 1–2 & Supplement S3):** Proves generic unbounded amplitude reach (unique continuation / Hegerfeldt) bounded causally by the particle horizon ($`\approx 46\text{ Glyr}`$) while keeping finite-variance localization; proves via a $`3\times 3`$ dimensional matrix ($`\det\mathsf{D} = 2`$) that $`F_P = c^4/G = 1.2103\times 10^{44}\text{ N}`$ is the unique $`(\hbar, c, G)`$ force monomial (zero $`\hbar`$ power) and **no combination of $`G`$ and $`c`$ alone carries dimensions of action**; quantifies the 19–22 order-of-magnitude Compton-to-Planck gap ($`m_P/m_p \approx 1.30\times 10^{19}`$, $`m_P/m_e \approx 2.39\times 10^{22}`$) and scale-invariant crossing-time phase $`GMm/(\hbar c)`$ ($`1.75\times 10^{-45}\text{ rad}`$ for two electrons vs. $`\alpha_\text{fs} = 1/137.036`$ for EM).
- **Unitary configuration-space gravity, 1PN EIH operator, & Bekenstein saturation (Secs. VIII.C–VIII.D, Corollaries 2–3, Propositions 3–4 & Supplement S8):** Static weak-field $`\alpha`$ and $`\Phi`$ act as constrained configuration-space Green-function sums ($`H_\text{grav,pair} = -\sum_{i<j} G m_i m_j / |\mathbf{x}_i - \mathbf{x}_j|`$) on $`\mathcal{H}_\text{mat}`$ with zero virtual graviton Fock states, conserving global probability at 100% and yielding exact BMV reduced purity

  $`\displaystyle \mathrm{tr}(\hat{\rho}_1(\tau)^2) = 1 - \frac{1}{2}\sin^2\!\left(\frac{\Delta\theta_\text{grav}}{2}\right)`$

  (maximal entanglement at $`\Delta\theta_\text{grav} = \pi`$; falsifiable by a calibrated null BMV experiment, Remark 4). Extends directly to a manifestly Hermitian 1PN Einstein–Infeld–Hoffmann cross-momentum operator $`H_\text{EIH}^\text{cross}`$ generating Lense–Thirring frame dragging on $`\mathcal{H}_\text{mat}`$, and demonstrates Bekenstein-to-BH horizon saturation $`S_\text{Bek}/k_B = [A(r)/(4\ell_P^2)](1 - \alpha(r)^2) \to A(R_s)/(4\ell_P^2)`$ without quantizing $`\alpha`$.
- **Exact exclusions of deterministic nonlinear mean-field gravity (Propositions 3(ii) & 5):**
  - *Static Schrödinger–Newton:* Two-site expectation-sourced gravity drives initially non-orthogonal states $`(p_A, p_B) = (\tfrac{1}{4}, \tfrac{3}{4})`$ from overlap $`\sqrt{3}/2`$ to exact orthogonality $`0`$ in finite time $`t_*^\text{SN} = \pi\hbar/(U_\text{self} - U_\text{cross})`$, violating linear unitarity and enabling superluminal Gisin signaling.
  - *Radiative mean-field $`h_{ij}^\text{TT}[\langle\hat{T}_{\mu\nu}\rangle]`$:* Even for two states with *identical* mass density $`T_{00}^{(0)} \equiv T_{00}^{(1)}`$ (zero SN drift) and orthogonal $`+/\times`$ quadrupoles, near-zone TT coupling orthogonalizes $`(\tfrac{1}{4}, \tfrac{3}{4})`$ at $`t_*^\text{rad} = \pi\hbar/\kappa_\text{rad}`$ and induces superluminal Bell gravitational-wave power bias $`\Delta P_\text{GW} = G\mathcal{Q}_0^2\Omega_\text{quad}^6/(10c^5) > 0`$ under collapsed-branch sourcing (uncollapsed sourcing stays ruled out by Page–Geilker). This sharpens the dynamical boundary addressed in [Paper III](../03_dynamical_fields/).
- **Declared external inputs / open boundaries (Secs. VII & IX):** Takes the gravitational field equations fixing $`\alpha, W, \mathbf{A}_g`$ (weak-field Gauss's law and Einstein's equations), the value of $`G`$, LPI, inhomogeneous EM source laws, 2.5PN radiation reaction/aberration cancellation, and quantized dynamical gravitational radiation as external inputs — directly closed in [Paper II](../02_quaternionic_dirac/) and [Paper III](../03_dynamical_fields/).

---

## Core Experimental Discriminants

- **BMV entanglement & mean-field exclusions:** Screened superposition interferometry separates unitary configuration-space pair gravity ($`\mathrm{tr}(\hat{\rho}_1(\tau)^2) = 1 - \frac{1}{2}\sin^2(\Delta\theta_\text{grav}/2)`$, $`S_\text{CHSH} \le 2\sqrt{2}`$) from strictly classical–quantum gravity (zero BMV entanglement) and deterministic nonlinear mean-field gravity (both static Schrödinger–Newton and radiative $`h_{ij}^\text{TT}[\langle\hat{T}_{\mu\nu}\rangle]`$, excluded via finite-time orthogonalization and superluminal Bell signaling).
- **Weak Equivalence Principle & nuclear vs. optical clock universality:** Predicts exact $`m_g = m_i`$ (consistent with MICROSCOPE $`10^{-15}`$ and ALPHA-g) and zero differential gravitational redshift between $`^{229}\text{Th}`$ nuclear clocks and $`^{87}\text{Sr}`$/$`^{27}\text{Al}^+`$ optical clocks to $`10^{-19}`$.
- **Interferometric & gravitomagnetic phase benchmarks:** Reproduces COW neutron interferometry, Peters–Chung–Chu Cs fountain ($`3\times 10^{-9}`$), Dobkowski $`^{87}\text{Rb}`$ cubic $`T_\text{fall}^3`$ phase, Bothwell $`1\,\mathrm{mm}`$ optical-clock redshift, Aharonov–Bohm zero arrival-time shift vs. Sagnac rotation, LAGEOS, and Gravity Probe B frame dragging.

---

## Symbolic & Numerical Verification Suite

Every displayed equation, numerical estimate, and supplement in [`sgm_full.tex`](sgm_full.tex) is verified in manuscript order with mandatory negative-control mutants (`mutant` / `numutant` deliberately corrupt a sign, coefficient, or factor and fail the suite unless caught):

| Script / Audit | Size | Checks | Coverage |
| :--- | ---: | ---: | :--- |
| [`verification/sgm_check.py`](verification/sgm_check.py) | 6,501 lines / 203 blocks | **1,015 / 1,015** | [`sgm_full.tex`](sgm_full.tex) in manuscript order: four force routes, trace distance, strong-field Schwarzschild triad, CODATA/experimental benchmarks, Compton–Planck ratios, BMV purity, SN & radiative mean-field exclusions, 1PN EIH operator, and Supplements S1–S8. |
| [`../common/verification/dag_check.py`](../common/verification/dag_check.py) | 561 lines | 3 editions | Verifies acyclic `\label`/`\ref` cross-references across `sgm_full.tex`, `sgm_medium.tex`, and `sgm_short.tex` (`0` violations). |

---

## Lean 4 Formalization (`SGMPaper1` + `SGMCommon`)

Paper I's formalization compiles on `leanprover/lean4:v4.36.0` + Mathlib4 (`fc4f59e5`) with `0` errors, `0` `sorry`s, and `0` custom axioms (`propext`, `Classical.choice`, `Quot.sound` only). Package [`lean/`](lean/) (`SGMPaper1`) contains Paper I's **2 exclusive modules** (`440` leaf lines, **9** public + **1** private = **10** proofs) and depends on shared [`../common/lean/`](../common/lean/) (`SGMCommon`, which holds the 5 shared modules co-used with Papers II–V):

| Module | Lines | Proofs | Core Theorems Formalized |
| :--- | ---: | ---: | :--- |
| [`lean/SGM/Basic/TraceDistance.lean`](lean/SGM/Basic/TraceDistance.lean) | 339 | 3 pub + 1 priv | `tail_phase_trace_distance`, `box_truncation_trace_distance` ($`d_\text{tr} = \sqrt{P_\text{tail}}`$), `pure_state_measurement_prob_diff_le_trace_distance` |
| [`lean/SGM/Basic/PhaseSpace.lean`](lean/SGM/Basic/PhaseSpace.lean) | 101 | 6 pub | `route_I_force_frequency`, `route_II_convective_cancellation`, `legendre_bridge`, `isotropic_refractive_index_expansion`, `magnetic_lorentz_zero_work`, `spectral_third_law` |
| *Shared via [`../common/lean/`](../common/lean/) (`SGMCommon`)* | 1,027 | 60 pub | `Dimensions.lean` (11), `QuaternionSpinor.lean` (25), `MaxwellBiquat.lean` (6), `CurvedKinematics.lean` (13), `WeightedHilbert.lean` (5) — see [`../common/README.md`](../common/README.md) |

---

## Reproducing Checks & Building from Source

For exact commands to run the 1,015-check Python suite, DAG audits across all three editions, Lean 4 build & kernel axiom audit, and LaTeX PDF compilation, see **[`verification/README.md`](verification/README.md)**.
