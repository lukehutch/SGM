# Spectral Gradient Mechanics (SGM)

**Five Research Papers, Independent Symbolic/Numerical Verification Suite, and Lean 4 Formalization**

| Dimension | Verified Scope |
| :--- | :--- |
| **Manuscripts** | **5 standalone papers × 3 lengths** (Full, Medium 17–19 pp., 4-page PRL) = **15 compiled PDFs** across 5 paper directories + shared [`bib/`](bib/) |
| **Python Verification** | **`4,583 / 4,583`** passing SymPy/NumPy/SciPy checks split by paper (`<paper>/verification/`) + shared tooling in [`common/verification/`](common/verification/) |
| **Lean 4 + Mathlib** | **`707`** proved theorems and lemmas (**447** public + **260** private) across **28** leaf modules split by paper (`<paper>/lean/`) + shared [`common/lean/`](common/lean/) |
| **Axiom & Citation Audit** | **`0`** `sorry`s, **`0`** custom axioms (**1,784** kernel declarations audited); **100%** full-text citation verification ([`bib.md`](common/verification/bib.md)) |

---

## Overview

In quantum mechanics, every particle oscillates at a frequency set by its energy ($`E = \hbar\omega`$), anchored by its rest-mass frequency $`\omega_0 = mc^2/\hbar`$. In empty flat space, that frequency is uniform everywhere. Once fields or gravity are present, however, the local oscillation frequency $`\omega(\mathbf{x}, \mathbf{p}) = H(\mathbf{x}, \mathbf{p})/\hbar`$ varies from place to place: potentials shift energy, and gravitational time dilation $`\alpha(\mathbf{x}) = \sqrt{-g_{00}}`$ slows clocks and matter waves deeper in a gravitational well.

**Spectral Gradient Mechanics (SGM)** unifies mechanical, electromagnetic, inertial, and gravitational forces under a single universal law—force is the negative spatial gradient of the wave function's frequency at fixed canonical momentum:

$$
\mathbf{F} = -\hbar\,\nabla\omega\big|_{\mathbf{p}}
$$

Five standalone, cross-verified papers develop this principle across the full physical hierarchy—from single-particle wave dynamics and the curved-spacetime quaternionic Dirac equation, to nonlinear Einstein and Maxwell field equations from Planck-scale vacuum information bandwidth, upward across 61 orders of magnitude to the cosmological horizon and radiative boundary, and inward to a quaternionic–octonionic derivation and completion of the Standard Model.

---

## The Five Papers

Each paper lives in its own directory containing its **full reference manuscript**, **journal-length medium edition** (17–19 pp.), **4-page *Physical Review Letters* (PRL) summary** (PDFs, LaTeX source, and thumbnails), and a **detailed theorem-by-theorem README**.

### 1. [Spectral Gradient Mechanics](01_spectral_gradient_mechanics/)
*Force as the gradient of wave function frequency, and time dilation as the origin of gravity and inertia* — Full (84 pp.) · Medium (19 pp.) · PRL (4 pp.) · **[Open Paper I Directory →](01_spectral_gradient_mechanics/)**

Establishes $`\mathbf{F} = -\hbar\nabla\omega|_{\mathbf{p}}`$ by four independent routes (Hamiltonian, eikonal/convective, Legendre, and Ehrenfest) and shows that static Newtonian/strong-field Schwarzschild gravity and Rindler inertia arise from the same rest-frequency gradient $`-mc^2\nabla\alpha`$ ($`m_g = m_i`$, Weak Equivalence Principle, $`\hbar`$ canceling identically). Compresses all four Maxwell equations into one biquaternion equation, proves the exact box-truncation trace-distance bound $`d_\text{tr} = \sqrt{P_\text{tail}}`$ and the dimensional absence of a pure-gravity action constant, shows unitary configuration-space pair gravity generates Bose–Marletto–Vedral (BMV) entanglement without virtual gravitons, and excludes deterministic nonlinear Schrödinger–Newton and radiative mean-field gravity via finite-time orthogonalization and superluminal Bell signaling.

### 2. [Quaternionic Reformulation of the Dirac Equation](02_quaternionic_dirac/)
*Deriving force laws from a quaternionic reformulation of the Dirac equation* — Full (94 pp.) · Medium (17 pp.) · PRL (4 pp.) · **[Open Paper II Directory →](02_quaternionic_dirac/)**

Derives the exact Hermitian master frequency operator $`\hat{\omega}`$ directly from the curved-spacetime minimally coupled Dirac equation over real quaternions ($`\mathbb{H}`$), where left multiplication generates spacetime spin rotations and right multiplication by $`e_3`$ generates quantum phase and gauge couplings. Proves exact positive/negative-frequency Riccati/Eriksen decoupling for both bounded and unbounded momentum operators (via a Lyapunov spectral gap), expands $`\hat{\omega}`$ into a pole-free convergent $`c^{-2}`$ catalog of all 19 non-nuclear forces and spin precessions (generating Darwin, Thomas $`\tfrac{1}{2}`$, and Fokker–de Sitter geodetic $`\gamma_\text{PPN} + \tfrac{1}{2}`$ couplings from one dressed product), proves four one-to-one $`O(\hbar^2)`$ relativistic Bohr–Sommerfeld quantization theorems, unifies curved Dirac and curved optical-gravity Maxwell evolution via Stone's theorem, and proves Hurwitz associativity uniquely selects $`\mathbb{H}`$ over $`\mathbb{O}`$ for spacetime evolution.

### 3. [Dynamical Field Equations from Vacuum Bandwidth](03_dynamical_fields/)
*Derivation of the dynamical field equations from the vacuum information bandwidth limit* — Full (69 pp.) · Medium (18 pp.) · PRL (4 pp.) · **[Open Paper III Directory →](03_dynamical_fields/)**

Closes the reverse arrow—proving matter-sourcing and fivefold pure scalar-lapse obstructions before deriving coupled biquaternionic Maxwell–Dirac dynamics and full nonlinear Einstein gravity $`G_{\mu\nu} + \Lambda g_{\mu\nu} = (8\pi G/c^4) T_{\mu\nu}`$ from three Planck-scale vacuum holographic bandwidth axioms (resolving *"time dilation causes gravity"* into an acyclic two-scale hierarchy $`\ell_P \ll \bar{\lambda}_C`$). Establishes exact flat-coordinate Plebański gravitational optics (zero classical geometric-optics birefringence), operational atomic Bohr ruler contraction resolving Einstein's 1911–1915 factor of two without double counting, exact decoupling of constant QFT vacuum energy alongside gravitating Casimir cavities, Local Position Invariance of the proper Planck aperture fixing a minimal kugelblitz floor ($`M_{\min} = m_P/\sqrt{2}`$, $`R_{s,\min} = \sqrt{2}\,\ell_P`$), biquaternionic self-dual Plebański–Ashtekar gravity with Dirac spectral induction, and an exhaustive three-branch radiative graviton trichotomy with six low-energy falsifiable tests.

### 4. [Planck to Hubble: Horizons, Gauss's Law, and the Radiative Boundary](04_planck_to_hubble/)
*Planck to Hubble: holographic horizons, Gauss's law, and the radiative boundary* — Full (55 pp.) · Medium (18 pp.) · PRL (4 pp.) · **[Open Paper IV Directory →](04_planck_to_hubble/)**

Bridges 61 orders of magnitude from the minimal kugelblitz cell to the cosmological Hubble sphere via seven parameter-free unconditional identities ($`u(R_H) = 1`$, $`T_\text{GH} S_{\min} = \hbar H`$, horizon power $`L_P/2`$, cosmic potential $`\chi_\text{cosmo} = 3/4`$ at $`\dot{G} = 0`$, and $`\pi^2`$ Margolus–Levitin refresh). Unifies Gauss's law, Komar flux, and Bekenstein saturation, uniquely selects $`\beta_\text{PPN} = 1`$ and the $`2\ell_P`$ stretched horizon from discrete cell-relay rules, tightens thermodynamic gravity via finite-patch Raychaudhuri control and fixed-volume causal-diamond equilibrium, reconciles cosmic CKN cutoffs with 14 TeV colliders via Hölder subadditivity, formulates all-orders Weyl-frame flat-space cosmology (temporal acceleration vs. spatial expansion), proves Stefan–Boltzmann ceilings forcing asymptotic logical reversibility and 6-tier GR back-pressure limits, and audits a cleanly separated conditional holographic bridge (Hypothesis H1: $`H_0^* = 68.7505 \pm 0.0015\,\mathrm{km\,s^{-1}\,Mpc^{-1}}`$, geometric $`\alpha_\text{fs}`$, and the $`10^{40}/10^{80}/10^{122}`$ ladder).

### 5. [Quaternionic–Octonionic Particle Theory](05_particle_theory/)
*Quaternionic–octonionic particle theory: validation and completion of the Standard Model* — Full (94 pp.) · Medium (18 pp.) · PRL (4 pp.) · **[Open Paper V Directory →](05_particle_theory/)**

Couples associative quaternions $`\mathbb{H}`$ ($`3+1`$D spin/time) to atemporal 7D octonions $`\mathrm{Im}\,\mathbb{O}`$ (internal classification) under four axioms (P1–P4), accounting for all **17 known Standard Model species** across three disjoint coupling slots and a four-spin tower ($`s = 0, \tfrac{1}{2}, 1, 2`$). Constructs the explicit 16-state $`\mathrm{Cl}(6)`$ generation with $`\mathbb{Z}_2`$-graded $`\mathrm{SU}(2)_L \times \mathrm{U}(1)_Y`$ intertwiners, proves exact charge quantization ($`Q_p + Q_e = 0`$, $`Q_n = -Q_\nu = 0`$), mirror-free three-generation packing ($`N_g = 3`$ from KM $`CP`$ violation vs. Albert's $`J_3(\mathbb{O})`$ ceiling), exact QCD von Laue gravitational equivalence ($`M_g = M_i`$), sharp flavor-sector obstructions, and bichiral wave foundations (Tsirelson wall $`2\sqrt{2}`$, Sorkin $`I_3 \equiv 0`$, and dynamical $`J_3(\mathbb{O})/E_{6(-26)}`$ collapse no-go). Structurally requires **three sterile Majorana neutrinos** ($`N_1, N_2, N_3`$; seesaw/$`0\nu\beta\beta`$, $`\frac{28}{79}`$ leptogenesis vs. Vissani naturalness, keV $`N_1`$ DM), adds **one optional right-$`e_3`$ QCD axion** ($`a`$), and explicitly excludes five hypothetical classes.

---

## Repository Structure

```text
SGM/
├── README.md                              # Top-level overview, briefs, global audits & build guide
├── 01_spectral_gradient_mechanics/        # Paper I: README, .tex/.pdf/thumbs, verification/, lean/ (SGMPaper1)
├── 02_quaternionic_dirac/                 # Paper II: README, .tex/.pdf/thumbs, verification/, lean/ (SGMPaper2)
├── 03_dynamical_fields/                   # Paper III: README, .tex/.pdf/thumbs, verification/, lean/ (SGMFields)
├── 04_planck_to_hubble/                   # Paper IV: README, .tex/.pdf/thumbs, verification/, lean/ (SGMHorizons)
├── 05_particle_theory/                    # Paper V: README, .tex/.pdf/thumbs, verification/, lean/ (SGMParticle)
├── bib/                                   # Shared BibTeX databases (references-sgm*.bib)
└── common/                                # Shared infrastructure used by >1 paper (see common/README.md)
    ├── verification/                      # dag_check.py, bib.md (14,086 lines), primary-source archives
    └── lean/                              # SGMCommon (8 shared Lean 4 modules + shared Mathlib4 cache)
```

---

## Particle Census & Core Experimental Discriminants

### Complete Particle Spectrum Derived and Excluded ([Paper V](05_particle_theory/))

| Category | Species & Deductive Status | Key Properties & Energy / Mass Scales | Primary Experimental Tests & Falsifiers |
| :--- | :--- | :--- | :--- |
| **Accounted SM Core (17 species)** | 12 spin-1/2 fermions (3 generations), 4 spin-1 gauge species ($`\gamma`$, 8 gluons, $`W^\pm, Z^0`$), 1 spin-0 Higgs ($`H`$) | Unified via 3 coupling classes & 4-spin tower ($`s=0,\tfrac{1}{2},1,2`$); $`Q_p + Q_e = 0`$, $`\rho_0 = 1`$, $`g_s = 2`$, $`N_g = 3`$, $`M_g = M_i`$ for 91–99% QCD proton mass | PDG 2024 EW/QCD precision, MICROSCOPE ($`10^{-15}`$), $`^{229}\text{Th}`$/$`^{87}\text{Sr}`$ clocks ($`10^{-19}`$), $`^{1}\text{H}`$ $`2S_{1/2}`$ Darwin shift (21.863 GHz) |
| **New Sector 1: Sterile Majorana Neutrinos** ($`N_1, N_2, N_3`$) | **Structurally required** as the 16th slot of each $`\mathrm{Cl}(6)`$ generation; $`Y_{\nu_R} = 0`$ locks $`Q_n = -Q_\nu = 0`$ alongside $`\mathcal{A}_{22Y}=0`$ ($`Q_p + Q_e = 0`$) | Spin-1/2 gauge singlets $`(\mathbf{1},\mathbf{1},0)`$, $`q = \mu_M = d_M = 0`$, $`\Delta L = 2`$. Type-I seesaw $`0\nu\beta\beta`$ IO $`m_3=0`$ band [18.48, 48.68] meV (global 18.44, $`3\sigma`$ quad 14.65 meV [14.61 global], box 14.28 meV; NO [1.50, 3.71] meV); Vissani naturalness ceiling $`M_R c^2 \le 7.21\times 10^6\text{--}2.88\times 10^7\,\mathrm{GeV}`$; leptogenesis $`B = \tfrac{28}{79}(B-L)`$; resonant/subdominant keV $`N_1`$ warm dark matter | **LEGEND-1000** ($`^{76}\text{Ge}`$) & **nEXO** ($`^{136}\text{Xe}`$); **SHiP / DUNE / LHC** displaced vertices; **XRISM / Athena** monochromatic X-ray line at 1–25 keV |
| **New Sector 2: Chiral-Phase QCD Axion** ($`a`$) | **Optional** Class III extension promoting static chiral rest-mass twist $`\theta_q`$ to a dynamical right-$`e_3`$ Peccei–Quinn phase below UV KSVZ/DFSZ mediator thresholds (decay constant $`f_a`$) | Spin-0 neutral pseudoscalar Goldstone boson; Vafa–Witten torque relaxes generic misalignment to $`\theta_\text{eff} \to 0`$ (suppressing $`d_n^{(\bar{\theta})}`$, with $`|\langle\theta_\text{eff}\rangle| \lesssim 10^{-10}`$ from $`|d_n| < 1.8\times 10^{-26}\,e\cdot\mathrm{cm}`$). Mass law $`(m_a c^2) f_a \approx (75.5\,\mathrm{MeV})^2`$; cold-DM window $`f_a \sim 10^9\text{--}10^{12}\,\mathrm{GeV}`$, $`m_a c^2 \sim 6\,\mu\mathrm{eV}\text{--}6\,\mathrm{meV}`$ | **ADMX, HAYSTAC, MADMAX, DMRadio** microwave haloscopes along the KSVZ/DFSZ band; **IAXO** solar helioscope (1–10 keV) |
| **Explicitly Excluded (5 classes)** | Deductively ruled out by the division-algebra axioms and vacuum-bandwidth gravitational closure | (1) 4th sequential chiral fermion generation under Axiom P1 ($`N_g \le 3`$); (2) independent particle-scale static/1PN gravitons ($`F_\text{grav}/F_\text{em} = 2.40\times 10^{-43}`$); (3) scalar GW breathing bosons ($`h_b = 0`$); (4) 3D nonlinear classical solitons; (5) super-Tsirelson ($`|S_\text{CHSH}| > 2\sqrt{2}`$), single-filter Sorkin violations ($`I_3 \neq 0`$), and dynamical $`J_3(\mathbb{O})/E_{6(-26)}`$ collapse states | FCC-hh & precision EW; LVK / ET / PTA polarizations; BMV interferometry ($`|\Phi_\text{ent}| = 0.314\,\mathrm{rad}`$); Bell no-signaling (Storz $`\hat{\Delta}_\text{NS} = 0.00321`$, excluding $`\lambda_1`$ by 55–88× at 95% CL); NV Sorkin ($`|\hat{\kappa}_3| + 1.96\sigma \approx 0.0105`$) |

### Core Gravitational & Cosmological Discriminants ([Papers I–IV](03_dynamical_fields/))

- **BMV entanglement & classical–quantum metrology:** Screened superposition interferometry separates unitary configuration-space gravity (Branch I, $`S_\text{CHSH} \le 2\sqrt{2}`$) from strictly classical–quantum gravity (Branch II, zero BMV entanglement, already compressed 15–25 orders of magnitude).
- **Zero gravitational birefringence & 2PN strong-field shadow:** Predicts identically zero $`O(\lambda^0)`$ gravitational polarization splitting ($`\Delta c_\text{pol}/c = 0`$) and exact GR photon-ring/ISCO parameters ($`b_\text{crit} = 3\sqrt{3}\,r_g`$, $`r_\text{ISCO} = 6r_g`$), separating GR from scalar/exponential optical metrics at ngEHT and LISA.
- **Confined Casimir weight vs. bulk vacuum decoupling:** Confined Casimir energy gravitates at $`1\times E_\text{Cas}/c^2`$ (Archimedes-class tests) and couples to TT gravitational waves ($`+2\rho_\text{Cas} h_+`$), whereas uniform Lorentz-invariant QFT zero-point energy decouples identically.
- **Nuclear vs. optical clock universality:** Predicts zero differential gravitational redshift and zero secular drift between $`^{229}\text{Th}`$ nuclear clocks and $`^{87}\text{Sr}`$/$`^{27}\text{Al}^+`$ optical clocks to $`10^{-19}`$.
- **Cosmological duality, flatness, & CMB distortions:** Enforces Etherington duality $`D_L = (1+z)^2 D_A`$ (for conserved photons), common vacuum GW/EM null rays in geometric optics, strict spatial flatness ($`k = 0`$) without a dynamical dark-energy field under constant-$`\Lambda`$ temporal acceleration, and strict redshift isentropicity ($`\dot{S}_{\gamma,\text{redshift}} \equiv 0`$, bounded by COBE/FIRAS $`|y| < 1.5\times 10^{-5}`$).
- **Conditional holographic-bridge precision $`H_0^*`$ test:** Cleanly separated from unconditional theorems, Hypothesis H1 predicts $`H_0^* = 68.7505 \pm 0.0015\,\mathrm{km\,s^{-1}\,Mpc^{-1}}`$ (uncertainty dominated by $`\delta G/G = 2.25\times 10^{-5}`$), testable by sub-percent convergence across CMB, BAO, TRGB, and Cepheid measurements.

---

## Symbolic & Numerical Verification Suites

Every displayed equation, numerical estimate, and spectral bound across all five papers is checked independently in per-paper Python (SymPy, NumPy, SciPy, mpmath) suites paired with **mandatory negative-control mutants** (`mutant` / `numutant` deliberately corrupt a sign, factor, or operator order; the test fails unless the corruption is caught), with cross-paper linting and citation audits in [`common/verification/`](common/verification/):

| Script / Audit | Size | Checks | Coverage |
| :--- | ---: | ---: | :--- |
| [`01_spectral_gradient_mechanics/verification/sgm_check.py`](01_spectral_gradient_mechanics/verification/sgm_check.py) | 6,501 lines / 203 blocks | **1,015 / 1,015** | [`01_spectral_gradient_mechanics/sgm_full.tex`](01_spectral_gradient_mechanics/sgm_full.tex) in manuscript order: four force routes, trace distance, strong-field Schwarzschild triad, CODATA/experimental benchmarks, Compton–Planck ratios, BMV purity, SN & radiative mean-field exclusions, 1PN EIH operator, and Supplements S1–S8. |
| [`02_quaternionic_dirac/verification/sgm_wavefn_check.py`](02_quaternionic_dirac/verification/sgm_wavefn_check.py) | 11,323 lines / 402 blocks | **1,680 / 1,680** | [`02_quaternionic_dirac/sgm_wavefn_full.tex`](02_quaternionic_dirac/sgm_wavefn_full.tex) in manuscript order: quaternionic Weyl/Dirac & Maxwell biquaternions, Riccati/Eriksen decoupling, unbounded Lyapunov gap, $`c^{-2}`$ operators, WKB & Bohr–Sommerfeld Theorems 1–4, Fano octonion obstructions, and horizon Zitterbewegung limits. |
| [`02_quaternionic_dirac/verification/worked_example.py`](02_quaternionic_dirac/verification/worked_example.py) | 296 lines | Spectral bench | Fourier-grid diagonalization testbench for Paper II Theorems 1, 2, and 4 across inhomogeneous magnetic, electric, and curved static gravitational profiles. |
| [`03_dynamical_fields/verification/sgm_fields_check.py`](03_dynamical_fields/verification/sgm_fields_check.py) | 4,946 lines / 115 blocks | **722 / 722** | [`03_dynamical_fields/sgm_fields.tex`](03_dynamical_fields/sgm_fields.tex) in manuscript order: scalar no-go & Lovelock uniqueness, vacuum bandwidth Einstein derivation, vacuum decoupling & Casimir–GW reciprocity, flat-space Hessian Riemann reduction & Jacobi–Maupertuis geodesics, proper Planck LPI & kugelblitz floor, self-dual unification, torsion, and radiative trichotomy. |
| [`04_planck_to_hubble/verification/sgm_horizons_check.py`](04_planck_to_hubble/verification/sgm_horizons_check.py) | 3,088 lines / 68 blocks | **580 / 580** | [`04_planck_to_hubble/sgm_horizons.tex`](04_planck_to_hubble/sgm_horizons.tex) in manuscript order: Gauss–Komar–Bekenstein unification, cell-relay $`\beta_\text{PPN} = 1`$ & 220-digit `mpmath` stretched horizon, Fubini & MVEH closure, 7 Planck-to-Hubble identities, Hölder CKN consistency, conditional $`H_0^*`$/QCI/$`\alpha_\text{fs}`$/$`N_\text{holo}^k`$ audit, temporal-acceleration flatness/drift/conformal Friedmann/BL/FIRAS audit, SBNI & Reeb–Wolf erasure, GR back-pressure & Hawking ML budget, and CHSH/BMV lifting. |
| [`05_particle_theory/verification/sgm_particle_check.py`](05_particle_theory/verification/sgm_particle_check.py) | 6,447 lines / 70 blocks | **586 / 586** | [`05_particle_theory/sgm_particle.tex`](05_particle_theory/sgm_particle.tex) in manuscript order: chiral rotors, Gordon/Eriksen Zitterbewegung cloud, biquaternionic photons, QCD Casimirs & trace-anomaly equivalence, $`\mathrm{Cl}(6)`$ 16-state generation with $`\mathbb{Z}_2`$-graded $`\mathrm{SU}(2)_L\times\mathrm{U}(1)_Y`$ intertwiners & Majorana neutrality, seesaw/leptogenesis/$`0\nu\beta\beta`$, axion Strong CP, $`J_3(\mathbb{O})`$ Gisin vs. stochastic martingale audits, and Koide/fixed-slice $`F_4`$ stationarity. |
| [`common/verification/dag_check.py`](common/verification/dag_check.py) | 561 lines | 15 manuscripts | Enforces manuscript-order equation alignment, acyclic backward `Derived from` DAGs (incl. self-dependency & empty-derivation rejection and `--strict` coverage), and zero unresolved `\label`/`\ref` chains across all 15 `.tex` files (`0` violations). |
| [`common/verification/bib.md`](common/verification/bib.md) | 14,086 lines | **100%** verified | Full-text literature verification grounding citations directly against primary texts across all five papers (with 32 archived source packages in [`common/verification/source/`](common/verification/source/)). |

---

## Lean 4 Formalization (Per-Paper Packages + [`common/lean/`](common/lean/))

The entire Lean 4 formalization across all five papers compiles cleanly across six Lake packages (sharing one Mathlib4 checkout in `common/lean/.lake/packages` via `packagesDir`) with zero errors, zero unused-variable warnings, zero `sorry`s, and zero custom axioms.

| Metric | Verified Result |
| :--- | :--- |
| **Toolchain** | `leanprover/lean4:v4.36.0` + Mathlib4 (`fc4f59e5`) |
| **Packages** | [`common/lean/`](common/lean/) (`SGMCommon`, 8 shared modules) + [`01_spectral_gradient_mechanics/lean/`](01_spectral_gradient_mechanics/lean/) (`SGMPaper1`, 2) + [`02_quaternionic_dirac/lean/`](02_quaternionic_dirac/lean/) (`SGMPaper2`, 6) + [`03_dynamical_fields/lean/`](03_dynamical_fields/lean/) (`SGMFields`, 3) + [`04_planck_to_hubble/lean/`](04_planck_to_hubble/lean/) (`SGMHorizons`, 3) + [`05_particle_theory/lean/`](05_particle_theory/lean/) (`SGMParticle`, 6) |
| **Build command & status** | `lake build` in each package (`-Dlinter.unusedVariables=true`) — **PASS** (`0` errors, `0` source/tactic warnings; Lean 4.36 prints Mathlib `module`-system import advisories) |
| **Codebase size** | **28** leaf modules (+ 6 package umbrellas), **22,269** lines |
| **Proved declarations** | **447** public `theorem` / `lemma` proofs + **260** private helpers = **707** total |
| **Axiom audit (`Lean.collectAxioms`)** | **`1,784`** `SGM.*` kernel declarations audited: **`0`** `sorry`, **`0`** `admit`, **`0`** custom `axiom` — strictly `propext`, `Classical.choice`, `Quot.sound` only |

External classical-analysis inputs (such as Olver's uniform Airy matching in the Bohr–Sommerfeld assembly) are never declared as global axioms; they are passed explicitly as typed hypothesis structures (`MonotoneScalarMatchingData` in `02_quaternionic_dirac/lean/SGM/Semiclassical/LevelTheorems.lean`) so every assumption stays visible in each theorem's type signature.

```text
common/lean/ (SGMCommon — 8 shared modules + Mathlib4 cache)
  ├──▶ 01_spectral_gradient_mechanics/lean/ (SGMPaper1 — 2 Paper I modules)
  ├──▶ 02_quaternionic_dirac/lean/          (SGMPaper2 — 6 Paper II modules)
  └──▶ 03_dynamical_fields/lean/            (SGMFields — 3 Paper III modules)
         ├──▶ 04_planck_to_hubble/lean/     (SGMHorizons — 3 Paper IV modules)
         └──▶ 05_particle_theory/lean/      (SGMParticle — 6 Paper V modules)
```

<details>
<summary><strong>Browse All 28 Lean 4 Modules Across All 6 Packages (22,269 lines, 707 proofs)</strong></summary>

#### Shared Foundational Package — [`common/lean/`](common/lean/) (`SGMCommon`, 8 modules used by > 1 paper)
| Module | Lines | Core Theorems Formalized |
| :--- | ---: | :--- |
| `SGM/Basic/Dimensions.lean` | 138 | `no_grav_action_constant`, `dimMatrix_det` ($`\det = 2`$), `dimMatrix_mul_inv`, `planck_force_cancel_hbar`, `hbar_cancels_grav_force`, `radians_per_crossing_scale_invariant` |
| `SGM/Algebra/QuaternionSpinor.lean` | 179 | `e1_sq`..`e1_mul_e3`, `vector_quaternion_product`, `quatToSpinor_spinorToQuat`, `sigma1_eq_quat`..`neg_i_sigma3_eq_left_e3`, `spinQuat_matches_pauli`, `spinQuat_right_phase_invariant`, `spinQuat_left_rotor` |
| `SGM/Algebra/BimoduleOctonions.lean` | 482 | `quat_bimodule_commutator`, `linearMap_jacobi`, `single_elem_closure_iff_assoc`, Fano `Oct` (`normSq_mul`, `left_alternative`, `right_alternative`, `commutant_collapse`, `no_commuting_complex_structure`, `oct_element_jacobi_failure`, `oct_clifford_anticomm`, `d7_real_symbol_elliptic`), `bimoduleFlow_ode`, `bimoduleFlow_norm_blowup` |
| `SGM/Algebra/WeylUniqueness.lean` | 124 | `twoSidedOp_linearIndependent` (16-element basis), `scalar_op_uniqueness`, `majoranaConj`, `majoranaConj_sq`, `majoranaConj_anticomm_e3`, `majoranaConj_comm_left`, `majoranaConj_normSq` |
| `SGM/Differential/MaxwellBiquat.lean` | 170 | `div_curl_zero`, `faraday_from_potentials`, `charge_conservation_from_maxwell`, `rs_vector_energy_density`, `optical_maxwell_factorization`, `congruence_symmetric` |
| `SGM/Differential/CurvedKinematics.lean` | 393 | `schwarzschild_strong_field_triad`, `isotropic_schwarzschild_proper_accel`, `general_static_slice_proper_accel_norm`, `equivalence_principle_freefall`, `grav_pair_counting_3`, `bmv_entanglement_purity`, `sn_two_site_orthogonalization`, `eih_sandwich_symmetric`, `radiative_meanfield_gw_power_bias`, `bekenstein_bh_saturation`, `horizon_zitter_and_tolman_gap` |
| `SGM/Operators/WeightedHilbert.lean` | 147 | `weighted_norm_equiv_integral`, `lapse_rescaling_isometry`, `weighted_to_unweighted_symmetric`, `ehrenfest_commutator_derivative`, `sgm_ehrenfest_force_law` |
| `SGM/Operators/CInverseSeries.lean` | 330 | `riccatiQ_contraction`, `W_binomial_ball_bound`, `cauchy_truncation_remainder`, `lapse_kinetic_identity`, `dressed_square_first_order`, `lorentz_scalar_dressing_split`, `geodetic_ppn_coefficient`, `app_a6_shift_counterexample` |

#### Paper I — [`01_spectral_gradient_mechanics/lean/`](01_spectral_gradient_mechanics/lean/) (`SGMPaper1`, 2 exclusive modules)
| Module | Lines | Core Theorems Formalized |
| :--- | ---: | :--- |
| `SGM/Basic/TraceDistance.lean` | 339 | `tail_phase_trace_distance`, `box_truncation_trace_distance` ($`d_\text{tr} = \sqrt{P_\text{tail}}`$), `pure_state_measurement_prob_diff_le_trace_distance` |
| `SGM/Basic/PhaseSpace.lean` | 101 | `route_I_force_frequency`, `route_II_convective_cancellation`, `legendre_bridge`, `isotropic_refractive_index_expansion`, `magnetic_lorentz_zero_work`, `spectral_third_law` |

#### Paper II — [`02_quaternionic_dirac/lean/`](02_quaternionic_dirac/lean/) (`SGMPaper2`, 6 exclusive modules)
| Module | Lines | Core Theorems Formalized |
| :--- | ---: | :--- |
| `SGM/Differential/AbstractDerivations.lean` | 115 | `operator_jacobi`, `deriv_right_fe3_commutator`, `four_by_four_operator_table` |
| `SGM/Operators/RiccatiDecoupling.lean` | 557 | `riccatiMap_norm_le`, `riccatiMap_lipschitz`, `riccati_exists_unique_fixed_point`, `eriksen_block_decoupling` (full 2×2 matrix unitarity & off-diagonal annihilation), `unbounded_P_lyapunov_coercivity`, `unbounded_P_spectral_gap`, `unbounded_P_graph_contraction` |
| `SGM/Semiclassical/WKBPrecession.lean` | 280 | `wkb_square_terminates_hbar2`, `quasimode_spectral_distance_sq`, `lem_grav_spin_identities`, `crossed_field_ellipse_and_spin_angle`, `crossed_tanh_shape_invariance`, `crossed_tanh_zero_remainder`, `crossed_tanh_termination_positivity` |
| `SGM/Semiclassical/ActionAndLabels.lean` | 602 | `lem_levels_action_one_to_one`, `mod_pi_unique_continuous_rep`, `lem_phase_action`, `continuous_int_valued_const_on_Icc`, `lem_labels_part_b`, `lem_labels_part_c`, `lem_monotone_quadratic_bound` |
| `SGM/Semiclassical/SturmComparison.lean` | 182 | `prufer_angle_ode`, `sturm_comparison_source_positivity`, `riccati_tail_band_invariance`, `wronskian_vanish_iff_angle_diff` |
| `SGM/Semiclassical/LevelTheorems.lean` | 535 | `crossed_field_boost_congruence`, `hellmann_feynman_strict_negativity`, `strictly_neg_deriv_at_zeros_at_most_one_zero`, `thm_levels_crossed_one_to_one`, `grav_unweighted_weyl_form_identity`, `thm_levels_monotone_one_to_one` |

#### Paper III — [`03_dynamical_fields/lean/`](03_dynamical_fields/lean/) (`SGMFields`, 3 modules, 88 proofs)
| Module | Lines | Core Theorems Formalized |
| :--- | ---: | :--- |
| `SGM/Fields/ScalarNoGoAndLovelock.lean` | 1,001 | 28 public proofs: `nordstrom_scalar_gravity_obstruction`, `static_lapse_only_obstruction`, `ppn_1pn_uniqueness`, `matter_only_variation_obstruction`, `lovelock_4d_uniqueness_and_higher_vanishing`, `schwarzschild_exact_nonlinear_vacuum_and_komar`, `biquat_sl2c_lorentz_invariance`, `rindler_unruh_clausius_einstein_coupling`, `null_cone_symmetric_tensor_uniqueness`, `bianchi_fixes_cosmological_constant` |
| `SGM/Fields/SelfDualAndRadiative.lean` | 1,191 | 31 public proofs: `quaternionic_dirac_self_adjoint_and_interaction`, `simplicity_hodge_and_maxwell_unification`, `plebanski_scalar_curvature_and_holst_bianchi`, `weyl_rs_tt_wave_equation`, `euclidean_clifford_4x4_identities`, `sm_sakharov_sign_and_kabat_audit`, `einstein_cartan_axial_torsion_and_static_weyl`, `locc_preserves_separability` (with `PosSemidef`, Peres–Horodecki PPT & `bellPhiPlus_not_separable`), `radiative_trichotomy_branch0_and_branch1`, `belenchia_wald_complementarity_bound`, `postquantum_cq_diffusion_decoherence_tradeoff` |
| `SGM/Fields/BandwidthGravity.lean` | 2,475 | 29 public proofs: `planck_bandwidth_identities`, `bandwidth_balance_uniquely_fixes_einstein_tensor`, `plebanski_perfect_square_zero_birefringence`, `stationary_plebanski_perfect_square_zero_birefringence`, `tt_wave_fermi_sgm_and_spin2_necessity`, `spin0_breathing_wave_michelson_null`, `vacuum_energy_null_horizon_decoupling`, `horizon_entropy_lambda_identity`, `casimir_gw_reciprocity_vs_bulk_vacuum`, `two_scale_acyclicity_theorem`, `flat_space_hessian_and_schwarzschild_harmonic`, `jacobi_maupertuis_all_orders_flat_geodesics`, `unwarped_planck_substrate_and_kugelblitz_floor` |

#### Paper IV — [`04_planck_to_hubble/lean/`](04_planck_to_hubble/lean/) (`SGMHorizons`, 3 modules, 59 proofs)
| Module | Lines | Core Theorems Formalized |
| :--- | ---: | :--- |
| `SGM/Horizons/GaussAndRelay.lean` | 919 | 21 public proofs: `kugelblitz_floor_identities`, `four_way_gauss_bekenstein_unification`, `weak_gravity_accessibility_bounds`, `cell_relay_planck_area_uniqueness`, `komar_gauss_uniquely_selects_profile1`, `stretched_horizon_root_exists_unique_and_enclosed`, `stretched_horizon_tolman_temperature_identity`, `canonical_uncertainty_invariance_and_mixed_frame_bound` |
| `SGM/Horizons/HorizonThermodynamics.lean` | 1,364 | 22 public proofs: `hasDerivAt_raychaudhuriExpansion_ode`, `fubini_leading_raychaudhuri_and_clausius_mismatch`, `mveh_quadruple_cancellation_einstein`, `hubble_dual_saturation_and_landauer_bridge`, `hubble_planck_power_and_potential_census`, `horizon_average_marginal_equipartition_and_tperp`, `finset_holder_quarter_three_quarters`, `ckn_multiscale_subadditivity`, `conditional_em_bridge_closure`, `qci_and_fine_structure_geometric_bridge`, `qci_four_partitions_zitterbewegung_and_action_scale`, `large_numbers_and_vacuum_catastrophe_bridge` |
| `SGM/Horizons/CosmologyAndRadiative.lean` | 905 | 16 public proofs: `hasDerivAt_weylHubble_and_deceleration`, `weyl_deSitter_kinematics`, `weyl_propagation_deceleration_and_unruh_gh`, `weyl_period_dilation_and_disk_skew`, `temporal_accel_drift_conformal_friedmann_bl_and_relaxation`, `hasDerivAt_weyl_isentropic_and_etherington`, `rad_erasure_to_ckn_three_quarters_rpow`, `photon_sphere_strong_field_radiative_factor`, `asymptotic_reversibility_bound`, `merged_bijection_coproduct_sbni`, `reeb_wolf_decoherence_vs_erasure_split`, `grav_backpressure_shell_test_central_and_hawking_budget`, `huygens_spherical_shell_flux_conservation`, `deterministic_local_chsh_bound_and_tsirelson_gap` |

#### Paper V — [`05_particle_theory/lean/`](05_particle_theory/lean/) (`SGMParticle`, 6 modules, 95 public + 259 private proofs)
| Module | Lines | Core Theorems Formalized |
| :--- | ---: | :--- |
| `SGM/Particle/ChiralRotor.lean` | 653 | 26 public proofs: `polar_quat_factorization`, `chiral_rotor_double_frequency`, `dirac_bilinears_match_complex_spinor`, `yvon_takabayasi_fierz_identities`, `majorana_forbids_u1_charge`, `majorana_weyl_dirac_compatibility_and_zero_moments`, `composite_dirac_coulomb_virial_equivalence` |
| `SGM/Particle/GordonAndCloud.lean` | 885 | 18 public (+ 5 private) proofs: `gordon_rest_gs_two_and_zero_edm`, `gordon_spin_current_conserved`, `eriksen_zitterbewegung_cloud_and_darwin`, `eriksen_berry_shift_and_thomas_half`, `majorana_16_bilinear_symmetry_audit`, `n_particle_pauli_exclusion`, `bell_chsh_singlet_tsirelson`, `povm_no_signaling` |
| `SGM/Particle/FourForcesAndSM.lean` | 2,897 | 22 public (+ 98 private) proofs: `su3_witt_generators_casimir_and_lie_algebra`, `cl6_s16_chiral_electroweak_action`, `sm_16state_b_minus_l_neutrality_split`, `qcd_color_singlet_casimirs`, `qcd_beta0_asymptotic_freedom`, `qcd_meson_singlet_wong_and_cornell_force`, `laue_trace_anomaly_grav_equivalence`, `electroweak_higgs_mass_matrix_and_rho`, `sm_16state_majorana_fixes_charge_quantization`, `seesaw_det_trace_and_product`, `cl6_one_generation_16d_module`, `chiral_su2_forbids_bare_mass`, `jarlskog_rephasing_invariant` |
| `SGM/Particle/PhotonAndLocalization.lean` | 959 | 5 public (+ 6 private) proofs: `biquat_photon_helicity_energy_poynting`, `photon_berry_monopole_curvature` (direct `HasDerivAt` of spherical polarization basis), `pure_state_box_truncation_trace_distance`, `eriksen_unitary_diagonalization`, `zych_clock_visibility_and_mott_decay` |
| `SGM/Particle/Octonionic7D.lean` | 1,920 | 9 public (+ 70 private) proofs: `oct_7d_baccab_jacobi_and_malcev`, `oct_k3_trotter_moufang_defect`, `oct_transverse_associator_eq_commutator`, `gisin_signaling_and_j3o_peirce_sorkin`, `g2_derivation_stabilizer_chain`, `stochastic_j3o_born_martingale_instrument`, `oct_left_commutant_collapse`, `spin8_hopf_characteristic_classes` |
| `SGM/Particle/SevenFrontiers.lean` | 2,374 | 15 public (+ 80 private) proofs: `albert_j3_oct_freudenthal_cubic`, `albert_j3_oct_jordan_identity`, `albert_jn_oct_jordan_obstruction` (constructive `∀ n ≥ 4`), `three_generation_bracket`, `quaternionic_axion_vafa_witten_minimum`, `vissani_seesaw_hierarchy_scaling`, `ew_sphaleron_baryon_conversion_ratio`, `mirror_free_3gen_and_cl6_weinberg`, `koide_f4_deg_lt_6_slice_obstruction_and_cone_equiv`, `u3_6_flavor_count_and_singh_koide` |

</details>

---

## Reproducing All Checks

### 1. Symbolic/Numerical Suites, Spectral Testbench & DAG Audit

```bash
# Check equation ordering, labels, references, and derivation DAGs across all 15 manuscripts
python3 common/verification/dag_check.py 01_spectral_gradient_mechanics/sgm_full.tex
python3 common/verification/dag_check.py 02_quaternionic_dirac/sgm_wavefn_full.tex
python3 common/verification/dag_check.py --strict 03_dynamical_fields/sgm_fields.tex 03_dynamical_fields/verification/sgm_fields_check.py
python3 common/verification/dag_check.py --strict 04_planck_to_hubble/sgm_horizons.tex 04_planck_to_hubble/verification/sgm_horizons_check.py
python3 common/verification/dag_check.py 05_particle_theory/sgm_particle.tex 05_particle_theory/verification/sgm_particle_check.py
for f in 0*_*/*_{medium,short}.tex; do python3 common/verification/dag_check.py "$f"; done

# Run all 5 SymPy/NumPy/SciPy verification suites (4,583/4,583 checks with negative-control mutants)
uv run --python 3.12 --with sympy --with scipy --with numpy python3 01_spectral_gradient_mechanics/verification/sgm_check.py
uv run --python 3.12 --with sympy --with scipy --with numpy python3 02_quaternionic_dirac/verification/sgm_wavefn_check.py
uv run --python 3.12 --with sympy --with scipy --with numpy python3 03_dynamical_fields/verification/sgm_fields_check.py
uv run --python 3.12 --with sympy --with scipy --with numpy --with mpmath python3 04_planck_to_hubble/verification/sgm_horizons_check.py
uv run --python 3.12 --with sympy --with scipy --with numpy python3 05_particle_theory/verification/sgm_particle_check.py

# Run numerical Fourier-grid spectral testbench for Paper II Theorems 1, 2, and 4
uv run --python 3.12 --with numpy --with scipy python3 02_quaternionic_dirac/verification/worked_example.py
```

### 2. Building Any Manuscript from Source

From inside any paper directory, point `BIBINPUTS` at [`bib/`](bib/) when running `bibtex`:

```bash
cd 03_dynamical_fields
mkdir -p /tmp/latex-build
BIB="$(realpath ../bib)"
pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_fields.tex
(cd /tmp/latex-build && BIBINPUTS="$BIB:" bibtex sgm_fields)
pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_fields.tex
pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_fields.tex
```

### 3. Lean 4 Build & Axiom Audit

Build `common/lean` first (downloads/caches Mathlib4 once into `common/lean/.lake/packages`), then any or all per-paper packages:

```bash
for pkg in \
  common/lean \
  01_spectral_gradient_mechanics/lean \
  02_quaternionic_dirac/lean \
  03_dynamical_fields/lean \
  04_planck_to_hubble/lean \
  05_particle_theory/lean; do
  (cd "$pkg" && lake build)
done

# Verify zero sorry / admit / custom axiom declarations across all 6 packages
! grep -rnE "\b(sorry|admit)\b|^\s*axiom\b" common/lean/SGM 0*_*/lean/SGM

# Inspect kernel axioms for flagship theorems in each paper package
# (Use `lake lean <file>` rather than bare `lake env lean` so Lake supplies
# the multi-package module setup map across `common/lean` and paper packages.)
audit_axioms() {
  local pkg="$1" tmp
  tmp="$(mktemp /tmp/sgm_axioms_XXXXXX.lean)"
  cat > "$tmp"
  (cd "$pkg" && lake lean "$tmp")
  rm -f "$tmp"
}
audit_axioms 01_spectral_gradient_mechanics/lean <<'EOF'
import SGMPaper1
#print axioms SGM.Basic.no_grav_action_constant
#print axioms SGM.Basic.box_truncation_trace_distance
#print axioms SGM.Basic.route_I_force_frequency
EOF
audit_axioms 02_quaternionic_dirac/lean <<'EOF'
import SGMPaper2
#print axioms SGM.Operators.riccati_exists_unique_fixed_point
#print axioms SGM.Operators.eriksen_block_decoupling
#print axioms SGM.Operators.unbounded_P_graph_contraction
#print axioms SGM.Semiclassical.thm_levels_crossed_one_to_one
#print axioms SGM.Semiclassical.thm_levels_monotone_one_to_one
EOF
audit_axioms 03_dynamical_fields/lean <<'EOF'
import SGM.Fields
#print axioms SGM.Fields.bandwidth_balance_uniquely_fixes_einstein_tensor
#print axioms SGM.Fields.unwarped_planck_substrate_and_kugelblitz_floor
#print axioms SGM.Fields.radiative_trichotomy_branch0_and_branch1
EOF
audit_axioms 04_planck_to_hubble/lean <<'EOF'
import SGM.Horizons
#print axioms SGM.Horizons.four_way_gauss_bekenstein_unification
#print axioms SGM.Horizons.mveh_quadruple_cancellation_einstein
#print axioms SGM.Horizons.grav_backpressure_shell_test_central_and_hawking_budget
EOF
audit_axioms 05_particle_theory/lean <<'EOF'
import SGM.Particle
#print axioms SGM.Particle.cl6_one_generation_16d_module
#print axioms SGM.Particle.stochastic_j3o_born_martingale_instrument
#print axioms SGM.Particle.koide_f4_deg_lt_6_slice_obstruction_and_cone_equiv
EOF
```
