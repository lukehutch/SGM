# Quantum Wave Dynamics, Spacetime, Horizons, and Particle Theory

**Five Standalone Research Papers with Independent Symbolic/Numerical Verification and Machine-Checked Lean 4 Formalization**

---

## Overview

This repository houses a five-paper theoretical physics program tracing a single continuous logical thread across the full physical hierarchy—from single-particle relativistic wave kinematics and curved-spacetime quaternionic Dirac mechanics, to the derivation of coupled Maxwell and full nonlinear Einstein field equations from Planck-scale vacuum holographic bandwidth conservation, upward across 61 orders of magnitude to the cosmological Hubble horizon and radiative information boundary, and inward to a quaternionic–octonionic validation and completion of the Standard Model of particle physics.

Each paper is self-contained, builds strictly on explicit axioms and declared external inputs, cleanly separates unconditional theorems from conditional hypotheses and open empirical/UV boundaries, and provides concrete low-energy, astrophysical, cosmological, and particle-physics falsifiers.

### How Everything Is Verified

Rather than leaving algebraic derivations, numerical estimates, or literature claims to manual inspection, the entire five-paper series is backed by a four-layer verification architecture split cleanly alongside each paper (with cross-paper libraries and tooling in [`common/`](common/)):

1. **Symbolic & numerical Python suites with mandatory negative-control mutants:** Every numbered equation, asymptotic expansion, spectral bound, and experimental dataset reanalysis across all five full manuscripts is checked in manuscript order using independent SymPy, NumPy, SciPy, and high-precision `mpmath` suites (`4,583 / 4,583` passing assertions across 858 equation blocks, plus a Fourier-grid spectral diagonalization bench for Paper II). Each suite embeds `mutant` / `numutant` negative controls that deliberately corrupt a sign, coefficient, or operator ordering and fail the run unless the test catches the corruption.
2. **Machine-checked Lean 4 + Mathlib4 formalization:** Core algebraic, operator-theoretic, semiclassical, gravitational, thermodynamic, cosmological, and particle-sector theorems—including the quaternionic Dirac Riccati/Eriksen decoupling and unbounded Lyapunov gap, all four $`O(\hbar^2)`$ Bohr–Sommerfeld level theorems, Lovelock/vacuum-bandwidth Einstein uniqueness, zero geometric-optics gravitational birefringence, the kugelblitz floor and radiative trichotomy, Gauss–Komar–Bekenstein unification, fixed-volume causal-diamond equilibrium, Weyl-frame cosmology, Stefan–Boltzmann reversibility ceilings, the 16-state $`\mathrm{Cl}(6)`$ Standard Model module, Majorana anomaly charge quantization, the $`N_g = 3`$ Albert–KM bracket, the $`F_4`$ degree-$`< 6`$ flavor obstruction, and the octonionic Tsirelson wall—are formally proved in **6 Lake packages** (`SGMCommon` plus one package per paper, sharing a single Mathlib4 cache). All **707** proved declarations (`447` public + `260` private across 28 leaf modules, `22,268` lines) compile on Lean `v4.36.0` with **`0` errors**, **`0` `sorry`s**, and **`0` custom axioms** (`1,784` `SGM.*` kernel declarations audited strictly to `propext`, `Classical.choice`, `Quot.sound`). External classical-analysis inputs (such as Olver's uniform Airy matching) are never declared as global axioms; they are passed explicitly as typed hypothesis structures in each theorem's signature.
3. **Automated derivation-DAG and cross-reference linting:** [`common/verification/dag_check.py`](common/verification/dag_check.py) verifies acyclic backward `Derived from` graphs, manuscript-order equation alignment (`--strict` coverage where applicable), and zero unresolved `\label`/`\ref` references across all 15 `.tex` editions (`0` violations).
4. **Full-text primary-source citation audit:** [`common/verification/bib.md`](common/verification/bib.md) (`14,086` lines, backed by 32 archived source packages in [`common/verification/source/`](common/verification/source/)) audits citations across all five papers directly against primary literature texts.

Detailed module tables, experimental discriminants, and suite breakdowns live inside each paper's own `README.md`, and step-by-step reproduction commands (Python suites, DAG checks, Lean builds, kernel axiom audits, and LaTeX compilation) live in each paper's `verification/README.md` (and [`common/verification/README.md`](common/verification/README.md)).

---

## The Five Papers

Each paper lives in its own directory containing its **full reference manuscript**, **journal-length medium edition** (17–19 pp.), **4-page *Physical Review Letters* (PRL) summary** (PDFs, LaTeX source, and thumbnails), a **detailed theorem-by-theorem README** (with experimental discriminants, verification tables, and Lean module catalogs), and dedicated `verification/` (with a reproduction `README.md`) and `lean/` packages.

### 1. [Spectral Gradient Mechanics](01_spectral_gradient_mechanics/)
*Force as the gradient of wave function frequency, and time dilation as the origin of gravity and inertia* — Full (84 pp.) · Medium (19 pp.) · PRL (4 pp.) · **[Open Paper I Directory →](01_spectral_gradient_mechanics/)** · [Reproduce Checks](01_spectral_gradient_mechanics/verification/README.md)

In quantum mechanics, every particle oscillates at a frequency set by its energy ($`E = \hbar\omega`$), anchored by its rest-mass frequency $`\omega_0 = mc^2/\hbar`$. In empty flat space, that frequency is uniform everywhere. Once fields or gravity are present, however, the local oscillation frequency $`\omega(\mathbf{x}, \mathbf{p}) = H(\mathbf{x}, \mathbf{p})/\hbar`$ varies from place to place: potentials shift energy, and gravitational time dilation $`\alpha(\mathbf{x}) = \sqrt{-g_{00}}`$ slows clocks and matter waves deeper in a gravitational well. **Spectral Gradient Mechanics (SGM)** unifies mechanical, electromagnetic, inertial, and gravitational forces under a single universal law—force is the negative spatial gradient of the wave function's frequency at fixed canonical momentum:

$$
\mathbf{F} = -\hbar\,\nabla\omega\big|_{\mathbf{p}}
$$

Paper I establishes this law by four independent routes (Hamiltonian, eikonal/convective, Legendre, and Ehrenfest) and shows that static Newtonian/strong-field Schwarzschild gravity and Rindler inertia arise from the same rest-frequency gradient $`-mc^2\nabla\alpha`$ ($`m_g = m_i`$, Weak Equivalence Principle, $`\hbar`$ canceling identically). It compresses all four Maxwell equations into one biquaternion equation, proves the exact box-truncation trace-distance bound $`d_\text{tr} = \sqrt{P_\text{tail}}`$ and the dimensional absence of a pure-gravity action constant, shows unitary configuration-space pair gravity generates Bose–Marletto–Vedral (BMV) entanglement without virtual gravitons, and excludes deterministic nonlinear Schrödinger–Newton and radiative mean-field gravity via finite-time orthogonalization and superluminal Bell signaling.

### 2. [Quaternionic Reformulation of the Dirac Equation](02_quaternionic_dirac/)
*Deriving force laws from a quaternionic reformulation of the Dirac equation* — Full (94 pp.) · Medium (17 pp.) · PRL (4 pp.) · **[Open Paper II Directory →](02_quaternionic_dirac/)** · [Reproduce Checks](02_quaternionic_dirac/verification/README.md)

Derives the exact Hermitian master frequency operator $`\hat{\omega}`$ directly from the curved-spacetime minimally coupled Dirac equation over real quaternions ($`\mathbb{H}`$), where left multiplication generates spacetime spin rotations and right multiplication by $`e_3`$ generates quantum phase and gauge couplings. Proves exact positive/negative-frequency Riccati/Eriksen decoupling for both bounded and unbounded momentum operators (via a Lyapunov spectral gap), expands $`\hat{\omega}`$ into a pole-free convergent $`c^{-2}`$ catalog of all 19 non-nuclear forces and spin precessions (generating Darwin, Thomas $`\tfrac{1}{2}`$, and Fokker–de Sitter geodetic $`\gamma_\text{PPN} + \tfrac{1}{2}`$ couplings from one dressed product), proves four one-to-one $`O(\hbar^2)`$ relativistic Bohr–Sommerfeld quantization theorems, unifies curved Dirac and curved optical-gravity Maxwell evolution via Stone's theorem, and proves Hurwitz associativity uniquely selects $`\mathbb{H}`$ over $`\mathbb{O}`$ for spacetime evolution.

### 3. [Dynamical Field Equations from Vacuum Bandwidth](03_dynamical_fields/)
*Derivation of the dynamical field equations from the vacuum information bandwidth limit* — Full (69 pp.) · Medium (18 pp.) · PRL (4 pp.) · **[Open Paper III Directory →](03_dynamical_fields/)** · [Reproduce Checks](03_dynamical_fields/verification/README.md)

Closes the reverse arrow—proving matter-sourcing and fivefold pure scalar-lapse obstructions before deriving coupled biquaternionic Maxwell–Dirac dynamics and full nonlinear Einstein gravity $`G_{\mu\nu} + \Lambda g_{\mu\nu} = (8\pi G/c^4) T_{\mu\nu}`$ from three Planck-scale vacuum holographic bandwidth axioms (resolving *"time dilation causes gravity"* into an acyclic two-scale hierarchy $`\ell_P \ll \bar{\lambda}_C`$). Establishes exact flat-coordinate Plebański gravitational optics (zero classical geometric-optics birefringence), operational atomic Bohr ruler contraction resolving Einstein's 1911–1915 factor of two without double counting, exact decoupling of constant QFT vacuum energy alongside gravitating Casimir cavities, Local Position Invariance of the proper Planck aperture fixing a minimal kugelblitz floor ($`M_{\min} = m_P/\sqrt{2}`$, $`R_{s,\min} = \sqrt{2}\,\ell_P`$), biquaternionic self-dual Plebański–Ashtekar gravity with Dirac spectral induction, and an exhaustive three-branch radiative graviton trichotomy with six low-energy falsifiable tests.

### 4. [Planck to Hubble: Horizons, Gauss's Law, and the Radiative Boundary](04_planck_to_hubble/)
*Planck to Hubble: holographic horizons, Gauss's law, and the radiative boundary* — Full (55 pp.) · Medium (18 pp.) · PRL (4 pp.) · **[Open Paper IV Directory →](04_planck_to_hubble/)** · [Reproduce Checks](04_planck_to_hubble/verification/README.md)

Bridges 61 orders of magnitude from the minimal kugelblitz cell to the cosmological Hubble sphere via seven parameter-free unconditional identities ($`u(R_H) = 1`$, $`T_\text{GH} S_{\min} = \hbar H`$, horizon power $`L_P/2`$, cosmic potential $`\chi_\text{cosmo} = 3/4`$ at $`\dot{G} = 0`$, and $`\pi^2`$ Margolus–Levitin refresh). Unifies Gauss's law, Komar flux, and Bekenstein saturation, uniquely selects $`\beta_\text{PPN} = 1`$ and the $`2\ell_P`$ stretched horizon from discrete cell-relay rules, tightens thermodynamic gravity via finite-patch Raychaudhuri control and fixed-volume causal-diamond equilibrium, reconciles cosmic CKN cutoffs with 14 TeV colliders via Hölder subadditivity, formulates all-orders Weyl-frame flat-space cosmology (temporal acceleration vs. spatial expansion), proves Stefan–Boltzmann ceilings forcing asymptotic logical reversibility and 6-tier GR back-pressure limits, and audits a cleanly separated conditional holographic bridge (Hypothesis H1: $`H_0^* = 68.7505 \pm 0.0015\,\mathrm{km\,s^{-1}\,Mpc^{-1}}`$, geometric $`\alpha_\text{fs}`$, and the $`10^{40}/10^{80}/10^{122}`$ ladder).

### 5. [Quaternionic–Octonionic Particle Theory](05_particle_theory/)
*Quaternionic–octonionic particle theory: validation and completion of the Standard Model* — Full (94 pp.) · Medium (18 pp.) · PRL (4 pp.) · **[Open Paper V Directory →](05_particle_theory/)** · [Reproduce Checks](05_particle_theory/verification/README.md)

Couples associative quaternions $`\mathbb{H}`$ ($`3+1`$D spin/time) to atemporal 7D octonions $`\mathrm{Im}\,\mathbb{O}`$ (internal classification) under four axioms (P1–P4), accounting for all **17 known Standard Model species** across three disjoint coupling slots and a four-spin tower ($`s = 0, \tfrac{1}{2}, 1, 2`$). Constructs the explicit 16-state $`\mathrm{Cl}(6)`$ generation with $`\mathbb{Z}_2`$-graded $`\mathrm{SU}(2)_L \times \mathrm{U}(1)_Y`$ intertwiners, proves exact charge quantization ($`Q_p + Q_e = 0`$, $`Q_n = -Q_\nu = 0`$), mirror-free three-generation packing ($`N_g = 3`$ from KM $`CP`$ violation vs. Albert's $`J_3(\mathbb{O})`$ ceiling), exact QCD von Laue gravitational equivalence ($`M_g = M_i`$), sharp flavor-sector obstructions, and bichiral wave foundations (Tsirelson wall $`2\sqrt{2}`$, Sorkin $`I_3 \equiv 0`$, and dynamical $`J_3(\mathbb{O})/E_{6(-26)}`$ collapse no-go). Structurally requires **three sterile Majorana neutrinos** ($`N_1, N_2, N_3`$; seesaw/$`0\nu\beta\beta`$, $`\frac{28}{79}`$ leptogenesis vs. Vissani naturalness, keV $`N_1`$ DM), adds **one optional right-$`e_3`$ QCD axion** ($`a`$), and explicitly excludes five hypothetical classes.

---

## Repository Structure

```text
SGM/
├── README.md                              # Top-level overview, paper briefs & global scope summary
├── 01_spectral_gradient_mechanics/        # Paper I: README, .tex/.pdf/thumbs, verification/ (with README), lean/ (SGMPaper1)
├── 02_quaternionic_dirac/                 # Paper II: README, .tex/.pdf/thumbs, verification/ (with README), lean/ (SGMPaper2)
├── 03_dynamical_fields/                   # Paper III: README, .tex/.pdf/thumbs, verification/ (with README), lean/ (SGMFields)
├── 04_planck_to_hubble/                   # Paper IV: README, .tex/.pdf/thumbs, verification/ (with README), lean/ (SGMHorizons)
├── 05_particle_theory/                    # Paper V: README, .tex/.pdf/thumbs, verification/ (with README), lean/ (SGMParticle)
├── bib/                                   # Shared BibTeX databases (references-sgm*.bib)
└── common/                                # Shared infrastructure used by >1 paper (see common/README.md)
    ├── verification/                      # README, dag_check.py, bib.md (14,086 lines), primary-source archives
    └── lean/                              # SGMCommon (8 shared Lean 4 modules + shared Mathlib4 cache)
```

### Lean 4 Package Dependency Graph

```text
common/lean/ (SGMCommon — 8 shared modules + Mathlib4 cache)
  ├──▶ 01_spectral_gradient_mechanics/lean/ (SGMPaper1 — 2 Paper I modules)
  ├──▶ 02_quaternionic_dirac/lean/          (SGMPaper2 — 6 Paper II modules)
  └──▶ 03_dynamical_fields/lean/            (SGMFields — 3 Paper III modules)
         ├──▶ 04_planck_to_hubble/lean/     (SGMHorizons — 3 Paper IV modules)
         └──▶ 05_particle_theory/lean/      (SGMParticle — 6 Paper V modules)
```

---

## Verified Scope at a Glance

| Dimension | Verified Scope |
| :--- | :--- |
| **Manuscripts** | **5 standalone papers × 3 lengths** (Full, Medium 17–19 pp., 4-page PRL) = **15 compiled PDFs** across 5 paper directories + shared [`bib/`](bib/) |
| **Python Verification** | **`4,583 / 4,583`** passing SymPy/NumPy/SciPy/`mpmath` checks (with negative-control mutants) split by paper (`<paper>/verification/`) + shared tooling in [`common/verification/`](common/verification/) |
| **Lean 4 + Mathlib** | **`707`** proved theorems and lemmas (**447** public + **260** private, `22,268` lines) across **28** leaf modules in **6** Lake packages (`<paper>/lean/` + [`common/lean/`](common/lean/), Lean `v4.36.0` + Mathlib4 `fc4f59e5`) |
| **Axiom & Citation Audit** | **`0`** `sorry`s, **`0`** custom axioms (**1,784** `SGM.*` kernel declarations audited to `propext`, `Classical.choice`, `Quot.sound` only); **15 / 15** DAG-clean manuscripts; **100%** full-text citation verification ([`bib.md`](common/verification/bib.md)) |
