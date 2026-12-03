# Spectral Gradient Mechanics (SGM)

**Five Research Papers, Independent Symbolic/Numerical Verification Suite, and Lean 4 Formalization**

| Dimension | Verified Scope |
| :--- | :--- |
| **Manuscripts** | **5 papers × 3 lengths** (Full, Medium 17–19 pp., 4-page PRL) = **15 compiled PDFs** ([`pdf/`](pdf/), [`papers/`](papers/)) |
| **Python Verification** | **`4,583 / 4,583`** passing SymPy/NumPy/SciPy checks across 5 suites with mandatory negative-control mutants ([`verification/`](verification/)) |
| **Lean 4 + Mathlib** | **`707`** proved theorems and lemmas (**447** public + **260** private) across **28** leaf modules (**22,269** lines; [`lean/`](lean/)) |
| **Axiom & Citation Audit** | **`0`** `sorry`s, **`0`** custom axioms (**1,784** kernel declarations audited); **100%** full-text citation verification ([`bib.md`](verification/bib.md)) |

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

Every paper is available in three lengths—a **full reference manuscript**, a **journal-length medium edition** (17–19 pages), and a **4-page *Physical Review Letters* (PRL) summary**—with compiled PDFs and LaTeX source linked below.

### 1. *Spectral Gradient Mechanics: force as the gradient of wave function frequency, and time dilation as the origin of gravity and inertia*

- **Unifies forces from a single spectral law:** Derives $`\mathbf{F} = -\hbar\nabla\omega|_{\mathbf{p}}`$ by four independent routes (Hamiltonian, eikonal/convective, Legendre/dispersion, and Ehrenfest), showing how static gravity ($`\mathbf{F} = -mc^2\nabla\alpha`$, where $`\hbar`$ cancels identically), Rindler inertia ($`m_g = m_i`$), Lorentz forces, and strong-field Schwarzschild dynamics all arise from frequency gradients.
- **Compresses electromagnetism into one equation:** Collapses all four Maxwell equations with sources into a single first-order biquaternion equation, matching the massless quaternionic Weyl operator and yielding charge conservation automatically.
- **Quantifies the Planck-to-Compton gap:** Proves that no combination of $`G`$ and $`c`$ alone forms a gravitational action quantum, quantifies the 19–22 order-of-magnitude Compton-to-Planck separation, and bounds finite-box wave-function truncation via the exact pure-state trace distance $`d_\text{tr} = \sqrt{P_\text{tail}}`$.
- **Separates unitary entanglement from mean-field gravity:** Shows that configuration-space pair gravity preserves 100% unitarity and produces Bose–Marletto–Vedral (BMV) gravitational entanglement without virtual gravitons, while ruling out nonlinear Schrödinger–Newton and radiative mean-field gravity via finite-time orthogonalization and superluminal Bell signaling.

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
      <td width="33%" align="center"><a href="pdf/sgm_full.pdf"><img src="pdf/sgm_full_thumb.png" alt="SGM Full Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="pdf/sgm_medium.pdf"><img src="pdf/sgm_medium_thumb.png" alt="SGM Medium Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="pdf/sgm_short.pdf"><img src="pdf/sgm_short_thumb.png" alt="SGM Short PRL Paper" width="220"></a></td>
    </tr>
    <tr>
      <td width="33%" align="center"><a href="pdf/sgm_full.pdf"><strong>PDF</strong></a> · <a href="papers/sgm_full.tex">LaTeX</a><br><code>sgm_full.pdf</code></td>
      <td width="33%" align="center"><a href="pdf/sgm_medium.pdf"><strong>PDF</strong></a> · <a href="papers/sgm_medium.tex">LaTeX</a><br><code>sgm_medium.pdf</code></td>
      <td width="33%" align="center"><a href="pdf/sgm_short.pdf"><strong>PDF</strong></a> · <a href="papers/sgm_short.tex">LaTeX</a><br><code>sgm_short.pdf</code></td>
    </tr>
  </tbody>
</table>

### 2. *Deriving force laws from a quaternionic reformulation of the Dirac equation*

- **Reformulates curved-spacetime Dirac theory over quaternions:** Encodes each two-component chiral spinor as a real quaternion ($`\mathbb{H}`$) so left multiplication generates spatial rotations and spin while right multiplication by $`e_3`$ generates quantum phase, separating Klein–Gordon, electric/gravitational, magnetic, gravitomagnetic, and spatial-curvature spin couplings across a clean $`4\times 4`$ operator table.
- **Proves exact positive/negative-frequency decoupling:** Establishes Banach-contraction Riccati decoupling and unitary Eriksen block-diagonalization for bounded momenta, plus a uniform Lyapunov spectral gap and strict graph contraction for arbitrary unbounded momentum operators.
- **Derives a pole-free relativistic force catalog:** Produces a convergent $`c^{-2}`$ expansion of $`\hat{\omega}(\mathbf{x}, \hat{\mathbf{p}})`$ feeding directly into $`\mathbf{F} = -\hbar\nabla\omega|_{\mathbf{p}}`$, recovering spin–orbit, Darwin, Thomas, geodetic, and gravitomagnetic precessions with explicit Cauchy remainder bounds.
- **Proves four one-to-one relativistic quantization theorems:** Establishes all-speeds WKB quasimode bounds and one-to-one $`O(\hbar^2)`$ Bohr–Sommerfeld theorems across inhomogeneous magnetic, electric, crossed-field, and static curved gravitational backgrounds, while proving why Hurwitz associativity uniquely selects $`\mathbb{H}`$ over the octonions $`\mathbb{O}`$ for spacetime evolution.

<table width="90%">
  <thead>
    <tr>
      <th width="33%" align="center">Full Paper (94 pp.)</th>
      <th width="33%" align="center">Medium Paper (17 pp.)</th>
      <th width="33%" align="center">4-Page PRL Summary</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td width="33%" align="center"><a href="pdf/sgm_wavefn_full.pdf"><img src="pdf/sgm_wavefn_full_thumb.png" alt="Quaternionic Dirac Full Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="pdf/sgm_wavefn_medium.pdf"><img src="pdf/sgm_wavefn_medium_thumb.png" alt="Quaternionic Dirac Medium Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="pdf/sgm_wavefn_short.pdf"><img src="pdf/sgm_wavefn_short_thumb.png" alt="Quaternionic Dirac Short PRL Paper" width="220"></a></td>
    </tr>
    <tr>
      <td width="33%" align="center"><a href="pdf/sgm_wavefn_full.pdf"><strong>PDF</strong></a> · <a href="papers/sgm_wavefn_full.tex">LaTeX</a><br><code>sgm_wavefn_full.pdf</code></td>
      <td width="33%" align="center"><a href="pdf/sgm_wavefn_medium.pdf"><strong>PDF</strong></a> · <a href="papers/sgm_wavefn_medium.tex">LaTeX</a><br><code>sgm_wavefn_medium.pdf</code></td>
      <td width="33%" align="center"><a href="pdf/sgm_wavefn_short.pdf"><strong>PDF</strong></a> · <a href="papers/sgm_wavefn_short.tex">LaTeX</a><br><code>sgm_wavefn_short.pdf</code></td>
    </tr>
  </tbody>
</table>

### 3. *Derivation of the dynamical field equations from the vacuum information bandwidth limit*

- **Derives Einstein's nonlinear field equations from Planck-scale bandwidth:** Proves matter-sourcing and fivefold scalar-lapse obstructions, then derives $`G_{\mu\nu} + \Lambda g_{\mu\nu} = (8\pi G/c^4) T_{\mu\nu}`$ from three Planck-scale vacuum holographic bandwidth axioms—resolving *"time dilation causes gravity"* into an acyclic two-scale hierarchy ($`\ell_P \ll \bar{\lambda}_C`$).
- **Proves space is operationally flat in static gravity:** Shows via exact Plebański constitutive duality that gravitational time dilation contracts physical atomic Bohr rulers ($`a_{0,\text{coord}} = a_0/W`$, resolving Einstein's 1911–1915 factor-of-two light-bending puzzle without double counting), reduces the entire 4D Schwarzschild Riemann tensor to flat-space derivatives of $`\alpha`$ alone, and unifies all null and timelike geodesics to all orders as flat-space graded-index refraction along $`\nabla_E\alpha`$ (with temporal frame dragging for Kerr and an anisotropic refractive ripple plus Fermi time-dilation saddle for LIGO gravitational waves).
- **Resolves the $`10^{120}`$ radiative vacuum-energy catastrophe (with a testable twist):** Proves that constant Lorentz-invariant QFT zero-point energy decouples identically from null horizons and gravitational waves ($`\Lambda\ell_P^2 = 3\pi/(S_\text{dS}/k_B)`$), while confined Casimir vacuum energy between plates gravitates normally ($`1\times E_\text{Cas}/c^2`$) and couples directly to gravitational waves ($`+2\rho_\text{Cas} h_+`$).
- **Closes the kugelblitz (black hole made of light) paradox:** Proves Local Position Invariance of the proper Planck aperture ($`W_{\text{Planck,prop}} \equiv 1`$), ruling out sub-Planckian photon collapse and establishing an observer-independent minimum black-hole floor of mass $`m_P/\sqrt{2}`$ and radius $`\sqrt{2}\,\ell_P`$ (area $`8\pi\ell_P^2`$, capacity $`2\pi`$ nats).
- **Unifies spin sectors and bounds gravitons:** Unifies spin-1/2 matter, spin-1 electromagnetism, and spin-2 linearized Weyl gravity inside one biquaternionic operator (with $`2\pi\ell_P^2`$ axial torsion and Dirac spectral induction), predicts zero classical gravitational polarization birefringence, and proves an exhaustive radiative trichotomy compressing non-quantized classical–quantum gravity by 15–25 orders of magnitude alongside six low-energy falsifiable tests.

<table width="90%">
  <thead>
    <tr>
      <th width="33%" align="center">Full Paper (69 pp.)</th>
      <th width="33%" align="center">Medium Paper (18 pp.)</th>
      <th width="33%" align="center">4-Page PRL Summary</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td width="33%" align="center"><a href="pdf/sgm_fields.pdf"><img src="pdf/sgm_fields_thumb.png" alt="Derivation of the Dynamical Field Equations Full Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="pdf/sgm_fields_medium.pdf"><img src="pdf/sgm_fields_medium_thumb.png" alt="Derivation of the Dynamical Field Equations Medium Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="pdf/sgm_fields_short.pdf"><img src="pdf/sgm_fields_short_thumb.png" alt="Derivation of the Dynamical Field Equations Short PRL Paper" width="220"></a></td>
    </tr>
    <tr>
      <td width="33%" align="center"><a href="pdf/sgm_fields.pdf"><strong>PDF</strong></a> · <a href="papers/sgm_fields.tex">LaTeX</a><br><code>sgm_fields.pdf</code></td>
      <td width="33%" align="center"><a href="pdf/sgm_fields_medium.pdf"><strong>PDF</strong></a> · <a href="papers/sgm_fields_medium.tex">LaTeX</a><br><code>sgm_fields_medium.pdf</code></td>
      <td width="33%" align="center"><a href="pdf/sgm_fields_short.pdf"><strong>PDF</strong></a> · <a href="papers/sgm_fields_short.tex">LaTeX</a><br><code>sgm_fields_short.pdf</code></td>
    </tr>
  </tbody>
</table>

### 4. *Planck to Hubble: holographic horizons, Gauss's law, and the radiative boundary*

- **Bridges 61 orders of magnitude (kugelblitz floor to Hubble sphere):** Links the minimal kugelblitz cell ($`R_{s,\min} = \sqrt{2}\,\ell_P`$, $`S_{\min} = 2\pi k_B`$) directly to the cosmological Hubble sphere ($`R_H = c/H_0`$) via seven parameter-free identities: Bekenstein saturation ($`u(R_H) = 1`$), one cosmic quantum per minimal cell ($`T_\text{GH} S_{\min} = \hbar H`$), exact horizon power $`M_H c^2 H = c^5/(2G) = L_P/2`$, epoch-independent cosmic potential $`\chi_\text{cosmo} = 3/4`$ at constant $`G`$, and holographic memory refresh every $`\pi^2 \approx 9.87`$ light-crossing times (giving a ~206.7 Gyr autonomous Margolus–Levitin one-bit orthogonalization lower bound at Planck 2018 $`H_0`$ and resolving a published factor-of-two "cosmological information paradox").
- **Proves uniqueness of inverse-square gravity and Einstein's post-Newtonian law:** Unifies Gauss's law, Komar flux, and Bekenstein saturation without quantized gravitons; proves Komar conservation uniquely selects $`\beta_\text{PPN} = 1`$ over three alternative discrete relay rules and places saturation at a stretched horizon $`2\ell_P`$ outside the event horizon; upgrades thermodynamic gravity with finite-patch Fubini error bounds and a self-contained causal-diamond proof of Einstein's equations; and proves via a strict Hölder inequality that cosmic Cohen–Kaplan–Nelson (CKN) cutoffs never interfere with 14 TeV collider physics.
- **Audits three classic cosmic puzzles under one conditional holographic number:** Cleanly separated as a conditional hypothesis (with full convention-sensitivity and $`z > 0`$ audits), the 3D/2D/1D bridge $`\mathring{r}_e^3 = \ell_P^2 R_H^*`$ yields $`H_0^* = 68.7505 \pm 0.0015\,\mathrm{km\,s^{-1}\,Mpc^{-1}}`$ ($`-0.03\sigma`$ from JWST TRGB), expresses $`\alpha_\text{fs} \approx 1/137`$ purely geometrically from Planck, electron, and Hubble scales, and organizes the four half-power length rungs (Planck $`\to`$ electron $`\to`$ the ~664 km "Kepler" planetoid-rounding scale $`\to`$ Hubble), the Weyl–Eddington–Dirac $`10^{40}`$/$`10^{80}`$ numbers, and the $`10^{122}`$ vacuum-catastrophe area ratio as rational powers of $`N_\text{holo} \approx 4.11\times 10^{40}`$.
- **Formulates temporal acceleration as an alternative to spatial expansion on flat space:** Extends flat-space ruler contraction to all-orders spatially flat FLRW cosmology via the Weyl frame ($`d\tilde{s}^2 = \tau'(t)^2(-c_0^2 dt^2 + d\mathbf{x}^2)`$), reproducing $`(1+z)`$ supernova/quasar time dilation, rotating-disk skew, Sandage–Loeb redshift drift, and Etherington duality without "tired light", proving strict spatial flatness ($`k = 0`$), mapping the Big Bang curvature singularity to $`\tau' \to 0`$ and atomic-frame $`\Lambda`$ into a conformal clock-rate term (without a dynamical dark-energy field), deriving the horizon Bekenstein–Landauer first law ($`S_\text{BH} T_\text{GH} = M_H c^2`$), and auditing bulk Landauer cooling against COBE/FIRAS.
- **Establishes cosmic limits on erasure, radiation, and computation:** Separates zero-heat closed unitary evolution from surjective-but-not-injective (SBNI) forgetting (content-independent Landauer heat and strictly isentropic cosmic redshift $`\dot{S}_{\gamma,\text{redshift}} \equiv 0`$), derives Stefan–Boltzmann radiation ceilings forcing asymptotic logical reversibility ($`\le 1.73\times 10^{-17}`$ bits/op at 1 m), proves exact GR gravitational back-pressure ceilings plus a quasistatic two-polarization blackbody Hawking-lifetime computation budget of $`480(R/\ell_P)^4`$ operations, and separates local classical fields ($`|S_\text{CHSH}| \le 2`$) from shared-phase gravitational entanglement (up to $`2\sqrt{2}`$).

<table width="90%">
  <thead>
    <tr>
      <th width="33%" align="center">Full Paper (55 pp.)</th>
      <th width="33%" align="center">Medium Paper (18 pp.)</th>
      <th width="33%" align="center">4-Page PRL Summary</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td width="33%" align="center"><a href="pdf/sgm_horizons.pdf"><img src="pdf/sgm_horizons_thumb.png" alt="Planck to Hubble Full Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="pdf/sgm_horizons_medium.pdf"><img src="pdf/sgm_horizons_medium_thumb.png" alt="Planck to Hubble Medium Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="pdf/sgm_horizons_short.pdf"><img src="pdf/sgm_horizons_short_thumb.png" alt="Planck to Hubble Short PRL Paper" width="220"></a></td>
    </tr>
    <tr>
      <td width="33%" align="center"><a href="pdf/sgm_horizons.pdf"><strong>PDF</strong></a> · <a href="papers/sgm_horizons.tex">LaTeX</a><br><code>sgm_horizons.pdf</code></td>
      <td width="33%" align="center"><a href="pdf/sgm_horizons_medium.pdf"><strong>PDF</strong></a> · <a href="papers/sgm_horizons_medium.tex">LaTeX</a><br><code>sgm_horizons_medium.pdf</code></td>
      <td width="33%" align="center"><a href="pdf/sgm_horizons_short.pdf"><strong>PDF</strong></a> · <a href="papers/sgm_horizons_short.tex">LaTeX</a><br><code>sgm_horizons_short.pdf</code></td>
    </tr>
  </tbody>
</table>

### 5. *Quaternionic–octonionic particle theory: validation and completion of the Standard Model*

- **Derives the structural core of the Standard Model from four axioms:** Couples associative quaternions $`\mathbb{H}`$ (3+1D temporal spin) to atemporal 7D octonions $`\mathrm{Im}\,\mathbb{O}`$ (internal classification), accounting for all **17 known elementary species** and unifying all four fundamental forces into three coupling classes and a four-spin tower ($`s = 0, \tfrac{1}{2}, 1, 2`$).
- **Explains structural features the Standard Model takes as inputs:** Derives color $`\mathrm{SU}(3)_c \subset G_2`$ and explicit $`\mathbb{Z}_2`$-graded $`\mathrm{SU}(2)_L \times \mathrm{U}(1)_Y`$ intertwiners on $`S \oplus \overline{S}`$, shows why chiral $`\mathrm{SU}(2)_L`$ forbids bare fermion masses and forces the spin-0 Higgs doublet, proves exact electric charge quantization ($`Q_p + Q_e = 0`$, $`Q_n = -Q_\nu = 0`$), proves why there are **exactly three generations** ($`N_g = 3`$ under Axiom P1, mirror-free packing with $`\sin^2\theta_W^\text{UV} = 3/8`$), and proves exact gravitational equivalence ($`M_g = M_i`$) for the 91–99% non-perturbative QCD proton mass (23% pure trace anomaly)—while proving sharp mathematical obstructions ($`J_3(\mathbb{O})`$, fixed-slice $`F_4`$, $`\mathrm{U}(3)^6`$) showing why raw Yukawa and mixing numbers require UV flavor breaking.
- **Completes the Standard Model with two concrete low-energy sectors:** Structurally requires **three sterile right-handed Majorana neutrinos** ($`N_1, N_2, N_3`$) to complete the 16-state generation algebra and lock neutron/neutrino neutrality ($`Y_{\nu_R} = 0 \implies Q_n = -Q_\nu = 0`$; Type-I seesaw, leptogenesis, resonant/subdominant keV warm dark matter), plus **one optional neutral pseudoscalar QCD axion** ($`a`$) dynamically resolving the Strong CP problem (cold dark matter in the 6 μeV–6 meV window).
- **Rules out five hypothetical physics classes:** Deductively excludes any 4th sequential chiral fermion generation (under Axiom P1), independent static/1PN gravitons, scalar gravitational-wave "breathing" bosons, 3D nonlinear classical solitons, and super-quantum or dynamical $`J_3(\mathbb{O})`$ collapse states.
- **Establishes a bichiral wave ontology:** Models elementary fermions as linearly superposable bichiral wave rotors whose Born-rule position is Compton-localized ($`g_s = 2`$, 21.863 GHz Darwin shift) while their light-speed $`1/r`$ gravitational and inertial reach extends to the Hubble sphere.

<table width="90%">
  <thead>
    <tr>
      <th width="33%" align="center">Full Paper (94 pp.)</th>
      <th width="33%" align="center">Medium Paper (18 pp.)</th>
      <th width="33%" align="center">4-Page PRL Summary</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td width="33%" align="center"><a href="pdf/sgm_particle.pdf"><img src="pdf/sgm_particle_thumb.png" alt="Quaternionic-Octonionic Particle Theory Full Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="pdf/sgm_particle_medium.pdf"><img src="pdf/sgm_particle_medium_thumb.png" alt="Quaternionic-Octonionic Particle Theory Medium Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="pdf/sgm_particle_short.pdf"><img src="pdf/sgm_particle_short_thumb.png" alt="Quaternionic-Octonionic Particle Theory Short PRL Paper" width="220"></a></td>
    </tr>
    <tr>
      <td width="33%" align="center"><a href="pdf/sgm_particle.pdf"><strong>PDF</strong></a> · <a href="papers/sgm_particle.tex">LaTeX</a><br><code>sgm_particle.pdf</code></td>
      <td width="33%" align="center"><a href="pdf/sgm_particle_medium.pdf"><strong>PDF</strong></a> · <a href="papers/sgm_particle_medium.tex">LaTeX</a><br><code>sgm_particle_medium.pdf</code></td>
      <td width="33%" align="center"><a href="pdf/sgm_particle_short.pdf"><strong>PDF</strong></a> · <a href="papers/sgm_particle_short.tex">LaTeX</a><br><code>sgm_particle_short.pdf</code></td>
    </tr>
  </tbody>
</table>

---

## Particle Census & Experimental Falsification

### Complete Particle Spectrum Derived and Excluded

| Category | Species & Deductive Status | Key Properties & Energy / Mass Scales | Primary Experimental Tests & Falsifiers |
| :--- | :--- | :--- | :--- |
| **Accounted SM Core (17 species)** | 12 spin-1/2 fermions (3 generations), 4 spin-1 gauge species ($`\gamma`$, 8 gluons, $`W^\pm, Z^0`$), 1 spin-0 Higgs ($`H`$) | Unified via 3 coupling classes & 4-spin tower ($`s=0,\tfrac{1}{2},1,2`$); $`Q_p + Q_e = 0`$, $`\rho_0 = 1`$, $`g_s = 2`$, $`N_g = 3`$, $`M_g = M_i`$ for 91–99% QCD proton mass | PDG 2024 EW/QCD precision, MICROSCOPE ($`10^{-15}`$), $`^{229}\text{Th}`$/$`^{87}\text{Sr}`$ clocks ($`10^{-19}`$), $`^{1}\text{H}`$ $`2S_{1/2}`$ Darwin shift (21.863 GHz) |
| **New Sector 1: Sterile Majorana Neutrinos** ($`N_1, N_2, N_3`$) | **Structurally required** as the 16th slot of each $`\mathrm{Cl}(6)`$ generation; $`Y_{\nu_R} = 0`$ locks $`Q_n = -Q_\nu = 0`$ alongside $`\mathcal{A}_{22Y}=0`$ ($`Q_p + Q_e = 0`$) | Spin-1/2 gauge singlets $`(\mathbf{1},\mathbf{1},0)`$, $`q = \mu_M = d_M = 0`$, $`\Delta L = 2`$. Type-I seesaw $`0\nu\beta\beta`$ IO $`m_3=0`$ band [18.48, 48.68] meV (global 18.44, $`3\sigma`$ quad 14.65 meV; NO [1.50, 3.71] meV); Vissani naturalness ceiling $`M_R c^2 \le 7.21\times 10^6\text{--}2.88\times 10^7\,\mathrm{GeV}`$; leptogenesis $`B = \tfrac{28}{79}(B-L)`$; resonant/subdominant keV $`N_1`$ warm dark matter | **LEGEND-1000** ($`^{76}\text{Ge}`$) & **nEXO** ($`^{136}\text{Xe}`$); **SHiP / DUNE / LHC** displaced vertices; **XRISM / Athena** monochromatic X-ray line at 1–25 keV |
| **New Sector 2: Chiral-Phase QCD Axion** ($`a`$) | Optional Class III extension promoting static chiral rest-mass twist $`\theta_q`$ to a dynamical right-$`e_3`$ Peccei–Quinn phase below UV KSVZ/DFSZ mediator thresholds (decay constant $`f_a`$) | Spin-0 neutral pseudoscalar Goldstone boson; Vafa–Witten torque relaxes generic misalignment to $`\theta_\text{eff} \to 0`$ (suppressing the strong-CP contribution $`d_n^{(\bar{\theta})}`$, with $`\lvert\langle\theta_\text{eff}\rangle\rvert \lesssim 10^{-10}`$ inferred on the near-zero branch under strong-CP dominance from $`\lvert d_n\rvert < 1.8\times 10^{-26}\,e\cdot\mathrm{cm}`$). Mass law $`(m_a c^2) f_a \approx (75.5\,\mathrm{MeV})^2`$; cold-DM window $`f_a \sim 10^9\text{--}10^{12}\,\mathrm{GeV}`$, $`m_a c^2 \sim 6\,\mu\mathrm{eV}\text{--}6\,\mathrm{meV}`$ | **ADMX, HAYSTAC, MADMAX, DMRadio** microwave haloscopes along the KSVZ/DFSZ band; **IAXO** solar helioscope (1–10 keV) |
| **Explicitly Excluded (5 classes)** | Deductively ruled out by the division-algebra axioms and vacuum-bandwidth gravitational closure | (1) 4th sequential chiral fermion generation under Axiom P1 ($`N_g \le 3`$); (2) independent particle-scale static/1PN gravitons ($`F_\text{grav}/F_\text{em} = 2.40\times 10^{-43}`$); (3) scalar GW breathing bosons ($`h_b = 0`$); (4) 3D nonlinear classical solitons; (5) super-Tsirelson ($`\lvert S_\text{CHSH}\rvert > 2\sqrt{2}`$), single-filter Sorkin violations ($`I_3 \neq 0`$), and dynamical $`J_3(\mathbb{O})/E_{6(-26)}`$ collapse states | FCC-hh & precision EW; LVK / ET / PTA polarizations; BMV interferometry ($`\lvert\Phi_\text{ent}\rvert = 0.314\,\mathrm{rad}`$); Bell no-signaling (observed $`\hat{\Delta}_\text{NS} = 0.00321`$, ideal in-plane small-$`\lambda`$ sensitivities 55–88× at 95% CL / 115–162× sample, and large $`\lvert\lambda\rvert`$ via $`\lvert P - \tfrac{1}{2}\rvert < 0.025`$); NV Sorkin dispersion ($`\lvert\hat{\kappa}_3\rvert + 1.96\sigma \approx 0.0105`$) |

### Core Gravitational & Cosmological Discriminants

- **BMV entanglement & classical–quantum metrology:** Screened superposition interferometry separates unitary configuration-space gravity (Branch I, $`S_\text{CHSH} \le 2\sqrt{2}`$) from strictly classical–quantum gravity (Branch II, zero BMV entanglement, already compressed 15–25 orders of magnitude).
- **Zero gravitational birefringence & 2PN strong-field shadow:** Predicts identically zero $`O(\lambda^0)`$ gravitational polarization splitting ($`\Delta c_\text{pol}/c = 0`$) and exact GR photon-ring/ISCO parameters ($`b_\text{crit} = 3\sqrt{3}\,r_g`$, $`r_\text{ISCO} = 6r_g`$), separating GR from scalar/exponential optical metrics at ngEHT and LISA.
- **Confined Casimir weight vs. bulk vacuum decoupling:** Confined Casimir energy gravitates at $`1\times E_\text{Cas}/c^2`$ (Archimedes-class tests) and couples to TT gravitational waves ($`+2\rho_\text{Cas} h_+`$), whereas uniform Lorentz-invariant QFT zero-point energy decouples identically.
- **Nuclear vs. optical clock universality:** Predicts zero differential gravitational redshift and zero secular drift between $`^{229}\text{Th}`$ nuclear clocks and $`^{87}\text{Sr}`$/$`^{27}\text{Al}^+`$ optical clocks to $`10^{-19}`$.
- **Cosmological duality, flatness, & CMB distortions:** Enforces Etherington duality $`D_L = (1+z)^2 D_A`$ (for conserved photons), common vacuum GW/EM null rays in geometric optics, strict spatial flatness ($`k = 0`$) without a dynamical dark-energy field under constant-$`\Lambda`$ temporal acceleration, and strict redshift isentropicity ($`\dot{S}_{\gamma,\text{redshift}} \equiv 0`$, bounded by COBE/FIRAS $`\lvert y\rvert < 1.5\times 10^{-5}`$).
- **Conditional holographic-bridge precision $`H_0^*`$ test:** Cleanly separated from unconditional theorems, Hypothesis H1 predicts $`H_0^* = 68.7505 \pm 0.0015\,\mathrm{km\,s^{-1}\,Mpc^{-1}}`$ (uncertainty dominated by $`\delta G/G = 2.25\times 10^{-5}`$), testable by sub-percent convergence across CMB, BAO, TRGB, and Cepheid measurements.

---

## Detailed Technical Reference

Expand any paper below for the theorem-level breakdown, exact equations, and declared open boundaries.

<details>
<summary><strong>1. Spectral Gradient Mechanics (<code>sgm_full.tex</code>) — Force Identity, Truncation Control & Configuration-Space Gravity</strong></summary>

- **Four-route force–frequency identity (`Secs. 2–3`):** Hamilton's equations, $`C^2`$ eikonal convective cancellation, the Legendre dispersion bridge, and Ehrenfest's commutator law converge on $`\mathbf{F} = -\hbar\nabla\omega|_{\mathbf{p}}`$. In static gravity, $`\hbar`$ drops out of $`-mc^2\nabla\alpha`$ while remaining in interferometric phases.
- **Box-truncation trace distance (`Sec. 3`):** Truncating a normalized wave function to a finite region whose far tail carries probability $`P_\text{tail}`$ shifts the state by exact pure-state trace distance $`d_\text{tr}(\psi,\psi_\text{box}) = \sqrt{P_\text{tail}}`$.
- **Strong-field Schwarzschild force triad (`Sec. 4`):** In both areal and isotropic coordinates, the coordinate gradient force, local proper weight, and force-at-infinity satisfy $`\mathbf{F}_\text{SGM} = \mathbf{F}_\text{prop} = \alpha^{-1}\mathbf{F}_\infty`$, matching the general static slice norm $`m a_\text{prop} = \alpha^{-1}\sqrt{h^{jk} F_j F_k}`$ and exterior Komar–Gauss flux $`4\pi GM/c^2`$.
- **Scale separation & gravitational action obstruction (`Sec. 7.2`):** No product of powers of $`G`$ and $`c`$ carries action dimensions (`prop:no_grav_action`), while matter Compton lengths lie 19–22 orders above $`\ell_P`$ ($`F_\text{grav}/F_\text{em} = u_{\text{self},e}/(2\alpha_\text{fs}) = 2.40\times 10^{-43}`$).
- **Unitary BMV purity vs. mean-field exclusions (`Secs. 7.3–7.4, Supp. S8`):** Configuration-space pair gravity ($`H_\text{grav,pair}`$) conserves probability at 100% with exact reduced purity $`\mathrm{tr}(\hat{\rho}_1^2) = 1 - \tfrac{1}{2}\sin^2(\Delta\theta_\text{grav}/2)`$ and extends to a manifestly Hermitian 1PN Einstein–Infeld–Hoffmann tensor-sandwich operator. By contrast, two-site Schrödinger–Newton gravity drives non-orthogonal states to orthogonality in finite time $`t_*^\text{SN} = \pi\hbar/(U_\text{self} - U_\text{cross})`$, and deterministic radiative mean fields produce superluminal Bell GW power bias $`\Delta P_\text{GW} = G\mathcal{Q}_0^2 \Omega_\text{quad}^6/(10 c^5)`$.
- **Single-equation biquaternion Maxwell (`Sec. 4.6`):** Using the Riemann–Silberstein biquaternion $`\mathcal{F} = \mathbf{E}\cdot\mathbf{e} + \mathsf{i}\,c\mathbf{B}\cdot\mathbf{e}`$ collapses all four Maxwell equations with sources into $`(\mathbf{e}\cdot\nabla - (\mathsf{i}/c)\partial_t)\mathcal{F} = -\rho_q/\varepsilon_0 + \mathsf{i}\,\mu_0 c\mathbf{J}_q\cdot\mathbf{e}`$.

</details>

<details>
<summary><strong>2. Quaternionic Dirac Wave Equation (<code>sgm_wavefn_full.tex</code>) — Algebra, Riccati Decoupling & Bohr–Sommerfeld Theorems</strong></summary>

- **Hurwitz associativity selection & octonionic obstructions (`Secs. 3, 7.6; App. A.2`):** Sequential single-element closure of left multiplications holds iff the algebra is associative, uniquely selecting $`\mathbb{H}`$ once spin non-commutativity is required. Over the Fano octonions $`\mathbb{O}`$, the left-action commutant collapses to $`\mathbb{R}\cdot I_8`$ (excluding a commuting complex phase $`J^2 = -I_8`$), element Jacobi fails ($`[e_1,[e_2,e_4]]+\text{cyc} = -12 e_7`$), and the 7D Dirac operator is elliptic ($`\mathcal{D}_7^2 = -\Delta_7 I_8`$).
- **Exact Riccati decoupling & unbounded Lyapunov gap (`Sec. 4; App. A.8`):** The operator Riccati map is an $`\epsilon`$-contraction on $`\|\mathsf{R}\| \le 1`$, yielding a unique unitary Eriksen block-diagonalization $`\mathsf{U}\mathsf{H}\mathsf{U}^\dagger = \mathrm{diag}(\hat{h}, \hat{h}_-)`$. For arbitrary unbounded symmetric momentum $`\mathsf{P}`$, off-diagonal terms cancel identically in $`\mathrm{Re}\langle\beta\Psi, (\mathsf{H} - V_0)\Psi\rangle \ge \delta\|\Psi\|^2`$, proving a uniform spectral gap and strict graph contraction $`\|w\| < \|u\|`$.
- **Convergent pole-free $`c^{-2}`$ expansion (`Sec. 5`):** Rescaling $`\mathsf{Q} = c\mathsf{R}`$ gives a 1/2-contraction with Cauchy truncation error $`2\mathcal{K}(|\lambda|/\lambda_1)^{N+1}`$, exact cancellation of $`\mathsf{R}_1`$, the full dressed operator catalog, and the PPN geodetic coefficient $`\gamma_\text{PPN} + \tfrac{1}{2}`$.
- **All-speeds WKB & four one-to-one $`O(\hbar^2)`$ Bohr–Sommerfeld theorems (`Sec. 6; App. B`):** Static WKB residuals terminate identically at $`O(\hbar^2)`$. Combining Olver Airy matching, Prüfer/Sturm comparison, continuous integer-label transfer, Hellmann–Feynman strict negativity, and an at-most-one-zero theorem yields one-to-one $`O(\hbar^2)`$ spectral approximation for magnetic (Thm. 1), electric (Thm. 2), crossed-field (Thm. 3(b)), and static gravitational (Thm. 4, with $`\nu^{\pm 1/2} = (\alpha_n/W)^{\pm 1/2}`$ rescaling) blocks, alongside exact curved optical-gravity Maxwell self-adjoint factorization.

</details>

<details>
<summary><strong>3. Dynamical Field Equations from Vacuum Bandwidth (<code>sgm_fields.tex</code>) — Einstein Gravity, Flat-Space Optics & Graviton Trichotomy</strong></summary>

- **Obstructions & necessity of spin-2 field equations (`Sec. 2`):** Minimally coupled Dirac matter enforces homogeneous Bianchi/Noether identities yet forces vanishing sources under external-field variation; pure scalar-lapse models ($`W = 1, \alpha`$; $`\gamma_\text{PPN} = 0, -1`$) fail fivefold across light deflection, Cassini Shapiro delay ($`>4\times 10^4\sigma`$), perihelion advance, frame dragging, and radiation, forcing Lovelock's unique 4D $`G_{\mu\nu} + \Lambda g_{\mu\nu}`$.
- **Vacuum bandwidth derivation of Einstein gravity (`Sec. 3`):** Three Planck-scale axioms—area capacity $`\eta = c/(4\Phi_\text{vac}) = 1/(4\ell_P^2)`$, local null-horizon balance $`\delta I_\text{mat} = \eta\,\delta\mathcal{A}`$, and $`\nabla^\mu T_{\mu\nu} = 0`$—uniquely derive $`G_{\mu\nu} + \Lambda g_{\mu\nu} = (8\pi G/c^4) T_{\mu\nu}`$ via triple cancellation of $`(k_B, \kappa_\text{hor}, \hbar)`$, with ultra-dilute probe self-utilization $`u_\text{self}(m) = 2(m/m_P)^2 \sim 10^{-45}\text{--}10^{-38}`$ and exact 1PN/2.5PN closure.
- **Vacuum-energy decoupling & Casimir–GW reciprocity (`Sec. 3.4`):** Because $`g_{\mu\nu} k^\mu k^\nu \equiv 0`$, uniform Lorentz-invariant zero-point energy ($`T_{\mu\nu}^\text{vac} = -\rho_\text{vac} g_{\mu\nu}`$) has identically zero null-horizon flux and zero linear TT GW coupling, mapping $`\Lambda\ell_P^2 = 3\pi/(S_\text{dS}/k_B)`$. Confined Casimir plates produce anisotropic flux $`T_{kk}^\text{Cas} = 4\rho_\text{Cas}\cos^2\theta`$, gravitate at $`1\times E_\text{Cas}/c^2`$, and obey $`\delta\mathcal{L}_\text{int}^\text{Cas} = +2\rho_\text{Cas} h_+`$ ($`\delta F_x/F_x = -2 h_+`$ rigid, $`-\tfrac{5}{2} h_+`$ free).
- **Flat-coordinate Plebański optics, causal primacy of $`\alpha`$, & kugelblitz floor (`Secs. 4–5`):** Exact constitutive duality ($`\varepsilon^{ij}/\varepsilon_0 = \mu^{ij}/\mu_0 = \mathsf{K}^{ij}`$) predicts zero $`O(\lambda^0)`$ gravitational birefringence and proves Bohr contraction $`a_{0,\text{coord}} = a_0/W`$ ($`W_\text{Schw} = \Psi^2 = 4/(1+\alpha)^2`$), reducing the 4D Schwarzschild Riemann tensor to flat-space derivatives of $`\alpha`$ and unifying all geodesics via regularized Jacobi–Maupertuis refraction $`n_\text{eff} = \frac{4}{\alpha(1+\alpha)^2}\sqrt{1 - m^2 c^4 \alpha^2/E^2}`$. Proves strict static causal asymmetry (constant $`\alpha`$ annihilates static gravity), proper Planck-aperture LPI ($`W_{\text{Planck,prop}} \equiv 1`$, coordinate projection $`\ell_{P,\text{coord}} = \ell_P/W`$), and the canonical minimal kugelblitz floor $`M_{\min} = m_P/\sqrt{2}`$, $`R_{s,\min} = \sqrt{2}\,\ell_P`$, $`A_{\min} = 8\pi\ell_P^2`$, $`C_\text{holo} \ge 2\pi`$ nats.
- **Biquaternionic self-dual unification & radiative trichotomy (`Secs. 5–7`):** Unifies spin-1/2, spin-1, and linearized spin-2 Weyl waves in $`\mathbb{C}\otimes_{\mathbb{R}}\mathbb{H}`$ with $`2\pi\ell_P^2`$ Einstein–Cartan axial torsion and one-loop Dirac spectral induction ($`c_{R^2} = 0`$). Classifies all couplings to $`h_{ij}^\text{TT}`$: Branch 0 (nonlinear mean fields) is excluded; Branch I (unquantized ADM constraints + emergent collective EFT quanta of $`h_{ij}^\text{TT}`$) is uniquely forced if unitary BMV entanglement and Lorentz invariance both hold; Branch II (strictly classical–quantum gravity, $`4 D_\text{diff} D_\text{dec} \ge \hbar^2`$) forbids BMV entanglement and is compressed 15–25 orders of magnitude.

</details>

<details>
<summary><strong>4. Planck to Hubble: Horizons, Gauss's Law & Radiative Boundary (<code>sgm_horizons.tex</code>) — Unconditional Laws, Conditional Bridge & Cosmology</strong></summary>

- **Gauss–Komar–Bekenstein unification, cell-relay uniqueness, & mixed-frame uncertainty (`Sec. 2`):** Proves the $`\hbar`$-free chain $`\ell_P^2/\bar{\lambda}_C(M) = r_g`$, $`\Phi_\text{grav} = 4\pi r_g`$, $`u(r) = I_\text{Bek}/C_\text{holo} = R_s/r = 1 - \alpha^2`$ ($`S_\text{Bek} \to S_\text{BH}`$ without quantized gravitons), weak-gravity accessibility floors ($`\alpha_\text{int} \ge \alpha_G`$ extremal, $`2\alpha_G`$ Schwarzschild), and three Gauss-vs.-holography scope tiers. Shows Bekenstein crossing fixes $`A_\text{cell} = 4\ell_P^2`$, Komar conservation uniquely selects $`\beta_\text{PPN} = 1`$ over three excluded relay rules, saturation solves the exact quartic stretched horizon $`\bar{r}^3(\bar{r} - 1) = \bar{\ell}_P^2`$ ($`\ell_\text{prop} \to 2\ell_P`$, $`T_\text{Tol} = (T_P/(4\pi))\,\bar{r}_\text{sat}^2`$), and same-chart canonical uncertainty separates cleanly from mixed-frame $`\Delta r\cdot\Delta p_\text{loc} \ge (\hbar/2)\alpha`$.
- **Finite-patch Raychaudhuri control & causal-diamond MVEH (`Sec. 3`):** Proves an explicit $`O(\lambda_0^4 L_\text{curv}^{-4} A_\mathcal{P})`$ future-horizon Fubini optical remainder pinned against exact $`\sin^2(b\lambda_0)`$, and supplies a self-contained fixed-volume $`S^3`$ geodesic-ball proof of $`\delta A|_V = -\tfrac{2\pi}{15}\ell^4\delta({}^{(3)}\mathcal{R})`$ canceling $`(k_B, \hbar, \ell^4, \tfrac{4\pi}{15})`$ identically into Einstein's equations.
- **Seven Planck-to-Hubble identities & Hölder CKN consistency (`Secs. 4.1–4.2`):** Proves $`u(R_H) = 1`$, $`T_\text{GH} S_{\min} = \hbar H`$, $`M_H c^2 H = L_P/2`$, $`\chi_\text{cosmo} = 3/4`$ at $`\dot{G} = 0`$, Ng–Margolus–Levitin refresh ratio $`\pi^2`$, per-nat Compton circumference $`2\pi R_H`$, average-vs.-marginal horizon-bit factor of two ($`dE_H/dN_\text{BH} = \tfrac{1}{2} k_B T_\text{GH} \ln 2`$, $`E_\text{eq} = 2 E_H`$), and autonomous 1-bit orthogonalization bound $`t_\perp \ge t_\text{ML} = (\pi^2/\ln 2) H^{-1} \approx 206.7\,\mathrm{Gyr}`$ at Planck 2018 $`H_0 = 67.36\,\mathrm{km\,s^{-1}\,Mpc^{-1}}`$ ($`202.5\,\mathrm{Gyr}`$ at $`68.75`$). A strict Hölder $`(\tfrac{1}{4}, \tfrac{3}{4})`$ inequality proves global CKN bounds permit $`1.55\times 10^9\,\mathrm{GeV} \gg 14\,\mathrm{TeV}`$ at 1 fm.
- **Conditional electromagnetic holographic-bridge audit (`Sec. 4.3`):** Logically separated as Hypothesis H1, $`\mathring{r}_e^3 = \ell_P^2 R_H^*`$ yields $`H_0^* = 68.7505 \pm 0.0015\,\mathrm{km\,s^{-1}\,Mpc^{-1}}`$ ($`-0.03\sigma`$ JWST TRGB, $`+2.6\sigma`$ Planck 2018, $`+2.1\sigma`$ DESI DR2+CMB, $`-4.1\sigma`$ SH0ES), four QCI partitions of $`\hbar G = H_0^* c^2 \mathring{r}_e^3`$, $`\omega_Z/H_0^* = 2 k_\text{holo}\alpha_\text{fs} N_\text{holo}`$, non-circular $`\alpha_\text{fs} = k_\text{holo}^{-1}(\ell_P/\bar{\lambda}_{C,e})^{2/3}(R_H^*/\bar{\lambda}_{C,e})^{1/3}`$, and the $`N_\text{holo}^k`$ ladder (Kepler scale $`R_K \approx 663.9\,\mathrm{km}`$, $`10^{40}`$/$`10^{80}`$, and $`u_P/(\rho_c^* c^2) = \tfrac{8\pi}{3} N_\text{holo}^3`$), while transparently documenting a 248× counting-convention sensitivity and $`z > 0`$ exclusion of eternal de Sitter.
- **Temporal acceleration ($`I_T`$) vs. spatial expansion ($`I_S`$) (`Sec. 5`):** Proves all-orders kinematic equivalence via $`d\tilde{s}^2 = \tau'(t)^2(-c_0^2 dt^2 + d\mathbf{x}^2)`$ ($`d\tau_o = (1+z)\,d\tau_e`$, nonrelativistic $`\Delta z/(1+z) \simeq \Delta v/c`$, Sandage–Loeb drift $`dz/d\tau_o = (1+z)H_0 - H(\tau_e)`$, $`dc/dr = -H`$), strict flatness uniqueness ($`k = 0`$), conformal Friedmann clock ODE $`(\tau'')^2 = \tfrac{8\pi G}{3}(\rho_{r,0} + \rho_{m,0}\tau') + \tfrac{1}{3}\Lambda c_0^2(\tau')^4`$ (without a dynamical dark-energy field), horizon Bekenstein–Landauer first law $`S_\text{BH} T_\text{GH} = M_H c^2`$, and exact bulk relaxation ODE $`T(z)^4 = T_0^4(1+z)^3[f_\gamma + (1-f_\gamma)(1+z)]`$ (consistent with CO thermometry yet excluded 253–527× by COBE/FIRAS for in-band Compton-$`y`$ thermalization, since $`\dot{S}_{\gamma,\text{redshift}} \equiv 0`$).
- **Radiative boundary, GR back-pressure, & BMV lifting (`Sec. 6`):** Separates closed unitarity ($`W_\text{comp,global} = 0`$) from merged-bijection and partial-trace SBNI forgetting (Reeb–Wolf equality, uniform-input optimal $`Q(x) \to k_B T \ln m_y`$), derives hemispherical Stefan–Boltzmann export ceilings forcing asymptotic reversibility $`O(g_*^{1/4}\tilde{R}^{-1/2})`$ (strong-field lensing bounded by $`(27/4)^{1/4}`$), proves exact GR back-pressure ceilings (Israel shell 1/2, photon-sphere $`\tfrac{2}{3\sqrt{3}}`$, Schwarzschild-interior fluid $`I_\alpha \le 1`$, central root $`\tfrac{52 - 4\sqrt{7}}{81}`$) plus quasistatic two-polarization blackbody Hawking-lifetime budget $`N_\text{ops}^\text{ML,Haw} = 480(R/\ell_P)^4`$, resolves static graviton double-counting vs. outgoing $`g_*`$ flux, and separates Huygens local-separable fields ($`|S_\text{CHSH}| \le 2`$, $`\mathsf{P}`$) from shared-phase BMV lifting (up to $`2\sqrt{2}`$).

</details>

<details>
<summary><strong>5. Quaternionic–Octonionic Particle Theory (<code>sgm_particle.tex</code>) — Standard Model Core, Flavor Obstructions & New Sectors</strong></summary>

- **Standard Model core from Axioms P1–P4 (`Secs. 3–4`):** Proves the 14D $`G_2`$ stabilizer chain ($`G_2 \supset \mathrm{SU}(3)_c`$, $`\mathrm{SO}(4)`$, smooth 11D double fibration, Hurwitz–Hopf ladder terminating at $`\mathrm{Spin}(8)`$), constructs the 16-state $`\mathrm{Cl}(6)`$ generation module $`S\oplus\overline{S}`$, proves chiral $`\mathrm{SU}(2)_L`$ forbids bare mass and forces the spin-0 Higgs ($`\rho_0 = 1`$), locks exact $`Q_p + Q_e = 0`$ via Majorana neutrality ($`Y_{\nu_R} = 0`$), and brackets $`N_g = 3`$ between observed $`CP`$ violation ($`J_\text{CKM} = 3.12\times 10^{-5} \implies N_g \ge 3`$) and Albert's $`J_n(\mathbb{O})`$ ceiling ($`n \le 3`$).
- **Mirror-free 3-generation packing, $`\sin^2\theta_W^\text{UV} = 3/8`$, & flavor obstructions (`Sec. 4`):** Resolves the $`48 > 27`$ obstruction strictly mirror-free via $`\mathcal{V}_\text{matter}^{(3)} = \mathbb{H}_L \otimes_{\mathbb{C}} S_{16} \otimes_{\mathbb{C}} \mathbb{C}^3_\text{gen}`$ (96 complex components) indexed by the diagonal Jordan frame of $`J_3(\mathbb{O})`$; derives $`k_1 = 5/3`$ and $`\sin^2\theta_W^\text{UV} = 3/8`$ (two-loop SM running gives $`0.21066 \pm 0.00026`$ vs. PDG 2024 $`0.23129(4)`$, requiring intermediate thresholds); and proves $`J_3(\mathbb{O})`$ Koide Frobenius equipartition ($`-0.43\sigma`$), the fixed-slice $`\deg < 6`$ $`F_4`$ Hessian obstruction, and 54D $`\mathrm{U}(3)^6`$ flavor invariance.
- **QCD equivalence & bichiral wave ontology (`Secs. 4–6`):** Derives quaternionic QCD Wong precession, Cornell confinement, and von Laue equivalence ($`M_g = M_i`$) for the 91–99% non-perturbative QCD proton mass (23% pure trace anomaly at 2 GeV). Models spin-1/2 fermions as linearly superposable bichiral rotors with Compton-localized Born position (compact in Newton–Wigner $`\hat{\mathbf{x}}_\text{NW}`$, $`e^{-2r/\bar{\lambda}_C}`$ bare tail, $`r_{Z,\text{rms}} = \tfrac{\sqrt{3}}{2}\bar{\lambda}_{C,e}`$) distinct from light-speed $`1/r`$ gravitational reach, obeying Pauli exclusion, Hurwitz–Gleason probability ($`I_3 \equiv 0`$), and $`|S_\text{CHSH}| \le 2\sqrt{2}`$.
- **Declared open boundaries (`Sec. 7`):** Explicitly flags five open frontiers: UV flavor-breaking parameters, the axion decay constant $`f_a`$ and its UV Peccei–Quinn mediator, UV Higgs stabilization if $`M_R c^2 \gg 10^7\,\mathrm{GeV}`$, direct dark-matter detection and cosmic $`\rho_\Lambda \approx 5.25\times 10^{-10}\,\mathrm{J\,m^{-3}}`$, and single-shot outcome selection (Everettian M1, Bohmian/Madelung M2, or falsifiable postquantum CQ collapse M3).

</details>

---

## Symbolic & Numerical Verification Suite (`verification/`)

Every displayed equation, numerical estimate, and spectral bound across all five papers is checked independently in standalone Python (SymPy, NumPy, SciPy, mpmath) suites paired with **mandatory negative-control mutants** (`mutant` / `numutant` deliberately corrupt a sign, factor, or operator order; the test fails unless the corruption is caught):

| Script / Audit | Size | Checks | Coverage |
| :--- | ---: | ---: | :--- |
| [`verification/sgm_check.py`](verification/sgm_check.py) | 6,501 lines / 203 blocks | **1,015 / 1,015** | `sgm_full.tex` in manuscript order: four force routes, trace distance, strong-field Schwarzschild triad, CODATA/experimental benchmarks, Compton–Planck ratios, BMV purity, SN & radiative mean-field exclusions, 1PN EIH operator, and Supplements S1–S8. |
| [`verification/sgm_wavefn_check.py`](verification/sgm_wavefn_check.py) | 11,323 lines / 402 blocks | **1,680 / 1,680** | `sgm_wavefn_full.tex` in manuscript order: quaternionic Weyl/Dirac & Maxwell biquaternions, Riccati/Eriksen decoupling, unbounded Lyapunov gap, $`c^{-2}`$ operators, WKB & Bohr–Sommerfeld Theorems 1–4, Fano octonion obstructions, and horizon Zitterbewegung limits. |
| [`verification/sgm_fields_check.py`](verification/sgm_fields_check.py) | 4,838 lines / 115 blocks | **722 / 722** | `sgm_fields.tex` in manuscript order: scalar no-go & Lovelock uniqueness, vacuum bandwidth Einstein derivation, vacuum decoupling & Casimir–GW reciprocity, flat-space Hessian Riemann reduction & Jacobi–Maupertuis geodesics, proper Planck LPI & kugelblitz floor, self-dual unification, torsion, and radiative trichotomy. |
| [`verification/sgm_horizons_check.py`](verification/sgm_horizons_check.py) | 2,911 lines / 68 blocks | **580 / 580** | `sgm_horizons.tex` in manuscript order: Gauss–Komar–Bekenstein unification, cell-relay $`\beta_\text{PPN} = 1`$ & 220-digit `mpmath` stretched horizon, Fubini & MVEH closure, 7 Planck-to-Hubble identities, Hölder CKN consistency, conditional $`H_0^*`$/QCI/$`\alpha_\text{fs}`$/$`N_\text{holo}^k`$ audit, temporal-acceleration flatness/drift/conformal Friedmann/BL/FIRAS audit, SBNI & Reeb–Wolf erasure, GR back-pressure & Hawking ML budget, and CHSH/BMV lifting. |
| [`verification/sgm_particle_check.py`](verification/sgm_particle_check.py) | 6,019 lines / 70 blocks | **586 / 586** | `sgm_particle.tex` in manuscript order: chiral rotors, Gordon/Eriksen Zitterbewegung cloud, biquaternionic photons, QCD Casimirs & trace-anomaly equivalence, $`\mathrm{Cl}(6)`$ 16-state generation with $`\mathbb{Z}_2`$-graded $`\mathrm{SU}(2)_L\times\mathrm{U}(1)_Y`$ intertwiners & Majorana neutrality, seesaw/leptogenesis/$`0\nu\beta\beta`$, axion Strong CP, $`J_3(\mathbb{O})`$ Gisin vs. stochastic martingale audits, and Koide/fixed-slice $`F_4`$ stationarity. |
| [`verification/worked_example.py`](verification/worked_example.py) | 296 lines | Spectral bench | Fourier-grid diagonalization testbench for Paper 2 Theorems 1, 2, and 4 across inhomogeneous magnetic, electric, and curved static gravitational profiles. |
| [`verification/dag_check.py`](verification/dag_check.py) | 555 lines | 15 manuscripts | Enforces manuscript-order equation alignment, acyclic backward `Derived from` DAGs (incl. self-dependency & empty-derivation rejection and `--strict` coverage), and zero unresolved `\label`/`\ref` chains across all 15 `.tex` files (`0` violations). |
| [`verification/bib.md`](verification/bib.md) | 14,089 lines | **100%** verified | Full-text literature verification grounding citations directly against primary texts across Fields, Horizons, Particle, plus Papers 1 & 2. |

---

## Lean 4 Formalization (`lean/`)

The entire Lean 4 formalization across all five papers compiles cleanly with zero errors, zero unused-variable warnings, zero `sorry`s, and zero custom axioms.

| Metric | Verified Result |
| :--- | :--- |
| **Toolchain** | `leanprover/lean4:v4.36.0` + Mathlib4 (`fc4f59e5`) |
| **Build command & status** | `cd lean && lake build` (`-Dlinter.unusedVariables=true`) — **PASS** (`7246 jobs`, `0` errors, `0` source/tactic warnings; Lean 4.36 prints Mathlib `module`-system import advisories) |
| **Codebase size** | **28** leaf modules (+ 4 umbrella modules: `SGM.lean`, `Fields.lean`, `Horizons.lean`, `Particle.lean`), **22,269** lines |
| **Proved declarations** | **447** public `theorem` / `lemma` proofs + **260** private helpers = **707** total |
| **Axiom audit (`Lean.collectAxioms`)** | **`1,784`** `SGM.*` kernel declarations audited: **`0`** `sorry`, **`0`** `admit`, **`0`** custom `axiom` — strictly `propext`, `Classical.choice`, `Quot.sound` only |

External classical-analysis inputs (such as Olver's uniform Airy matching in the Bohr–Sommerfeld assembly) are never declared as global axioms; they are passed explicitly as typed hypothesis structures (`MonotoneScalarMatchingData` in `SGM/Semiclassical/LevelTheorems.lean`) so every assumption stays visible in each theorem's type signature.

```text
Phase 1: Basic & Algebra             (SGM/Basic/*, SGM/Algebra/*)
   │
   ▼
Phase 2: Differential & Gravity      (SGM/Differential/*)
   │
   ├──▶ Phase 5: Dynamical Fields    (SGM/Fields/*)       [Paper 3]
   ├──▶ Phase 6: Horizons & Hubble   (SGM/Horizons/*)     [Paper 4]
   ├──▶ Phase 7: Particle Theory     (SGM/Particle/*)     [Paper 5]
   ▼
Phase 3: Operators & Decoupling      (SGM/Operators/*)
   │
   ▼
Phase 4: Semiclassical & Levels      (SGM/Semiclassical/*)
```

<details>
<summary><strong>Browse All 28 Lean 4 Modules Across All 7 Phases (22,269 lines, 707 proofs)</strong></summary>

#### Phase 1 — Foundations, Dimensional Analysis & Quaternionic/Octonionic Algebra
| Module | Lines | Core Theorems Formalized |
| :--- | ---: | :--- |
| `SGM/Basic/Dimensions.lean` | 138 | `no_grav_action_constant`, `dimMatrix_det` ($`\det = 2`$), `dimMatrix_mul_inv`, `planck_force_cancel_hbar`, `hbar_cancels_grav_force`, `radians_per_crossing_scale_invariant` |
| `SGM/Basic/TraceDistance.lean` | 339 | `tail_phase_trace_distance`, `box_truncation_trace_distance` ($`d_\text{tr} = \sqrt{P_\text{tail}}`$), `pure_state_measurement_prob_diff_le_trace_distance` |
| `SGM/Basic/PhaseSpace.lean` | 101 | `route_I_force_frequency`, `route_II_convective_cancellation`, `legendre_bridge`, `isotropic_refractive_index_expansion`, `magnetic_lorentz_zero_work`, `spectral_third_law` |
| `SGM/Algebra/QuaternionSpinor.lean` | 179 | `e1_sq`..`e1_mul_e3`, `vector_quaternion_product`, `quatToSpinor_spinorToQuat`, `sigma1_eq_quat`..`neg_i_sigma3_eq_left_e3`, `spinQuat_matches_pauli`, `spinQuat_right_phase_invariant`, `spinQuat_left_rotor` |
| `SGM/Algebra/BimoduleOctonions.lean` | 482 | `quat_bimodule_commutator`, `linearMap_jacobi`, `single_elem_closure_iff_assoc`, Fano `Oct` (`normSq_mul`, `left_alternative`, `right_alternative`, `commutant_collapse`, `no_commuting_complex_structure`, `oct_element_jacobi_failure`, `oct_clifford_anticomm`, `d7_real_symbol_elliptic`), `bimoduleFlow_ode`, `bimoduleFlow_norm_blowup` |
| `SGM/Algebra/WeylUniqueness.lean` | 124 | `twoSidedOp_linearIndependent` (16-element basis), `scalar_op_uniqueness`, `majoranaConj`, `majoranaConj_sq`, `majoranaConj_anticomm_e3`, `majoranaConj_comm_left`, `majoranaConj_normSq` |

#### Phase 2 — Covariant Derivations, Maxwell & Curved-Spacetime Gravity
| Module | Lines | Core Theorems Formalized |
| :--- | ---: | :--- |
| `SGM/Differential/AbstractDerivations.lean` | 115 | `operator_jacobi`, `deriv_right_fe3_commutator`, `four_by_four_operator_table` |
| `SGM/Differential/MaxwellBiquat.lean` | 170 | `div_curl_zero`, `faraday_from_potentials`, `charge_conservation_from_maxwell`, `rs_vector_energy_density`, `optical_maxwell_factorization`, `congruence_symmetric` |
| `SGM/Differential/CurvedKinematics.lean` | 393 | `schwarzschild_strong_field_triad`, `isotropic_schwarzschild_proper_accel`, `general_static_slice_proper_accel_norm`, `equivalence_principle_freefall`, `grav_pair_counting_3`, `bmv_entanglement_purity`, `sn_two_site_orthogonalization`, `eih_sandwich_symmetric`, `radiative_meanfield_gw_power_bias`, `bekenstein_bh_saturation`, `horizon_zitter_and_tolman_gap` |

#### Phase 3 — Operator Riccati Decoupling, Lyapunov Gap & $`c^{-2}`$ Convergence
| Module | Lines | Core Theorems Formalized |
| :--- | ---: | :--- |
| `SGM/Operators/RiccatiDecoupling.lean` | 557 | `riccatiMap_norm_le`, `riccatiMap_lipschitz`, `riccati_exists_unique_fixed_point`, `eriksen_block_decoupling` (full 2×2 matrix unitarity & off-diagonal annihilation), `unbounded_P_lyapunov_coercivity`, `unbounded_P_spectral_gap`, `unbounded_P_graph_contraction` |
| `SGM/Operators/CInverseSeries.lean` | 330 | `riccatiQ_contraction`, `W_binomial_ball_bound`, `cauchy_truncation_remainder`, `lapse_kinetic_identity`, `dressed_square_first_order`, `lorentz_scalar_dressing_split`, `geodetic_ppn_coefficient`, `app_a6_shift_counterexample` |
| `SGM/Operators/WeightedHilbert.lean` | 147 | `weighted_norm_equiv_integral`, `lapse_rescaling_isometry`, `weighted_to_unweighted_symmetric`, `ehrenfest_commutator_derivative`, `sgm_ehrenfest_force_law` |

#### Phase 4 — All-Speeds WKB, Sturm Comparison & Relativistic Bohr–Sommerfeld Theorems 1–4
| Module | Lines | Core Theorems Formalized |
| :--- | ---: | :--- |
| `SGM/Semiclassical/WKBPrecession.lean` | 280 | `wkb_square_terminates_hbar2`, `quasimode_spectral_distance_sq`, `lem_grav_spin_identities`, `crossed_field_ellipse_and_spin_angle`, `crossed_tanh_shape_invariance`, `crossed_tanh_zero_remainder`, `crossed_tanh_termination_positivity` |
| `SGM/Semiclassical/ActionAndLabels.lean` | 602 | `lem_levels_action_one_to_one`, `mod_pi_unique_continuous_rep`, `lem_phase_action`, `continuous_int_valued_const_on_Icc`, `lem_labels_part_b`, `lem_labels_part_c`, `lem_monotone_quadratic_bound` |
| `SGM/Semiclassical/SturmComparison.lean` | 182 | `prufer_angle_ode`, `sturm_comparison_source_positivity`, `riccati_tail_band_invariance`, `wronskian_vanish_iff_angle_diff` |
| `SGM/Semiclassical/LevelTheorems.lean` | 535 | `crossed_field_boost_congruence`, `hellmann_feynman_strict_negativity`, `strictly_neg_deriv_at_zeros_at_most_one_zero`, `thm_levels_crossed_one_to_one`, `grav_unweighted_weyl_form_identity`, `thm_levels_monotone_one_to_one` |

#### Phase 5 — Dynamical Field Equations, Vacuum Bandwidth & Radiative Graviton Sector (`lean/SGM/Fields/`)
| Module | Lines | Core Theorems Formalized |
| :--- | ---: | :--- |
| `SGM/Fields/ScalarNoGoAndLovelock.lean` | 1,001 | 28 public proofs: `nordstrom_scalar_gravity_obstruction`, `static_lapse_only_obstruction`, `ppn_1pn_uniqueness`, `matter_only_variation_obstruction`, `lovelock_4d_uniqueness_and_higher_vanishing`, `schwarzschild_exact_nonlinear_vacuum_and_komar`, `biquat_sl2c_lorentz_invariance`, `rindler_unruh_clausius_einstein_coupling`, `null_cone_symmetric_tensor_uniqueness`, `bianchi_fixes_cosmological_constant` |
| `SGM/Fields/SelfDualAndRadiative.lean` | 1,191 | 31 public proofs: `quaternionic_dirac_self_adjoint_and_interaction`, `simplicity_hodge_and_maxwell_unification`, `plebanski_scalar_curvature_and_holst_bianchi`, `weyl_rs_tt_wave_equation`, `euclidean_clifford_4x4_identities`, `sm_sakharov_sign_and_kabat_audit`, `einstein_cartan_axial_torsion_and_static_weyl`, `locc_preserves_separability` (with `PosSemidef`, Peres–Horodecki PPT & `bellPhiPlus_not_separable`), `radiative_trichotomy_branch0_and_branch1`, `belenchia_wald_complementarity_bound`, `postquantum_cq_diffusion_decoherence_tradeoff` |
| `SGM/Fields/BandwidthGravity.lean` | 2,475 | 29 public proofs: `planck_bandwidth_identities`, `bandwidth_balance_uniquely_fixes_einstein_tensor`, `plebanski_perfect_square_zero_birefringence`, `stationary_plebanski_perfect_square_zero_birefringence`, `tt_wave_fermi_sgm_and_spin2_necessity`, `spin0_breathing_wave_michelson_null`, `vacuum_energy_null_horizon_decoupling`, `horizon_entropy_lambda_identity`, `casimir_gw_reciprocity_vs_bulk_vacuum`, `two_scale_acyclicity_theorem`, `flat_space_hessian_and_schwarzschild_harmonic`, `jacobi_maupertuis_all_orders_flat_geodesics`, `unwarped_planck_substrate_and_kugelblitz_floor` |

#### Phase 6 — Holographic Horizons, Gauss's Law, Cosmology & Radiative Boundary (`lean/SGM/Horizons/`)
| Module | Lines | Core Theorems Formalized |
| :--- | ---: | :--- |
| `SGM/Horizons/GaussAndRelay.lean` | 919 | 21 public proofs: `kugelblitz_floor_identities`, `four_way_gauss_bekenstein_unification`, `weak_gravity_accessibility_bounds`, `cell_relay_planck_area_uniqueness`, `komar_gauss_uniquely_selects_profile1`, `stretched_horizon_root_exists_unique_and_enclosed`, `stretched_horizon_tolman_temperature_identity`, `canonical_uncertainty_invariance_and_mixed_frame_bound` |
| `SGM/Horizons/HorizonThermodynamics.lean` | 1,364 | 22 public proofs: `hasDerivAt_raychaudhuriExpansion_ode`, `fubini_leading_raychaudhuri_and_clausius_mismatch`, `mveh_quadruple_cancellation_einstein`, `hubble_dual_saturation_and_landauer_bridge`, `hubble_planck_power_and_potential_census`, `horizon_average_marginal_equipartition_and_tperp`, `finset_holder_quarter_three_quarters`, `ckn_multiscale_subadditivity`, `conditional_em_bridge_closure`, `qci_and_fine_structure_geometric_bridge`, `qci_four_partitions_zitterbewegung_and_action_scale`, `large_numbers_and_vacuum_catastrophe_bridge` |
| `SGM/Horizons/CosmologyAndRadiative.lean` | 905 | 16 public proofs: `hasDerivAt_weylHubble_and_deceleration`, `weyl_deSitter_kinematics`, `weyl_propagation_deceleration_and_unruh_gh`, `weyl_period_dilation_and_disk_skew`, `temporal_accel_drift_conformal_friedmann_bl_and_relaxation`, `hasDerivAt_weyl_isentropic_and_etherington`, `rad_erasure_to_ckn_three_quarters_rpow`, `photon_sphere_strong_field_radiative_factor`, `asymptotic_reversibility_bound`, `merged_bijection_coproduct_sbni`, `reeb_wolf_decoherence_vs_erasure_split`, `grav_backpressure_shell_test_central_and_hawking_budget`, `huygens_spherical_shell_flux_conservation`, `deterministic_local_chsh_bound_and_tsirelson_gap` |

#### Phase 7 — Quaternionic–Octonionic Particle Theory & Seven Frontiers (`lean/SGM/Particle/`)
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
python3 verification/dag_check.py papers/sgm_full.tex verification/sgm_check.py
python3 verification/dag_check.py papers/sgm_wavefn_full.tex verification/sgm_wavefn_check.py
python3 verification/dag_check.py papers/sgm_fields.tex verification/sgm_fields_check.py
python3 verification/dag_check.py papers/sgm_horizons.tex verification/sgm_horizons_check.py
python3 verification/dag_check.py papers/sgm_particle.tex verification/sgm_particle_check.py
for f in papers/sgm*_{medium,short}.tex; do python3 verification/dag_check.py "$f"; done

# Run all 5 SymPy/NumPy/SciPy verification suites (4,583/4,583 checks with negative-control mutants)
uv run --python 3.12 --with sympy --with scipy --with numpy python3 verification/sgm_check.py
uv run --python 3.12 --with sympy --with scipy --with numpy python3 verification/sgm_wavefn_check.py
uv run --python 3.12 --with sympy --with scipy --with numpy python3 verification/sgm_fields_check.py
uv run --python 3.12 --with sympy --with scipy --with numpy --with mpmath python3 verification/sgm_horizons_check.py
uv run --python 3.12 --with sympy --with scipy --with numpy python3 verification/sgm_particle_check.py

# Run numerical Fourier-grid spectral testbench for Paper 2 Theorems 1, 2, and 4
uv run --python 3.12 --with numpy --with scipy python3 verification/worked_example.py
```

### 2. Lean 4 Build & Axiom Audit

```bash
cd lean
lake build

# Verify zero sorry / admit / custom axiom declarations
! grep -rnE "\b(sorry|admit)\b|^\s*axiom\b" SGM/ SGM.lean

# Inspect axioms of flagship theorems across all five papers via Lean's kernel
lake env lean --stdin <<'EOF'
import SGM
#print axioms SGM.Operators.riccati_exists_unique_fixed_point
#print axioms SGM.Operators.eriksen_block_decoupling
#print axioms SGM.Operators.unbounded_P_graph_contraction
#print axioms SGM.Semiclassical.thm_levels_crossed_one_to_one
#print axioms SGM.Semiclassical.thm_levels_monotone_one_to_one
#print axioms SGM.Fields.bandwidth_balance_uniquely_fixes_einstein_tensor
#print axioms SGM.Fields.flat_space_hessian_and_schwarzschild_harmonic
#print axioms SGM.Fields.jacobi_maupertuis_all_orders_flat_geodesics
#print axioms SGM.Fields.unwarped_planck_substrate_and_kugelblitz_floor
#print axioms SGM.Fields.radiative_trichotomy_branch0_and_branch1
#print axioms SGM.Horizons.four_way_gauss_bekenstein_unification
#print axioms SGM.Horizons.komar_gauss_uniquely_selects_profile1
#print axioms SGM.Horizons.stretched_horizon_root_exists_unique_and_enclosed
#print axioms SGM.Horizons.canonical_uncertainty_invariance_and_mixed_frame_bound
#print axioms SGM.Horizons.mveh_quadruple_cancellation_einstein
#print axioms SGM.Horizons.horizon_average_marginal_equipartition_and_tperp
#print axioms SGM.Horizons.ckn_multiscale_subadditivity
#print axioms SGM.Horizons.qci_and_fine_structure_geometric_bridge
#print axioms SGM.Horizons.qci_four_partitions_zitterbewegung_and_action_scale
#print axioms SGM.Horizons.large_numbers_and_vacuum_catastrophe_bridge
#print axioms SGM.Horizons.weyl_period_dilation_and_disk_skew
#print axioms SGM.Horizons.temporal_accel_drift_conformal_friedmann_bl_and_relaxation
#print axioms SGM.Horizons.merged_bijection_coproduct_sbni
#print axioms SGM.Horizons.reeb_wolf_decoherence_vs_erasure_split
#print axioms SGM.Horizons.grav_backpressure_shell_test_central_and_hawking_budget
#print axioms SGM.Particle.cl6_one_generation_16d_module
#print axioms SGM.Particle.stochastic_j3o_born_martingale_instrument
#print axioms SGM.Particle.koide_frobenius_and_f4_stationarity
EOF
```
