[← Back to SGM Overview](../README.md) · Previous: [← Paper I](../01_spectral_gradient_mechanics/) · Next: [Paper III — Dynamical Fields →](../03_dynamical_fields/)

# Paper II: Quaternionic Reformulation of the Dirac Equation

### *Deriving force laws from a quaternionic reformulation of the Dirac equation*

| Dimension | Scope |
| :--- | :--- |
| **Editions** | Full Reference (94 pp.) · Medium Journal Edition (17 pp.) · 4-Page PRL Summary |
| **Python Verification** | **[`verification/sgm_wavefn_check.py`](verification/sgm_wavefn_check.py)** — **`1,680 / 1,680`** passing SymPy/NumPy/SciPy checks across 402 blocks + spectral testbench [`verification/worked_example.py`](verification/worked_example.py) |
| **Lean 4 Formalization** | **[`lean/`](lean/)** (`SGMPaper2`: `AbstractDerivations`, `RiccatiDecoupling`, `WKBPrecession`, `ActionAndLabels`, `SturmComparison`, `LevelTheorems`) + shared **[`../common/lean/`](../common/lean/)** (`SGMCommon`: `QuaternionSpinor`, `BimoduleOctonions`, `WeylUniqueness`, `MaxwellBiquat`, `CurvedKinematics`, `WeightedHilbert`, `CInverseSeries`) — sorry-free, standard axioms only |
| **Shared Bibliography** | [`../bib/references-sgm.bib`](../bib/references-sgm.bib) |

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
      <td width="33%" align="center"><a href="sgm_wavefn_full.pdf"><img src="sgm_wavefn_full_thumb.png" alt="Quaternionic Dirac Full Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="sgm_wavefn_medium.pdf"><img src="sgm_wavefn_medium_thumb.png" alt="Quaternionic Dirac Medium Paper" width="220"></a></td>
      <td width="33%" align="center"><a href="sgm_wavefn_short.pdf"><img src="sgm_wavefn_short_thumb.png" alt="Quaternionic Dirac Short PRL Paper" width="220"></a></td>
    </tr>
    <tr>
      <td width="33%" align="center"><a href="sgm_wavefn_full.pdf"><strong>PDF</strong></a> · <a href="sgm_wavefn_full.tex">LaTeX</a><br><code>sgm_wavefn_full.pdf</code></td>
      <td width="33%" align="center"><a href="sgm_wavefn_medium.pdf"><strong>PDF</strong></a> · <a href="sgm_wavefn_medium.tex">LaTeX</a><br><code>sgm_wavefn_medium.pdf</code></td>
      <td width="33%" align="center"><a href="sgm_wavefn_short.pdf"><strong>PDF</strong></a> · <a href="sgm_wavefn_short.tex">LaTeX</a><br><code>sgm_wavefn_short.pdf</code></td>
    </tr>
  </tbody>
</table>

---

## Overview

[Paper I](../01_spectral_gradient_mechanics/) derives force laws from $`\mathbf{F} = -\hbar\nabla\omega|_{\mathbf{p}}`$ assuming the phase-space frequency $`\omega(\mathbf{x}, \mathbf{p})`$ is given. **Paper II** derives the exact Hermitian master frequency operator $`\hat{\omega}`$ directly from the curved-spacetime minimally coupled Dirac equation in simultaneous electromagnetic potentials $`(V, \mathbf{A})`$, Lorentz-scalar mass potentials $`V_\text{sc}`$, and stationary curved metrics (lapse $`\alpha_n`$, shift $`\mathbf{A}_g`$, conformal factor $`W`$, or general anisotropic spatial metrics $`h_{jk}`$). Encoding each two-component chiral spinor as a real quaternion ($`\mathbb{H}`$) separates spacetime rotations (left multiplication) from quantum phase and gauge couplings (right multiplication by $`e_3`$), proves exact positive/negative-frequency Riccati/Eriksen decoupling for both bounded and unbounded momentum operators, establishes a convergent pole-free $`c^{-2}`$ force catalog with Cauchy remainder bounds, proves **four one-to-one $`O(\hbar^2)`$ relativistic Bohr–Sommerfeld quantization theorems**, and establishes Hurwitz associativity uniqueness of $`\mathbb{H}`$ over the octonions $`\mathbb{O}`$ for spacetime evolution.

---

## Significant Findings (Full Manuscript Summary)

### 1. Quaternionic Dirac Reformulation, $`4\times 4`$ Operator Table, and Uniqueness
- **Exact spinor–quaternion bijection & left–right separation (Secs. II.C–II.D, Proposition 1):** Maps $`\mathbb{C}^2 \leftrightarrow \mathbb{H}`$ with $`i\psi \leftrightarrow -\psi e_3`$, $`\sigma_k\psi \leftrightarrow -e_k\psi e_3`$, $`\mathbf{s}\cdot\mathbf{e} = \psi e_3\bar{\psi}`$. Right-acting gauge derivatives $`D_t\psi = \partial_t\psi - (V/\hbar)\psi e_3`$, $`D_k\psi = \partial_k\psi + (q/\hbar)A_k\psi e_3`$ commute identically with left-acting spatial rotations and gravitomagnetic spin connections by quaternion associativity ($`[L_a, R_b] = 0`$). Rescaling the curved spinor by $`\alpha_n^{1/2}W^{3/2}`$ (unique exponent $`\alpha_n^{1/2}`$ canceling derivative shifts in the Obukhov–Silenko–Teryaev Hamiltonian) puts the conserved norm into $`\int |\psi|^2\alpha_n^{-1}d^3x`$ and gives a gauge-covariant Kosmann normal derivative coupling identically to $`\mathbf{L}`$ and $`\mathbf{S}`$ (zero anomalous gravitomagnetic moment).
- **Single-quaternion curved wave equation & $`4\times 4`$ conjugate table (Secs. III.A–III.C, App. A.2–A.3):** The curved chiral Weyl pair $`(\mathsf{N} + \mathsf{X}_W)\varphi_R = \kappa\varphi_L`$, $`(\mathsf{N} - \mathsf{X}_W)\varphi_L = \kappa\varphi_R`$ collapses for constant $`m > 0`$ into a single equivalent second-order quaternionic equation
  $$(\mathsf{N} - \mathsf{X}_W)(\mathsf{N} + \mathsf{X}_W)\psi = \kappa^2\psi,$$
  organized cleanly across the $`4\times 4`$ conjugate table $`(\bar{e}_\mu e_\nu)`$: 4 diagonal Klein–Gordon/gravitomagnetic entries, 3 border ($`0k`$) electric/lapse/gravitomagnetic pairs, and 3 interior ($`jk`$) magnetic ($`g_s = 2`$), spatial-curvature, and gravitomagnetic pairs. Appendix A.2 proves **uniqueness** of this chiral pair from Klein–Gordon factorization under translation, four $`SO(3)`$ rotations, and $`U(1)`$ phase invariance, proves a single phase-invariant quaternion cannot be massive, and proves a quaternionic Pauli fundamental theorem forcing even $`N \ge 2`$ whenever $`\Gamma^0`$ is invertible (sharpened by the massive Proca $`N = 5`$, rank-6 counterexample). Charge conjugation $`R_{e_2}`$ yields the exact single-quaternion curved Majorana equation breaking $`U(1)`$.
- **Single-biquaternion Maxwell & Bianchi/Jacobi identity (Sec. III.D):** Operator Jacobi identity on right-acting gauge derivatives directly gives homogeneous Maxwell equations; Riemann–Silberstein biquaternion $`\mathfrak{F} = \mathbf{E}\cdot\mathbf{e} + \mathsf{i}c\mathbf{B}\cdot\mathbf{e}`$ compresses all four flat Maxwell equations with sources into $`(\mathbf{e}\cdot\nabla - (\mathsf{i}/c)\partial_t)\mathfrak{F} = -\rho_q/\varepsilon_0 + \mathsf{i}\mu_0 c\,\mathbf{J}_q\cdot\mathbf{e}`$, matching the massless Weyl operator and enforcing charge conservation.

### 2. Exact Operator Riccati Decoupling, Unbounded Lyapunov Gap, and Master Frequency Equation
- **Exact positive/negative-frequency decoupling in two regimes (Sec. IV.B, Proposition 4 & App. A.8):** Substituting $`w = \mathsf{R}u`$ in the stationary Dirac block Hamiltonian yields the exact operator Riccati equation $`2mc^2\mathsf{R} = c\mathsf{P} - \{\mathsf{G}, \mathsf{R}\} - [\mathsf{R}, \hat{V}] - c\mathsf{R}\mathsf{P}\mathsf{R}`$ and manifestly Hermitian frequency operator $`\hat{h} = \mathsf{W}^{1/2}(\hat{V} + \alpha_n mc^2 + c\mathsf{P}\mathsf{R})\mathsf{W}^{-1/2}`$ ($`\mathsf{W} = 1 + \mathsf{R}^\dagger\mathsf{R}`$), proved equivalent to Eriksen's exact unitary block-diagonalization $`\mathsf{U} = e^{\mathsf{Z}}`$ ($`\operatorname{Re}\mathsf{U} \ge 1/\sqrt{2}`$):
  1. *Bounded contraction regime:* Whenever $`\epsilon \equiv (c\|\mathsf{P}\| + \|\mathsf{G}\| + \|\hat{V} - V_0\|)/(mc^2) < 1`$, the Riccati map is an $`\epsilon`$-contraction on $`\|\mathsf{R}\| \le 1`$ with a unique fixed point and clean spectral separation.
  2. *Unbounded self-adjoint $`\mathsf{P}`$ Lyapunov proof:* Removes the bounded-$`\mathsf{P}`$ and $`\alpha_n < 2`$ restrictions completely — whenever $`\alpha_n \ge \alpha_{\min} > 0`$ and $`\|\hat{V} - V_0\| < \alpha_{\min}mc^2`$ (gap $`\delta > 0`$), Kato–Rellich coercivity $`\operatorname{Re}\langle\beta\Psi, (\mathsf{H} - V_0)\Psi\rangle \ge \delta\|\Psi\|^2`$ and a Lyapunov semigroup integral prove a uniform spectral gap $`(-\delta, \delta) \subset \rho(\mathsf{H} - V_0)`$ and strict graph contraction $`\|\mathsf{R}u\| < \|u\|`$ for all $`u \neq 0`$.
- **Exact Master Frequency Equation & $`O(\hbar^0)`$ rest-frequency derivation (Sec. IV.C):**
  $$\hbar\omega\chi = \Big[V + \alpha_n\sqrt{(mc^2)^2 + c^2 W^{-1}(\hat{\boldsymbol{\pi}}^2 - q\hbar\boldsymbol{\sigma}\cdot\mathbf{B})W^{-1}} - \hat{\Pi}_g - \tfrac{1}{4}\hbar\boldsymbol{\sigma}\cdot\mathbf{B}_g + \mathsf{C}\Big]\chi.$$
  Taking the exact Moyal $`O(\hbar^0)`$ Weyl symbol proves $`\mathsf{C}|_{\hbar^0} \equiv 0`$ and derives Paper I's static frequency $`\hbar\omega = V + mc^2\alpha`$ ($`\alpha = \sqrt{\alpha_n^2 - W^2|\mathbf{A}_g|^2/c^2}`$, with $`V = \alpha V_\text{loc}`$ sitting *outside* $`\alpha_n`$) directly from the Dirac equation to all orders in $`1/c^2`$. (Also documents non-static extensions and Pauli anomalous magnetic moment $`g_s - 2`$ terms explicitly.)

### 3. Convergent $`c^{-2}`$ Force Catalog, Single Dressed Product, and Shift-Strain Moyal Calculus
- **Cauchy analyticity & explicit $`O(c^{-2N-2})`$ truncation bound (Sec. V.A):** Rescaling $`\mathsf{Q} = c\mathsf{R}`$ in $`\lambda = 1/(2mc^2)`$ yields a $`1/2`$-contraction whenever $`\|\mathsf{G}\| + \|\hat{V}\| + \|\mathsf{P}\|^2/m < mc^2/4`$, giving exact Cauchy operator-norm remainder $`2\mathcal{K}(|\lambda|/\lambda_1)^{N+1} = O(c^{-2N-2})`$.
- **Single dressed product $`\tilde{\mathsf{X}}_W\tilde{\mathsf{X}}_W^\dagger`$ replacing nested Foldy–Wouthuysen commutators (Secs. V.A–V.B, App. A.6):** Defining $`f_W \equiv \hat{V} + \mathsf{G} - V_\text{sc} - 2mc^2\ln W`$ and $`\tilde{\mathsf{X}}_W = W^{-1}e^{-f_W/(4mc^2)}\mathsf{X}e^{f_W/(4mc^2)} + O(c^{-4})`$ folds *all* $`O(c^{-2})`$ Darwin and spin-orbit couplings into one $`3\times 3`$ quaternion-table product:
  $$\frac{\hbar^2}{2m}\tilde{\mathsf{X}}_W\tilde{\mathsf{X}}_W^\dagger = W^{-1}\!\left[\frac{(\boldsymbol{\sigma}\cdot\hat{\boldsymbol{\pi}})^2}{2m} + \frac{\hbar^2}{8m^2c^2}\nabla^2 f_W + \frac{1}{2m^2c^2}\mathbf{S}\cdot(\nabla f_W\times\hat{\boldsymbol{\pi}}) + \frac{\hbar^2}{32m^3c^4}|\nabla f_W|^2\right]W^{-1},$$
  producing electric, gravitational, scalar, and curvature Darwin terms on the diagonal and Pauli, electric Thomas ($`\frac{1}{2}`$), nuclear scalar (opposite sign, reinforcing shell-model spin-orbit when attractive $`V_\text{sc}`$ and repulsive $`V`$ cancel centrally), and Fokker–de Sitter geodetic ($`\gamma_\text{PPN} + \frac{1}{2}`$) spin-orbit terms off the diagonal. Proves two exact Weyl-symbol cancellations through $`O(c^{-2})`$: (i) $`-q^2\hbar^2|\mathbf{B}|^2/(8m_0^3c^2)`$ cancels the symmetric $`\hat{\boldsymbol{\pi}}^4`$ magnetic term, and (ii) gravitational, curvature, and scalar Darwin terms cancel the $`O(\hbar^2)`$ metric/effective-mass kinetic Weyl terms identically, leaving **only electric Darwin** in the Weyl symbol. Also proves $`\mathsf{C}`$ is *not* uniquely determined by $`[\mathsf{N}, \mathsf{X}_W]`$ alone ($`V \mapsto V + \delta\alpha_n`$ counterexample).
- **Shift-strain Moyal calculus & Painlevé–Gullstrand geodetic precession (Secs. V.B–V.C, App. A.7):** Splitting $`\partial_i A_{g,j} = \Sigma_{ij} + \frac{1}{2}\epsilon_{ijk}B_{g,k}`$ cancels vorticity identically against the spin commutator, leaving only the symmetric shift-strain force $`F_{\Sigma,i} = \Sigma_{ij}p_j`$. On flat Painlevé–Gullstrand Schwarzschild slices ($`W = \alpha_n = 1`$), this reproduces full GR geodetic precession $`\frac{3GM}{2c^2 r^3}(\mathbf{x}\times\mathbf{v})`$ (Gravity Probe B: $`6{,}601.8 \pm 18.3`$ vs. GR $`6{,}606.1\text{ mas/yr}`$) entirely from shift strain (plus an exact total-derivative radial piece averaging to zero over any bound orbit), alongside the exact $`j`$-only hydrogen fine-structure spectrum.

### 4. All-Speeds WKB Dynamics & Four One-to-One $`O(\hbar^2)`$ Relativistic Bohr–Sommerfeld Theorems
- **Exact $`O(\hbar^2)`$ WKB termination, all-speeds spin precession, & quasimode bound (Sec. VI.A):** Substituting $`\tilde{\psi}_R = a(\mathbf{x})e^{iS/\hbar}`$ into the static curved second-order Dirac equation terminates *identically* at $`O(\hbar^2)`$. Factoring out the local Lorentz boost cancels the non-unitary spin transport term at *every* speed, yielding the exact all-speeds spin precession rate
  $$\boldsymbol{\Omega}_\text{spin} = \dot{\mathbf{x}}\times\nabla\ln\!\big[W(\mathcal{E}+mc^2)\big] - \frac{q\alpha_n c^2}{W^2\mathcal{E}}\mathbf{B}$$
  (unifying Thomas–BMT and all-speeds static gravitational precession) and an exact global $`L^2`$ quasimode spectral distance bound $`\operatorname{dist}(\hbar\omega, \operatorname{spec} H) \le (\hbar^2/m)\|\alpha_n^{1/2}\mathfrak{D}^2 a\|/\|\alpha_n^{-1/2}a\|`$.
- **Four rigorously proved one-to-one $`O(\hbar^2)`$ Bohr–Sommerfeld level theorems (Sec. VI.B, Appendix B Theorems 1–4, Lemmas 1–11, Propositions 7–9):** Combining Olver's uniform Airy approximation (explicit 6-row hypothesis table), Riccati tail invariance, Prüfer/Sturm monotonicity, continuous integer-label transfer, and Hellmann–Feynman strict negativity proves **exact one-to-one $`O(\hbar^2)`$ spectral matching (including simplicity and zero missing/doubled levels, upgrading Hausdorff-distance results)** across four 1D field classes:
  1. *Theorem 1 (Inhomogeneous magnetic $`B(x)`$):* SUSY pairing $`\mathcal{P}_{\pm 1}`$ with exact zero mode for every profile $`B(x) > 0`$; identifies quantitative breakdown of the $`1/c^2`$ series at $`B > m^2c^2/(2q\hbar)`$ — **$`2.2\times 10^9\text{ T}`$** for free electrons, dropping to **$`0.30\text{ T}`$** for Bismuth $`L`$-point carriers ($`\Delta_\text{gap} = 7\text{ meV}, m_c = 0.01 m_e`$), providing a direct lab test.
  2. *Theorem 2 (Added electric potential $`V(x)`$):* Energy-dependent reduction $`\mathsf{K}(E)`$ with exact first-order spin phase $`\frac{1}{2}s\hbar\Theta_\text{spin}`$ (Berry solid angle + Rammal–Wilkinson orbital-moment phase).
  3. *Theorem 3 (Crossed fields $`V = \beta_\text{d} c q A_y`$, $`0 < \beta_\text{d} < 1`$):* Proves $`\Theta_\text{spin} = -2\pi`$ identically for every profile $`B(x)`$, handles non-monotone potentials via Hellmann–Feynman strict negativity, and proves **exact zero-remainder Dirac spectra** for both uniform $`B`$ and inhomogeneous $`qA_y = \mathfrak{a}\tanh(x/L)`$ (SUSY Rosen–Morse II shape invariance).
  4. *Theorem 4 (Static curved 1D gravity $`\alpha_n(x), W(x)`$ & strained gapped graphene):* Applies to bounded smooth 1D gravitational profiles and gapped 2D Dirac materials with spatially varying Fermi velocity $`v_\text{F}(x) = c/W(x)`$ ($`\Theta_\text{spin} = -2\pi`$ whenever $`\alpha_n, V`$ are constant). Also quantifies the exact $`O(\hbar)`$ discriminant $`E_\text{root} - E_\text{full} = -s\hbar\Theta_W/(2T) + O(\hbar^2)`$ between the full Dirac rule and dropping the commutator term $`\mathsf{C}`$. *(Explicitly excludes radial Schwarzschild, unbounded uniform gravity, and massless Dirac points.)*

### 5. General Anisotropic Metrics, Non-Abelian Wong Force, Hurwitz Uniqueness, Stone Unification, & Horizon Floor
- **General anisotropic spatial metrics & non-Abelian color/weak scope (Secs. VII.C–VII.E):** Extends the $`4\times 4`$ table, Riccati decoupling, and $`O(\hbar^0)`$ rest frequency $`V + mc^2\alpha`$ to arbitrary non-conformally-flat spatial metrics $`h_{jk}`$ (relevant to Kerr, illustrated with an explicit helical triad witness) and derives the $`SU(3)`$ chromomagnetic/chromoelectric curvatures and Wong color precession/force on $`\mathbb{H}^3`$, while clearly delimiting why QCD confinement, short-range $`W^\pm/Z^0`$ ($`\lambda_W = 2.5\times 10^{-18}\text{ m}`$), and flavor-changing $`V - A`$ transitions lie outside the static external-field catalog.
- **Hurwitz uniqueness of $`\mathbb{H}`$ vs. three octonionic obstructions (Sec. VII.F, Propositions 1–3 & App. A.8):** Single-element sequential closure of left multiplications holds iff the normed division algebra is associative ($`\mathbb{R}, \mathbb{C}, \mathbb{H}`$); requiring spin non-commutativity uniquely isolates $`\mathbb{H}`$. Over the Fano octonions $`\mathbb{O}`$, three concrete obstructions block spacetime evolution: (i) left commutant collapses to $`\mathbb{R}\mathbf{1}_8`$ (forbidding a commuting complex phase $`J^2 = -\mathbf{1}_8`$), (ii) element Jacobi fails ($`[e_1,[e_2,e_4]] + \text{cyc} = -12 e_7 \neq 0`$), and (iii) the 7D octonionic Dirac operator is strictly elliptic ($`\mathcal{D}_7^2 = -\Delta_7\mathbf{1}_8`$, no light cones).
- **Stone unitary-group unification, exact static proper acceleration, & Tolman–Unruh horizon floor (Sec. VII.F, Propositions 4–6, Remark 3, Corollary 1):**
  - Proves self-adjointness of the curved optical-gravity Maxwell operator $`\hat{H}_\text{Max}^{(n)} = c\,n_\text{opt}^{-1/2}\nabla\times(n_\text{opt}^{-1/2}\,\cdot\,)`$ by operator congruence, unifying curved Dirac, curved Maxwell, and Schrödinger evolution into Stone unitary groups (contrasted with exponentially blowing up two-sided bimodule flow $`\partial_t\psi = g_0 e_3\psi e_3`$).
  - Proves causal wavefront speed $`= c`$ on arbitrary $`h_{jk}`$ and exact static GR proper acceleration $`a_\text{prop} = c^2\sqrt{h^{jk}(\partial_j\ln\alpha_n)(\partial_k\ln\alpha_n)}`$.
  - Derives the exact coordinate Margolus–Levitin / Zitterbewegung orthogonalization rate $`\nu_\text{ML}^{(\text{coord})} = 2\alpha_n mc^2/(\pi\hbar)`$ and establishes the single-particle decoupling breakdown floor $`\alpha_\text{gap} = k_B T_\text{Haw}/(2mc^2) = \hbar\kappa_\text{hor}/(4\pi mc^3)`$ where local Tolman temperature triggers pair creation.
- **Declared external inputs (Sec. VIII):** Does not derive (1) the spacetime metric / time-dilation factor $`\alpha`$ from matter (Einstein's equations) or (2) the inhomogeneous source equations for electromagnetic/gauge fields — both closed in [Paper III](../03_dynamical_fields/).

---

## Reproducing Checks & Building from Source

```bash
# Run backward-DAG & reference audit across all 3 editions
python3 ../common/verification/dag_check.py sgm_wavefn_full.tex
python3 ../common/verification/dag_check.py sgm_wavefn_medium.tex
python3 ../common/verification/dag_check.py sgm_wavefn_short.tex

# Run the 1,680-check SymPy/NumPy/SciPy verification suite and Fourier spectral testbench
uv run --python 3.12 --with sympy --with scipy --with numpy python3 verification/sgm_wavefn_check.py
uv run --python 3.12 --with numpy --with scipy python3 verification/worked_example.py

# Build Paper II Lean 4 package (automatically builds shared ../common/lean)
(cd lean && lake build)

# Build PDF from source using the shared bibliography in ../bib/
mkdir -p /tmp/latex-build
BIB="$(realpath ../bib)"
pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_wavefn_full.tex
(cd /tmp/latex-build && BIBINPUTS="$BIB:" bibtex sgm_wavefn_full)
pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_wavefn_full.tex
pdflatex -file-line-error -synctex=1 -output-directory=/tmp/latex-build sgm_wavefn_full.tex
```
