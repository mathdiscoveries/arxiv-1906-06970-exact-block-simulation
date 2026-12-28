# Exact Block Simulation Without Communication: Disproof of a Conjecture of Berg, Shayevitz, Kim, and Wang

Lean 4.35 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/arxiv-1906-06970-exact-block-simulation
- **License:** Apache-2.0

## Scope and Coverage

This repository packages the `DistributedSourceSimulation` Lean 4.35 + Mathlib library (`6` of `6` compared theorems proved unconditionally in pure-kernel Lean 4, `0` external barriers; zero `sorry` in `Solution.lean` and the audited proof library, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only; `Challenge.lean` intentionally holds the `6` Palomar Comparator `sorry` placeholders):

1. `witness_zero_gk`: Both $p_{UV}^{(0)}$ and $p_{XY}^{(0)}$ are valid probability mass functions, and the source $p_{UV}^{(0)}$ (marginal $(\tfrac{1}{8}, \tfrac{3}{8}, \tfrac{4}{8})$ passed through an independent erasure channel of probability $\varepsilon_0 = 10^{-5}$) has zero Gács–Körner common information, $C_{\mathrm{GK}}(U;V) = 0$.
2. `witness_not_markovRealizable`: No single-letter Markov chain $X - U - V - Y$ realizes $p_{XY}^{(0)}$ (marginal $(\tfrac{1}{4}, \tfrac{3}{4})$ passed through an independent erasure channel of probability $\tfrac{1}{16}$) from $p_{UV}^{(0)}$.
3. `witness_exactSimulable`: For every integer block length $n \ge 2$, $(p_{XY}^{(0)})^{\otimes n}$ is exactly simulable (zero KL divergence) from $(p_{UV}^{(0)})^{\otimes n}$ without communication, via explicit deterministic partitions at $n = 2$ and $n = 3$, erasure-conditioned deconvolution at Bob's terminal, and block concatenation ($n = 2a + 3b$).
4. `witness_simulable`: $p_{XY}^{(0)}$ is asymptotically simulable from $p_{UV}^{(0)}$ in unnormalized KL divergence.
5. `not_conjecture_1`: Universe-polymorphic refutation of Conjecture 1 of Berg, Shayevitz, Kim, and Wang (`arXiv:1906.06970v1`).
6. `markovRealizable_imp_simulable`: Every scalar Markov-realizable pair of finite real-valued tables is simulable via product memoryless channels under the formal support-and-log-ratio criterion (specializing on finite PMFs to Proposition 2 of `arXiv:1906.06970v1`), confirming that Conjecture 1 fails strictly in the forward implication.

## Prior Work

- T. Berg, O. Shayevitz, Y.-H. Kim, and L. Wang, *Distributed Source Simulation With No Communication*, `arXiv:1906.06970v1` (17 June 2019), https://arxiv.org/abs/1906.06970 (read in full text; Section 1 eqs. (1)–(2), Proposition 2, and Conjecture 1 on p. 4). Published in *IEEE Trans. Inf. Theory* **67** (2021), no. 2, 886–901, `doi:10.1109/TIT.2020.3034469` (Crossref metadata verified; paywalled journal full text not consulted).
- S. Kamath and V. Anantharam, *On Non-Interactive Simulation of Joint Distributions*, `arXiv:1505.00769v2`, *IEEE Trans. Inf. Theory* **62** (2016), no. 6, 3419–3435, https://arxiv.org/abs/1505.00769 (Section I read directly).
- B. Ghazi, P. Kamath, and M. Sudan, *Decidability of Non-Interactive Simulation of Joint Distributions*, `arXiv:1607.04322v1` (2016), https://arxiv.org/abs/1607.04322 (Section 1 read directly).
- A. De, E. Mossel, and J. Neeman, *Non interactive simulation of correlated distributions is decidable*, `arXiv:1701.01485v2` (SODA 2018), https://arxiv.org/abs/1701.01485 (Section 1 read directly).
- P. Cuff, *Distributed Channel Synthesis*, `arXiv:1208.4415v3`, *IEEE Trans. Inf. Theory* **59** (2013), no. 11, 7071–7096, https://arxiv.org/abs/1208.4415 (Section I read directly).
- L. Yu and V. Y. F. Tan, *Common Information, Noise Stability, and Their Extensions*, `arXiv:2211.01788v1`, *Found. Trends Commun. Inf. Theory* **19** (2022), no. 2, 107–389, https://arxiv.org/abs/2211.01788 (read directly).
- L. Yu and V. Y. F. Tan, *Wyner's Common Information under Rényi Divergence Measures*, `arXiv:1709.02168v3` (2017/2019), https://arxiv.org/abs/1709.02168 (abstract reviewed directly; distributed source simulation with common randomness under Rényi divergences).
- T. Berg, O. Shayevitz, Y.-H. Kim, and L. Wang, *Some Results on Distributed Source Simulation with no Communication*, *2019 IEEE Information Theory Workshop (ITW)*, pp. 1–5, `doi:10.1109/ITW44776.2019.8989131`, https://doi.org/10.1109/ITW44776.2019.8989131 (earlier conference version; Crossref metadata verified, paywalled full text not consulted).
- H. Natur and U. Pereg, *Empirical Coordination of Quantum Correlations*, *2025 IEEE Information Theory Workshop (ITW)*, `doi:10.1109/ITW62417.2025.11240511`, https://doi.org/10.1109/ITW62417.2025.11240511 (external citing work on quantum empirical coordination; Crossref metadata verified, paywalled full text not consulted).
- A. D. Wyner, *The common information of two dependent random variables*, *IEEE Trans. Inf. Theory* **21** (1975), no. 2, 163–179, `doi:10.1109/TIT.1975.1055346`, https://doi.org/10.1109/TIT.1975.1055346 (classical background; Crossref metadata verified, paywalled full text not consulted).
- H. S. Witsenhausen, *On sequences of pairs of dependent random variables*, *SIAM J. Appl. Math.* **28** (1975), no. 1, 100–113, `doi:10.1137/0128010`, https://doi.org/10.1137/0128010 (classical background; Crossref metadata verified, paywalled full text not consulted).
- Lei Yu, Vincent Y. F. Tan, "On Non-Interactive Simulation of Binary Random Variables" ([arXiv:1904.03932](https://arxiv.org/abs/1904.03932)).
- Xiaosheng Mu, Luciano Pomatto, Philipp Strack, Omer Tamuz, "From Blackwell Dominance in Large Samples to Renyi Divergences and Back Again" ([arXiv:1906.02838](https://arxiv.org/abs/1906.02838)).
- Ian George, Min-Hsiu Hsieh, Eric Chitambar, "One-Shot Distributed Source Simulation: As Quantum as it Can Get" ([arXiv:2301.04301](https://arxiv.org/abs/2301.04301)).
- Hojat Allah Salehi, Farhad Shirani, "On Non-Interactive Simulation of Distributed Sources with Finite Alphabets" ([arXiv:2403.00989](https://arxiv.org/abs/2403.00989)).
- **Husein Natur, Uzi Pereg**, *"Empirical Coordination of Quantum Correlations"* ([arXiv:2412.17119](https://arxiv.org/abs/2412.17119))

## Build and Check

```bash
lake build
lake env lean DistributedSourceSimulation/Verify.lean
lake env lean DistributedSourceSimulation/Sanity.lean
```

`lake build` compiles the default Lake targets (`DistributedSourceSimulation`, `Challenge`, and `Solution`). `Verify.lean` prints axioms for the `52` explicitly listed declarations (`6` compared theorems and `46` `Sanity.lean` declarations), and independent `Challenge`/`Solution` equivalence checking runs via the external Palomar Comparator against `comparator.json` after submission.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline after submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
