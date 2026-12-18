/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DistributedSourceSimulation.Spec
import DistributedSourceSimulation.Disproof

/-!
# Distributed Source Simulation With No Communication (`DistributedSourceSimulation.Basic`)

Public pure-kernel theorems for `arxiv-1906-06970-exact-block-simulation`, matching
`Challenge.lean` verbatim while keeping the internal proof module (`Disproof`) privately
imported.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace DistributedSourceSimulation

/-- C1: Both `pUV0` and `pXY0` are valid probability mass functions, and the source `pUV0`
has zero Gács-Körner common information (`C_GK(U;V) = 0`). -/
theorem witness_zero_gk :
    IsPMF pUV0 ∧ IsPMF pXY0 ∧ gkCommonInfo pUV0 = 0 :=
  witness_zero_gk_impl

/-- C2: No scalar Markov chain `X - U - V - Y` realizes `pXY0` from `pUV0`. -/
theorem witness_not_markovRealizable :
    ¬ MarkovRealizable pUV0 pXY0 :=
  witness_not_markovRealizable_impl

/-- C3: For every block length `n ≥ 2`, `pXY0^{⊗n}` is exactly simulable (zero KL divergence)
from `pUV0^{⊗n}` without communication. -/
theorem witness_exactSimulable (n : ℕ) (hn : 2 ≤ n) :
    ExactSimulable pUV0 pXY0 n :=
  witness_exactSimulable_impl n hn

/-- C4: `pXY0` is simulable from `pUV0` (for every `ε > 0`, there exists `N` such that it is
`(n, ε)`-simulable for all `n ≥ N`). -/
theorem witness_simulable :
    Simulable pUV0 pXY0 :=
  witness_simulable_impl

/-- C5: Refutation of Conjecture 1 of Berg, Shayevitz, Kim, and Wang (`arXiv:1906.06970v1`)
at arbitrary universes. -/
theorem not_conjecture_1.{u_1, u_2, u_3, u_4} :
    ¬ (∀ {U : Type u_1} {V : Type u_2} {X : Type u_3} {Y : Type u_4}
      [Fintype U] [Fintype V] [Fintype X] [Fintype Y] [DecidableEq U]
      (pUV : U × V → ℝ) (pXY : X × Y → ℝ),
      IsPMF pUV → IsPMF pXY → gkCommonInfo pUV = 0 →
      (Simulable pUV pXY ↔ MarkovRealizable pUV pXY)) :=
  not_conjecture_1_impl.{u_1, u_2, u_3, u_4}

/-- C6: Every scalar Markov-realizable pair `(pUV, pXY)` is simulable (analog memoryless
simulation; Proposition 2 of `arXiv:1906.06970v1`), confirming that Conjecture 1 fails strictly
in the forward implication. -/
theorem markovRealizable_imp_simulable {U V X Y : Type*}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    (pUV : U × V → ℝ) (pXY : X × Y → ℝ)
    (h : MarkovRealizable pUV pXY) :
    Simulable pUV pXY :=
  markovRealizable_imp_simulable_impl pUV pXY h

end DistributedSourceSimulation
