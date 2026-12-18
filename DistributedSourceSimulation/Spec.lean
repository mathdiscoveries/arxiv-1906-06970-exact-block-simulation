/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option

/-!
# Frozen Specification: Distributed Source Simulation With No Communication (arXiv:1906.06970v1)

Statement-first specification formalizing the distributed source simulation setup and
Conjecture 1 of Berg, Shayevitz, Kim, and Wang (`arXiv:1906.06970v1`, Section 1, eqs. (1)–(2),
and Section 2.1, eqs. (8) and (11)), together with the explicit finite erasure counterexample
`(pUV0, pXY0)`.

* All alphabets are finite types (`Fintype`) and all distributions are real-valued probability
  mass functions (`IsPMF`).
* Logarithms in `KLLe` and `entropyOf` are natural (`Real.log`, `Real.negMulLog`); changing
  logarithm base rescales KL divergence and Shannon entropy by a positive constant, leaving
  both `∀ ε > 0, ...` in `Simulable` and `gkCommonInfo pUV = 0` invariant.
* `KLLe P Q ε` requires absolute continuity (`∀ a, Q a = 0 → P a = 0`) and
  `∑ a, P a * Real.log (P a / Q a) ≤ ε`, implementing `0 log 0 = 0` and `D(P ‖ Q) = +∞` when
  `P` is not absolutely continuous with respect to `Q`.
* `gkCommonInfo pUV` defines `C_GK(U;V) = max_{f,g : Pr(f(U)=g(V))=1} H(f(U))` using label
  alphabet `U` (without loss of generality for any finite label type, verified in `Sanity.lean`).
* Concrete witness `(pUV0, pXY0)`: `U = Fin 3` with weights `(1/8, 3/8, 4/8)` passed through an
  erasure channel with erasure probability `eps0 = 1/100000`, and `X = Bool` with weights
  `(1/4, 3/4)` passed through an erasure channel with erasure probability `1/16`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace DistributedSourceSimulation

open Finset

/-- `p` is a probability mass function on the finite type `α`. -/
def IsPMF {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- `k` is a conditional distribution (stochastic kernel) `k(b | a)`. -/
def IsKernel {α β : Type*} [Fintype β] (k : α → β → ℝ) : Prop :=
  ∀ a, IsPMF (k a)

/-- `D(P ‖ Q) ≤ ε` for the Kullback-Leibler divergence
`D(P ‖ Q) = ∑ P(a) log (P(a) / Q(a))`, with the conventions `0 log 0 = 0`
and `D(P ‖ Q) = +∞` unless `P` is absolutely continuous with respect to `Q`. -/
def KLLe {α : Type*} [Fintype α] (P Q : α → ℝ) (ε : ℝ) : Prop :=
  (∀ a, Q a = 0 → P a = 0) ∧ ∑ a, P a * Real.log (P a / Q a) ≤ ε

/-- The i.i.d. law `p_XY^{⊗n}` on `(X^n, Y^n)`. -/
def iidPair {X Y : Type*} (pXY : X × Y → ℝ) (n : ℕ) :
    (Fin n → X) × (Fin n → Y) → ℝ :=
  fun xy => ∏ i, pXY (xy.1 i, xy.2 i)

/-- The law of `(X^n, Y^n)` produced when Alice applies `kX = p_{X^n|U^n}` to `U^n`,
Bob applies `kY = p_{Y^n|V^n}` to `V^n`, and `(U^n, V^n) ~ p_UV^{⊗n}`:
`∑_{u^n, v^n} p_UV^{⊗n}(u^n, v^n) p_{X^n|U^n}(x^n|u^n) p_{Y^n|V^n}(y^n|v^n)`. -/
def inducedDist {U V X Y : Type*} [Fintype U] [Fintype V]
    (pUV : U × V → ℝ) (n : ℕ)
    (kX : (Fin n → U) → (Fin n → X) → ℝ)
    (kY : (Fin n → V) → (Fin n → Y) → ℝ) :
    (Fin n → X) × (Fin n → Y) → ℝ :=
  fun xy => ∑ uv : (Fin n → U) × (Fin n → V),
    (∏ i, pUV (uv.1 i, uv.2 i)) * kX uv.1 xy.1 * kY uv.2 xy.2

/-- `p_XY` is `(n, ε)`-simulable from `p_UV`: there are conditional distributions
`p_{X^n|U^n}` and `p_{Y^n|V^n}` whose induced law is `ε`-close in relative entropy
to `p_XY^{⊗n}`. -/
def NEpsSimulable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X]
    [Fintype Y] (pUV : U × V → ℝ) (pXY : X × Y → ℝ) (n : ℕ) (ε : ℝ) :
    Prop :=
  ∃ (kX : (Fin n → U) → (Fin n → X) → ℝ)
    (kY : (Fin n → V) → (Fin n → Y) → ℝ),
    IsKernel kX ∧ IsKernel kY ∧
      KLLe (inducedDist pUV n kX kY) (iidPair pXY n) ε

/-- `p_XY` is simulable from `p_UV`: it is `(n, ε)`-simulable for every `ε > 0`
and all sufficiently large block lengths `n`. -/
def Simulable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X]
    [Fintype Y] (pUV : U × V → ℝ) (pXY : X × Y → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, NEpsSimulable pUV pXY n ε

/-- Exact zero-divergence block simulation at block length `n`: there exist local
stochastic kernels `kX` and `kY` inducing `p_XY^{⊗n}` identically. -/
def ExactSimulable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X]
    [Fintype Y] (pUV : U × V → ℝ) (pXY : X × Y → ℝ) (n : ℕ) : Prop :=
  ∃ (kX : (Fin n → U) → (Fin n → X) → ℝ)
    (kY : (Fin n → V) → (Fin n → Y) → ℝ),
    IsKernel kX ∧ IsKernel kY ∧ inducedDist pUV n kX kY = iidPair pXY n

/-- `X - U - V - Y` forms a scalar Markov chain with `(U, V) ~ p_UV` and `(X, Y) ~ p_XY`:
there exist single-letter kernels `p_{X|U}` and `p_{Y|V}` with
`p_XY(x, y) = ∑_{u,v} p_UV(u, v) p_{X|U}(x|u) p_{Y|V}(y|v)`. -/
def MarkovRealizable {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X]
    [Fintype Y] (pUV : U × V → ℝ) (pXY : X × Y → ℝ) : Prop :=
  ∃ (cX : U → X → ℝ) (cY : V → Y → ℝ),
    IsKernel cX ∧ IsKernel cY ∧
      ∀ x y, pXY (x, y) = ∑ u, ∑ v, pUV (u, v) * cX u x * cY v y

/-- `Pr(f(U) = g(V)) = 1` under `(U, V) ~ p_UV`. -/
def AgreesAS {U V K : Type*} [Fintype U] [Fintype V] [DecidableEq K]
    (pUV : U × V → ℝ) (f : U → K) (g : V → K) : Prop :=
  ∑ uv : U × V, (if f uv.1 = g uv.2 then pUV uv else 0) = 1

/-- Shannon entropy `H(f(U))` (in nats) under `(U, V) ~ p_UV`. -/
noncomputable def entropyOf {U V K : Type*} [Fintype U] [Fintype V] [Fintype K]
    [DecidableEq K] (pUV : U × V → ℝ) (f : U → K) : ℝ :=
  ∑ k : K, Real.negMulLog
    (∑ uv : U × V, if f uv.1 = k then pUV uv else 0)

/-- Gács-Körner common information
`C_GK(U;V) = max_{f,g : Pr(f(U) = g(V)) = 1} H(f(U))`.
Labels of the common variable are taken in `U`: on the support, `f(U)` takes at most `|U|`
values and a.s. `g(V)` takes only those values, so relabelling injectively into `U` loses
no generality. For any `IsPMF pUV`, the set is finite and contains `0` via constant maps,
so `sSup` attains its maximum. -/
noncomputable def gkCommonInfo {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] (pUV : U × V → ℝ) : ℝ :=
  sSup {h : ℝ | ∃ (f : U → U) (g : V → U),
    AgreesAS pUV f g ∧ h = entropyOf pUV f}

/-- Erasure probability `ε₀ = 1 / 100000` for the witness source channel `U → V`. -/
noncomputable def eps0 : ℝ := 1 / 100000

/-- Witness source marginal `p_U` on `Fin 3`: `(1/8, 3/8, 4/8)`. -/
noncomputable def pU0 : Fin 3 → ℝ
  | 0 => 1 / 8
  | 1 => 3 / 8
  | 2 => 4 / 8

/-- Witness target marginal `p_X` on `Bool`: `(1/4, 3/4)`. -/
noncomputable def pX0 : Bool → ℝ
  | false => 1 / 4
  | true => 3 / 4

/-- Witness source erasure channel `p_{V|U}` with erasure probability `eps0 = 1/100000`. -/
noncomputable def chU0 (u : Fin 3) : Option (Fin 3) → ℝ
  | none => eps0
  | some u' => if u = u' then 1 - eps0 else 0

/-- Witness target erasure channel `p_{Y|X}` with erasure probability `1/16`. -/
noncomputable def chX0 (x : Bool) : Option Bool → ℝ
  | none => 1 / 16
  | some x' => if x = x' then 15 / 16 else 0

/-- Witness source joint distribution `p_{UV}` on `Fin 3 × Option (Fin 3)`. -/
noncomputable def pUV0 (uv : Fin 3 × Option (Fin 3)) : ℝ :=
  pU0 uv.1 * chU0 uv.1 uv.2

/-- Witness target joint distribution `p_{XY}` on `Bool × Option Bool`. -/
noncomputable def pXY0 (xy : Bool × Option Bool) : ℝ :=
  pX0 xy.1 * chX0 xy.1 xy.2

end DistributedSourceSimulation
