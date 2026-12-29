/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DistributedSourceSimulation.Spec
public import DistributedSourceSimulation.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sanity Checks for `DistributedSourceSimulation`

Named affirmative and negative tests covering every specification definition in `Spec.lean` / `Challenge.lean`,
hypothesis-satisfiability witnesses, and a label-alphabet check for `gkCommonInfo`:
- Label-alphabet invariance of `gkCommonInfo`: for any finite label type `K` and any
  `f : U → K`, `g : V → K` agreeing a.s. under a valid PMF `pUV`,
  `entropyOf pUV f ≤ gkCommonInfo pUV`.
- Positive Gács-Körner common information witness (the identity label on `diagBool` has entropy `log 2`, giving `C_GK ≥ log 2 > 0`).
- Hypothesis-satisfiability witnesses for `witness_exactSimulable`, `witness_simulable`,
  and `markovRealizable_imp_simulable`.
- Affirmative and negative checks covering `IsPMF`, `IsKernel`, `KLLe`, `iidPair`,
  `inducedDist`, `NEpsSimulable`, `Simulable`, `ExactSimulable`, `MarkovRealizable`,
  `AgreesAS`, `entropyOf`, `gkCommonInfo`, `eps0`, `pU0`, `pX0`, `chU0`, `chX0`,
  `pUV0`, and `pXY0`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace DistributedSourceSimulation

open Finset

/-- Perfectly correlated uniform bit pair `U = V ~ Unif(Bool)`. -/
noncomputable def diagBool (ab : Bool × Bool) : ℝ :=
  if ab.1 = ab.2 then 1 / 2 else 0

/-- Trivial point mass on `Unit × Unit`. -/
def pUnit (_ : Unit × Unit) : ℝ := 1

private lemma isPMF_diagBool : IsPMF diagBool := by
  refine ⟨fun ab => ?_, ?_⟩
  · dsimp only [diagBool]; split_ifs <;> norm_num
  · rw [Fintype.sum_prod_type]
    simp [diagBool]

private lemma isPMF_pUnit : IsPMF pUnit := by
  refine ⟨fun _ => by norm_num [pUnit], ?_⟩
  simp [pUnit]

/-! ### Label-alphabet invariance of `gkCommonInfo` -/

/-- Relabelling into `U` loses no generality in `gkCommonInfo`: for any finite label type `K`
and any `(f, g)` agreeing a.s. under a PMF `pUV`, `entropyOf pUV f ≤ gkCommonInfo pUV`. -/
theorem entropyOf_le_gkCommonInfo {U V K : Type*} [Fintype U] [Fintype V] [Fintype K]
    [DecidableEq U] [DecidableEq K]
    (pUV : U × V → ℝ) (hUV : IsPMF pUV)
    (f : U → K) (g : V → K) (hagree : AgreesAS pUV f g) :
    entropyOf pUV f ≤ gkCommonInfo pUV := by
  have hnonempty : Nonempty U := by
    by_contra hemp
    have : IsEmpty U := not_nonempty_iff.mp hemp
    have h0 : ∑ uv : U × V, pUV uv = 0 := by simp
    linarith [hUV.2]
  obtain ⟨u0⟩ := hnonempty
  classical
  -- Map each label `k` in the image of `f` to a chosen preimage in `U`, and others to `u0`.
  let φ : K → U := fun k => if h : ∃ u : U, f u = k then Classical.choose h else u0
  let f' : U → U := fun u => φ (f u)
  let g' : V → U := fun v => φ (g v)
  have hφ_inj : ∀ u1 u2 : U, f' u1 = f' u2 ↔ f u1 = f u2 := by
    intro u1 u2
    constructor
    · intro heq
      have h1 : ∃ u : U, f u = f u1 := ⟨u1, rfl⟩
      have h2 : ∃ u : U, f u = f u2 := ⟨u2, rfl⟩
      have hf1 : f' u1 = Classical.choose h1 := dite_eq_left h1
      have hf2 : f' u2 = Classical.choose h2 := dite_eq_left h2
      have hc1 : f (Classical.choose h1) = f u1 := Classical.choose_spec h1
      have hc2 : f (Classical.choose h2) = f u2 := Classical.choose_spec h2
      rw [← hc1, ← hf1, heq, hf2, hc2]
    · intro heq
      simp [f', heq]
  have hagree' : AgreesAS pUV f' g' := by
    unfold AgreesAS at hagree ⊢
    have hle1 : ∑ uv : U × V, (if f uv.1 = g uv.2 then pUV uv else 0) ≤
        ∑ uv : U × V, (if f' uv.1 = g' uv.2 then pUV uv else 0) := by
      refine Finset.sum_le_sum fun uv _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact False.elim (h2 (congrArg φ h1))
      · exact hUV.1 uv
      · exact le_rfl
    have hle2 : ∑ uv : U × V, (if f' uv.1 = g' uv.2 then pUV uv else 0) ≤
        ∑ uv : U × V, pUV uv := by
      refine Finset.sum_le_sum fun uv _ => ?_
      split_ifs
      · exact le_rfl
      · exact hUV.1 uv
    linarith [hUV.2]
  have hent : entropyOf pUV f = entropyOf pUV f' := by
    unfold entropyOf
    have hsum_k : ∑ k : K, Real.negMulLog (∑ uv : U × V, if f uv.1 = k then pUV uv else 0) =
        ∑ k ∈ Finset.univ.image f, Real.negMulLog (∑ uv : U × V, if f uv.1 = k then pUV uv else 0) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      have hzero : ∑ uv : U × V, (if f uv.1 = k then pUV uv else 0) = 0 := by
        refine Finset.sum_eq_zero fun uv _ => ?_
        have hne : f uv.1 ≠ k := fun h => hk (Finset.mem_image.mpr ⟨uv.1, Finset.mem_univ _, h⟩)
        simp [hne]
      simp [hzero, Real.negMulLog]
    have hsum_u : ∑ u : U, Real.negMulLog (∑ uv : U × V, if f' uv.1 = u then pUV uv else 0) =
        ∑ u ∈ Finset.univ.image f', Real.negMulLog (∑ uv : U × V, if f' uv.1 = u then pUV uv else 0) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_).symm
      have hzero : ∑ uv : U × V, (if f' uv.1 = u then pUV uv else 0) = 0 := by
        refine Finset.sum_eq_zero fun uv _ => ?_
        have hne : f' uv.1 ≠ u := fun h => hu (Finset.mem_image.mpr ⟨uv.1, Finset.mem_univ _, h⟩)
        simp [hne]
      simp [hzero, Real.negMulLog]
    rw [hsum_k, hsum_u]
    refine Finset.sum_bij (fun k _ => φ k) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨u, _, rfl⟩
      exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    · intro k1 hk1 k2 hk2 heq
      rcases Finset.mem_image.mp hk1 with ⟨u1, _, rfl⟩
      rcases Finset.mem_image.mp hk2 with ⟨u2, _, rfl⟩
      exact (hφ_inj u1 u2).mp heq
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨u1, _, rfl⟩
      exact ⟨f u1, Finset.mem_image.mpr ⟨u1, Finset.mem_univ _, rfl⟩, rfl⟩
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨u1, _, rfl⟩
      congr 1
      refine Finset.sum_congr rfl fun uv _ => ?_
      have hiff : f uv.1 = f u1 ↔ f' uv.1 = φ (f u1) := (hφ_inj uv.1 u1).symm
      simp [hiff]
  rw [hent]
  unfold gkCommonInfo
  have hfin : {h : ℝ | ∃ (f1 : U → U) (g1 : V → U), AgreesAS pUV f1 g1 ∧ h = entropyOf pUV f1}.Finite := by
    have hsub : {h : ℝ | ∃ (f1 : U → U) (g1 : V → U), AgreesAS pUV f1 g1 ∧ h = entropyOf pUV f1} ⊆
        Set.range (fun f1 : U → U => entropyOf pUV f1) := by
      rintro h ⟨f1, _, _, rfl⟩
      exact ⟨f1, rfl⟩
    exact (Set.finite_range _).subset hsub
  exact le_csSup hfin.bddAbove ⟨f', g', hagree', rfl⟩

/-! ### Hypothesis-satisfiability witnesses for compared theorems -/

theorem witness_exactSimulable_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem witness_simulable_nonvacuous :
    ∃ (ε : ℝ) (_ : ε > 0), True :=
  ⟨1, one_pos, trivial⟩

/-- Identity channels realize any `p` as a scalar Markov chain. -/
theorem sanity_identity_markov {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (p : U × V → ℝ) :
    MarkovRealizable p p := by
  unfold MarkovRealizable IsKernel IsPMF
  refine ⟨fun u x => if u = x then (1 : ℝ) else 0,
    fun v y => if v = y then (1 : ℝ) else 0, ?_, ?_, ?_⟩
  · intro u
    refine ⟨fun x => by dsimp only; split_ifs <;> norm_num, by simp⟩
  · intro v
    refine ⟨fun y => by dsimp only; split_ifs <;> norm_num, by simp⟩
  · intro x y
    simp

theorem markovRealizable_imp_simulable_nonvacuous :
    ∃ (U : Type) (V : Type) (X : Type) (Y : Type)
      (_ : Fintype U) (_ : Fintype V) (_ : Fintype X) (_ : Fintype Y)
      (pUV : U × V → ℝ) (pXY : X × Y → ℝ) (_ : MarkovRealizable pUV pXY)
      (ε : ℝ) (_ : ε > 0), True :=
  ⟨Bool, Bool, Bool, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    diagBool, diagBool, sanity_identity_markov diagBool, 1, one_pos, trivial⟩

/-! ### Affirmative definition checks -/

theorem isPMF_witness_pUV0 : IsPMF pUV0 := witness_zero_gk.1

theorem isPMF_witness_pXY0 : IsPMF pXY0 := witness_zero_gk.2.1

theorem isKernel_identity_bool :
    IsKernel (fun u x : Bool => if u = x then (1 : ℝ) else 0) := by
  intro u
  exact ⟨fun x => by dsimp only; split_ifs <;> norm_num, by simp⟩

theorem klLe_self_zero : KLLe diagBool diagBool 0 := by
  refine ⟨fun _ h => h, ?_⟩
  have h0 : ∑ ab : Bool × Bool, diagBool ab * Real.log (diagBool ab / diagBool ab) = 0 := by
    refine Finset.sum_eq_zero fun ab _ => ?_
    by_cases h : diagBool ab = 0
    · simp [h]
    · simp [div_self h]
  linarith

theorem iidPair_one_diagBool :
    iidPair diagBool 1 (fun _ => false, fun _ => false) = 1 / 2 := by
  simp [iidPair, diagBool]

theorem inducedDist_identity_one :
    inducedDist diagBool 1
      (fun u x => if u = x then 1 else 0)
      (fun v y => if v = y then 1 else 0)
      (fun _ => false, fun _ => false) = 1 / 2 := by
  unfold inducedDist
  rw [Fintype.sum_prod_type]
  simp [diagBool]

theorem nEpsSimulable_diagBool :
    NEpsSimulable diagBool diagBool 1 0 := by
  refine ⟨fun u x => if u = x then 1 else 0, fun v y => if v = y then 1 else 0, ?_, ?_, ?_⟩
  · intro u; exact ⟨fun x => by dsimp only; split_ifs <;> norm_num, by simp⟩
  · intro v; exact ⟨fun y => by dsimp only; split_ifs <;> norm_num, by simp⟩
  · have heq : inducedDist diagBool 1
        (fun u x => if u = x then 1 else 0)
        (fun v y => if v = y then 1 else 0) = iidPair diagBool 1 := by
      funext ⟨x, y⟩
      unfold inducedDist iidPair
      rw [Fintype.sum_prod_type]
      simp
    rw [heq]
    refine ⟨fun _ h => h, ?_⟩
    have h0 : ∑ xy : (Fin 1 → Bool) × (Fin 1 → Bool),
        iidPair diagBool 1 xy * Real.log (iidPair diagBool 1 xy / iidPair diagBool 1 xy) = 0 := by
      refine Finset.sum_eq_zero fun xy _ => ?_
      by_cases h : iidPair diagBool 1 xy = 0
      · simp [h]
      · simp [div_self h]
    linarith

theorem simulable_diagBool_self : Simulable diagBool diagBool :=
  markovRealizable_imp_simulable diagBool diagBool (sanity_identity_markov diagBool)

/-- Closed kernel-applied instantiability witness for `markovRealizable_imp_simulable`. -/
theorem markovRealizable_imp_simulable_witness :
    ∃ N : ℕ, ∀ n ≥ N, NEpsSimulable diagBool diagBool n 1 :=
  markovRealizable_imp_simulable diagBool diagBool (sanity_identity_markov diagBool) 1 one_pos

/-- Closed kernel-applied instantiability witness for `witness_simulable`. -/
theorem witness_simulable_witness :
    ∃ N : ℕ, ∀ n ≥ N, NEpsSimulable pUV0 pXY0 n 1 :=
  witness_simulable 1 one_pos

theorem exactSimulable_witness_two : ExactSimulable pUV0 pXY0 2 :=
  witness_exactSimulable 2 le_rfl

theorem agreesAS_id_diagBool : AgreesAS diagBool id id := by
  unfold AgreesAS
  rw [Fintype.sum_prod_type]
  simp [diagBool]

theorem entropyOf_id_diagBool : entropyOf diagBool id = Real.log 2 := by
  unfold entropyOf
  simp [Fintype.sum_prod_type, diagBool, Real.negMulLog, Real.log_inv]

theorem gkCommonInfo_diagBool_pos : 0 < gkCommonInfo diagBool := by
  have hle : entropyOf diagBool id ≤ gkCommonInfo diagBool :=
    entropyOf_le_gkCommonInfo diagBool isPMF_diagBool id id agreesAS_id_diagBool
  rw [entropyOf_id_diagBool] at hle
  linarith [Real.log_two_gt_d9]

theorem eps0_pos_check : 0 < eps0 := by norm_num [eps0]

theorem pU0_values_check : pU0 0 = 1 / 8 ∧ pU0 1 = 3 / 8 ∧ pU0 2 = 4 / 8 := by
  norm_num [pU0]

theorem pX0_values_check : pX0 false = 1 / 4 ∧ pX0 true = 3 / 4 := by
  norm_num [pX0]

theorem chU0_none_check : chU0 0 none = eps0 := rfl

theorem chX0_none_check : chX0 false none = 1 / 16 := rfl

theorem pUV0_none_check : pUV0 (0, none) = 1 / 800000 := by
  norm_num [pUV0, pU0, chU0, eps0]

theorem pXY0_none_check : pXY0 (false, none) = 1 / 64 := by
  norm_num [pXY0, pX0, chX0]

/-! ### Negative definition checks (planted mutants rejected) -/

theorem not_isPMF_zero : ¬ IsPMF (fun _ : Bool => (0 : ℝ)) := by
  rintro ⟨_, hsum⟩
  norm_num at hsum

theorem not_isKernel_zero : ¬ IsKernel (fun (_ : Bool) (_ : Bool) => (0 : ℝ)) := by
  intro h
  exact not_isPMF_zero (h false)

theorem not_klLe_neg_eps : ¬ KLLe diagBool diagBool (-1) := by
  rintro ⟨_, hle⟩
  have h0 : ∑ ab : Bool × Bool, diagBool ab * Real.log (diagBool ab / diagBool ab) = 0 := by
    refine Finset.sum_eq_zero fun ab _ => ?_
    by_cases h : diagBool ab = 0
    · simp [h]
    · simp [div_self h]
  linarith

theorem not_klLe_violated_support :
    ¬ KLLe (fun _ : Bool × Bool => (1 / 4 : ℝ)) diagBool 10 := by
  rintro ⟨hac, _⟩
  have h := hac (false, true) (by simp [diagBool])
  norm_num at h

theorem iidPair_mismatch_ne_one :
    iidPair diagBool 1 (fun _ => false, fun _ => true) ≠ 1 := by
  simp [iidPair, diagBool]

theorem inducedDist_const_ne_diagBool :
    inducedDist pUnit 1
      (fun _ x => if x = (fun _ => false) then 1 else 0)
      (fun _ y => if y = (fun _ => true) then 1 else 0) ≠ iidPair diagBool 1 := by
  intro h
  have h1 := congr_fun h (fun _ => false, fun _ => true)
  unfold inducedDist iidPair at h1
  simp [pUnit, diagBool] at h1

private lemma kl_unit_diagBool_ge {n : ℕ} (hn : 1 ≤ n)
    (kX : (Fin n → Unit) → (Fin n → Bool) → ℝ)
    (kY : (Fin n → Unit) → (Fin n → Bool) → ℝ)
    (hkX : IsKernel kX) (hkY : IsKernel kY) {ε : ℝ}
    (hKL : KLLe (inducedDist pUnit n kX kY) (iidPair diagBool n) ε) :
    Real.log 2 ≤ ε := by
  let u0 : Fin n → Unit := fun _ => ()
  let qX : (Fin n → Bool) → ℝ := kX u0
  let qY : (Fin n → Bool) → ℝ := kY u0
  have hind : ∀ xy : (Fin n → Bool) × (Fin n → Bool),
      inducedDist pUnit n kX kY xy = qX xy.1 * qY xy.2 := by
    intro xy
    unfold inducedDist
    have hcard : ∀ uv : (Fin n → Unit) × (Fin n → Unit), uv = (u0, u0) := by
      rintro ⟨u, v⟩
      ext i <;> rfl
    rw [Finset.sum_eq_single (u0, u0)]
    · simp [pUnit, qX, qY]
    · intro uv _ hne
      exact False.elim (hne (hcard uv))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  -- Some `x0` has `qX x0 > 0` and some `y0` has `qY y0 > 0`.
  have hexX : ∃ x0, 0 < qX x0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ x, qX x = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (hall x) ((hkX u0).1 x)
    linarith [(hkX u0).2]
  have hexY : ∃ y0, 0 < qY y0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ y, qY y = 0 := Finset.sum_eq_zero fun y _ => le_antisymm (hall y) ((hkY u0).1 y)
    linarith [(hkY u0).2]
  rcases hexX with ⟨x0, hx0⟩
  rcases hexY with ⟨y0, hy0⟩
  have hxy_eq : ∀ x y, 0 < qX x → 0 < qY y → x = y := by
    intro x y hx hy
    by_contra hne
    have hiid0 : iidPair diagBool n (x, y) = 0 := by
      have hex : ∃ i, x i ≠ y i := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [diagBool, hi])
    have hzero := hKL.1 (x, y) hiid0
    rw [hind (x, y)] at hzero
    exact ne_of_gt (mul_pos hx hy) hzero
  have hy0_eq : y0 = x0 := (hxy_eq x0 y0 hx0 hy0).symm
  rw [hy0_eq] at hy0
  have hqX_only : ∀ x, x ≠ x0 → qX x = 0 := by
    intro x hne
    by_contra hnz
    have hpos : 0 < qX x := lt_of_le_of_ne ((hkX u0).1 x) (Ne.symm hnz)
    exact hne (hxy_eq x x0 hpos hy0)
  have hqY_only : ∀ y, y ≠ x0 → qY y = 0 := by
    intro y hne
    by_contra hnz
    have hpos : 0 < qY y := lt_of_le_of_ne ((hkY u0).1 y) (Ne.symm hnz)
    exact hne (hxy_eq x0 y hx0 hpos).symm
  have hqX1 : qX x0 = 1 := by
    have hsum := (hkX u0).2
    rw [Finset.sum_eq_single x0] at hsum
    · exact hsum
    · intro x _ hne; exact hqX_only x hne
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hqY1 : qY x0 = 1 := by
    have hsum := (hkY u0).2
    rw [Finset.sum_eq_single x0] at hsum
    · exact hsum
    · intro y _ hne; exact hqY_only y hne
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hkl_val : ∑ xy : (Fin n → Bool) × (Fin n → Bool),
      inducedDist pUnit n kX kY xy *
        Real.log (inducedDist pUnit n kX kY xy / iidPair diagBool n xy) =
      (n : ℝ) * Real.log 2 := by
    rw [Finset.sum_eq_single (x0, x0)]
    · rw [hind (x0, x0), hqX1, hqY1, mul_one, one_mul]
      have hiid_val : iidPair diagBool n (x0, x0) = (1 / 2 : ℝ) ^ n := by
        simp [iidPair, diagBool]
      rw [hiid_val, Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
        Real.log_pow, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
      ring
    · intro xy _ hne
      rw [hind xy]
      by_cases hx : xy.1 = x0
      · have hy : xy.2 ≠ x0 := fun h => hne (Prod.ext hx h)
        simp [hqY_only xy.2 hy]
      · simp [hqX_only xy.1 hx]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul : Real.log 2 ≤ (n : ℝ) * Real.log 2 := by nlinarith
  linarith [hKL.2]

theorem not_nEpsSimulable_unit_diagBool :
    ¬ NEpsSimulable pUnit diagBool 1 (1 / 2) := by
  rintro ⟨kX, kY, hkX, hkY, hKL⟩
  have h := kl_unit_diagBool_ge le_rfl kX kY hkX hkY hKL
  linarith [Real.log_two_gt_d9]

theorem not_simulable_unit_diagBool : ¬ Simulable pUnit diagBool := by
  intro hS
  obtain ⟨N, hN⟩ := hS (1 / 2) (by norm_num)
  obtain ⟨kX, kY, hkX, hkY, hKL⟩ := hN (max N 1) (le_max_left N 1)
  have h := kl_unit_diagBool_ge (le_max_right N 1) kX kY hkX hkY hKL
  linarith [Real.log_two_gt_d9]

theorem not_exactSimulable_unit_diagBool : ¬ ExactSimulable pUnit diagBool 1 := by
  rintro ⟨kX, kY, hkX, hkY, heq⟩
  apply not_nEpsSimulable_unit_diagBool
  refine ⟨kX, kY, hkX, hkY, ?_⟩
  rw [heq]
  refine ⟨fun _ h => h, ?_⟩
  have h0 : ∑ xy : (Fin 1 → Bool) × (Fin 1 → Bool),
      iidPair diagBool 1 xy * Real.log (iidPair diagBool 1 xy / iidPair diagBool 1 xy) = 0 := by
    refine Finset.sum_eq_zero fun xy _ => ?_
    by_cases h : iidPair diagBool 1 xy = 0
    · simp [h]
    · simp [div_self h]
  linarith

theorem not_markovRealizable_unit_diagBool : ¬ MarkovRealizable pUnit diagBool := by
  intro hM
  exact not_simulable_unit_diagBool (markovRealizable_imp_simulable pUnit diagBool hM)

theorem not_agreesAS_swap_diagBool : ¬ AgreesAS diagBool id Bool.not := by
  unfold AgreesAS
  rw [Fintype.sum_prod_type]
  simp [diagBool]

theorem entropyOf_id_diagBool_ne_zero : entropyOf diagBool id ≠ 0 := by
  rw [entropyOf_id_diagBool]
  linarith [Real.log_two_gt_d9]

theorem gkCommonInfo_diagBool_ne_zero : gkCommonInfo diagBool ≠ 0 :=
  ne_of_gt gkCommonInfo_diagBool_pos

theorem eps0_ne_zero : eps0 ≠ 0 := by norm_num [eps0]

theorem pU0_zero_ne_quarter : pU0 0 ≠ 1 / 4 := by norm_num [pU0]

theorem pX0_false_ne_half : pX0 false ≠ 1 / 2 := by norm_num [pX0]

theorem chU0_mismatch_ne_one : chU0 0 (some 1) ≠ 1 := by norm_num [chU0]

theorem chX0_mismatch_ne_one : chX0 false (some true) ≠ 1 := by norm_num [chX0]

theorem pUV0_mismatch_ne_one : pUV0 (0, some 1) ≠ 1 := by norm_num [pUV0, chU0]

theorem pXY0_mismatch_ne_one : pXY0 (false, some true) ≠ 1 := by norm_num [pXY0, chX0]

end DistributedSourceSimulation
