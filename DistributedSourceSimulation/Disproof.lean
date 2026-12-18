/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DistributedSourceSimulation.Spec
import Mathlib.Tactic.FinCases

/-!
# Pure-Kernel Disproof of Conjecture 1 (arXiv:1906.06970v1)

Internal proof module proving all six theorems of `DistributedSourceSimulation`:
- `pUV0` and `pXY0` are valid PMFs and `gkCommonInfo pUV0 = 0`;
- `¬ MarkovRealizable pUV0 pXY0` (splitting any atom forces erasure probability `> 1/16`,
  while no subset of `{1/8, 3/8, 4/8}` sums to `1/4`);
- `ExactSimulable pUV0 pXY0 n` for `n = 2, 3`, hence all `n ≥ 2` by Frobenius semigroup
  closure (`n = 2a + 3b`) and block concatenation;
- `Simulable pUV0 pXY0` and universe-polymorphic `not_conjecture_1`;
- `markovRealizable_imp_simulable` (analog memoryless simulation, Proposition 2 of
  `arXiv:1906.06970v1`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace DistributedSourceSimulation

open Finset

section ConcreteWitness

private lemma pU0_pos (u : Fin 3) : 0 < pU0 u := by
  fin_cases u <;> norm_num [pU0]

private lemma pU0_ge (u : Fin 3) : (1 / 8 : ℝ) ≤ pU0 u := by
  fin_cases u <;> norm_num [pU0]

private lemma sum_pU0 : ∑ u : Fin 3, pU0 u = 1 := by
  simp [Fin.sum_univ_three, pU0]
  norm_num

private lemma pX0_pos (x : Bool) : 0 < pX0 x := by
  cases x <;> norm_num [pX0]

private lemma sum_pX0 : ∑ x : Bool, pX0 x = 1 := by
  simp [pX0]
  norm_num

private lemma chU0_nonneg (u : Fin 3) (v : Option (Fin 3)) : 0 ≤ chU0 u v := by
  cases v with
  | none => norm_num [chU0, eps0]
  | some u' =>
    dsimp only [chU0]
    split_ifs <;> norm_num [eps0]

private lemma sum_chU0 (u : Fin 3) : ∑ v : Option (Fin 3), chU0 u v = 1 := by
  rw [Fintype.sum_option]
  simp [chU0, eps0]

private lemma chX0_nonneg (x : Bool) (y : Option Bool) : 0 ≤ chX0 x y := by
  cases y with
  | none => norm_num [chX0]
  | some x' =>
    dsimp only [chX0]
    split_ifs <;> norm_num

private lemma sum_chX0 (x : Bool) : ∑ y : Option Bool, chX0 x y = 1 := by
  rw [Fintype.sum_option]
  simp [chX0]
  norm_num

lemma isPMF_pUV0_impl : IsPMF pUV0 := by
  refine ⟨fun uv => mul_nonneg (le_of_lt (pU0_pos uv.1)) (chU0_nonneg uv.1 uv.2), ?_⟩
  simp only [Fintype.sum_prod_type, pUV0, ← Finset.mul_sum, sum_chU0, mul_one, sum_pU0]

lemma isPMF_pXY0_impl : IsPMF pXY0 := by
  refine ⟨fun xy => mul_nonneg (le_of_lt (pX0_pos xy.1)) (chX0_nonneg xy.1 xy.2), ?_⟩
  simp only [Fintype.sum_prod_type, pXY0, ← Finset.mul_sum, sum_chX0, mul_one, sum_pX0]

private lemma pUV0_none_pos (u : Fin 3) : 0 < pUV0 (u, none) := by
  have h1 := pU0_pos u
  have h2 : (0 : ℝ) < eps0 := by norm_num [eps0]
  exact mul_pos h1 h2

private lemma pUV0_some_pos (u : Fin 3) : 0 < pUV0 (u, some u) := by
  have h1 := pU0_pos u
  have h2 : (0 : ℝ) < 1 - eps0 := by norm_num [eps0]
  simp only [pUV0, chU0, ↓reduceIte]
  exact mul_pos h1 h2

lemma gkCommonInfo_pUV0_impl : gkCommonInfo pUV0 = 0 := by
  unfold gkCommonInfo
  have hset : {h : ℝ | ∃ (f : Fin 3 → Fin 3) (g : Option (Fin 3) → Fin 3),
      AgreesAS pUV0 f g ∧ h = entropyOf pUV0 f} = {0} := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, g, hagree, rfl⟩
      have hconst : ∀ u : Fin 3, f u = g none := by
        intro u
        by_contra hne
        have hlt : ∑ uv : Fin 3 × Option (Fin 3),
            (if f uv.1 = g uv.2 then pUV0 uv else 0) <
            ∑ uv : Fin 3 × Option (Fin 3), pUV0 uv := by
          apply Finset.sum_lt_sum
          · intro uv _
            split_ifs
            · exact le_rfl
            · exact isPMF_pUV0_impl.1 uv
          · refine ⟨(u, none), Finset.mem_univ _, ?_⟩
            simp [hne, pUV0_none_pos u]
        rw [isPMF_pUV0_impl.2] at hlt
        exact (ne_of_lt hlt) hagree
      unfold entropyOf
      have hmass : ∀ k : Fin 3,
          (∑ uv : Fin 3 × Option (Fin 3), if f uv.1 = k then pUV0 uv else 0) =
          if g none = k then 1 else 0 := by
        intro k
        have heq : (∑ uv : Fin 3 × Option (Fin 3), if f uv.1 = k then pUV0 uv else 0) =
            ∑ uv : Fin 3 × Option (Fin 3), if g none = k then pUV0 uv else 0 := by
          refine Finset.sum_congr rfl fun uv _ => ?_
          rw [hconst uv.1]
        rw [heq]
        by_cases hk : g none = k
        · simp [hk, isPMF_pUV0_impl.2]
        · simp [hk]
      simp_rw [hmass]
      have h0 : ∑ k : Fin 3, Real.negMulLog (if g none = k then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs <;> simp [Real.negMulLog]
      exact h0
    · rintro rfl
      refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
      · unfold AgreesAS
        simp [isPMF_pUV0_impl.2]
      · unfold entropyOf
        have h0 : ∀ k : Fin 3,
            Real.negMulLog (∑ uv : Fin 3 × Option (Fin 3), if (0 : Fin 3) = k then pUV0 uv else 0) = 0 := by
          intro k
          by_cases hk : (0 : Fin 3) = k
          · simp [hk, isPMF_pUV0_impl.2, Real.negMulLog]
          · simp [hk, Real.negMulLog]
        exact (Finset.sum_eq_zero fun k _ => h0 k).symm
  rw [hset, csSup_singleton]

lemma witness_zero_gk_impl : IsPMF pUV0 ∧ IsPMF pXY0 ∧ gkCommonInfo pUV0 = 0 :=
  ⟨isPMF_pUV0_impl, isPMF_pXY0_impl, gkCommonInfo_pUV0_impl⟩

lemma witness_not_markovRealizable_impl : ¬ MarkovRealizable pUV0 pXY0 := by
  rintro ⟨cX, cY, hcX, hcY, hreal⟩
  have hdet : ∀ u : Fin 3, cX u false = 0 ∨ cX u false = 1 := by
    intro u
    have h0le : 0 ≤ cX u false := (hcX u).1 false
    have h1le : 0 ≤ cX u true := (hcX u).1 true
    have hsum : cX u false + cX u true = 1 := by
      have := (hcX u).2
      simpa [Fintype.sum_bool, add_comm] using this
    by_contra hsplit
    have hpos_f : 0 < cX u false := lt_of_le_of_ne h0le (fun h => hsplit (Or.inl h.symm))
    have hne1 : cX u false ≠ 1 := fun h => hsplit (Or.inr h)
    have hpos_t : 0 < cX u true := lt_of_le_of_ne h1le (fun h => hne1 (by linarith))
    have hcy_t : cY (some u) (some true) = 0 := by
      have hzero : ∑ u' : Fin 3, ∑ v : Option (Fin 3),
          pUV0 (u', v) * cX u' false * cY v (some true) = 0 := by
        rw [← hreal false (some true)]
        simp [pXY0, chX0]
      have hterm_nonneg : ∀ u' : Fin 3, ∀ v : Option (Fin 3),
          0 ≤ pUV0 (u', v) * cX u' false * cY v (some true) := fun u' v =>
        mul_nonneg (mul_nonneg (isPMF_pUV0_impl.1 (u', v)) ((hcX u').1 false)) ((hcY v).1 (some true))
      have hsum_u : ∑ v : Option (Fin 3), pUV0 (u, v) * cX u false * cY v (some true) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u' _ =>
          Finset.sum_nonneg fun v _ => hterm_nonneg u' v).mp hzero u (Finset.mem_univ u)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
        hterm_nonneg u v).mp hsum_u (some u) (Finset.mem_univ (some u))
      have hpos_pre : 0 < pUV0 (u, some u) * cX u false := mul_pos (pUV0_some_pos u) hpos_f
      exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hpos_pre)
    have hcy_f : cY (some u) (some false) = 0 := by
      have hzero : ∑ u' : Fin 3, ∑ v : Option (Fin 3),
          pUV0 (u', v) * cX u' true * cY v (some false) = 0 := by
        rw [← hreal true (some false)]
        simp [pXY0, chX0]
      have hterm_nonneg : ∀ u' : Fin 3, ∀ v : Option (Fin 3),
          0 ≤ pUV0 (u', v) * cX u' true * cY v (some false) := fun u' v =>
        mul_nonneg (mul_nonneg (isPMF_pUV0_impl.1 (u', v)) ((hcX u').1 true)) ((hcY v).1 (some false))
      have hsum_u : ∑ v : Option (Fin 3), pUV0 (u, v) * cX u true * cY v (some false) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u' _ =>
          Finset.sum_nonneg fun v _ => hterm_nonneg u' v).mp hzero u (Finset.mem_univ u)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
        hterm_nonneg u v).mp hsum_u (some u) (Finset.mem_univ (some u))
      have hpos_pre : 0 < pUV0 (u, some u) * cX u true := mul_pos (pUV0_some_pos u) hpos_t
      exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hpos_pre)
    have hcy_none : cY (some u) none = 1 := by
      have hs := (hcY (some u)).2
      rw [Fintype.sum_option, Fintype.sum_bool, hcy_t, hcy_f] at hs
      linarith
    have hynone : (1 / 16 : ℝ) = ∑ u' : Fin 3, ∑ v : Option (Fin 3), pUV0 (u', v) * cY v none := by
      have hf := hreal false none
      have ht := hreal true none
      have hlhs : pXY0 (false, none) + pXY0 (true, none) = 1 / 16 := by
        norm_num [pXY0, pX0, chX0]
      rw [← hlhs, hf, ht, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hsx : cX u' false + cX u' true = 1 := by
        have := (hcX u').2
        simpa [Fintype.sum_bool, add_comm] using this
      calc pUV0 (u', v) * cX u' false * cY v none + pUV0 (u', v) * cX u' true * cY v none
          = pUV0 (u', v) * (cX u' false + cX u' true) * cY v none := by ring
        _ = pUV0 (u', v) * cY v none := by rw [hsx, mul_one]
    have hge : pUV0 (u, some u) * cY (some u) none ≤
        ∑ u' : Fin 3, ∑ v : Option (Fin 3), pUV0 (u', v) * cY v none := by
      calc pUV0 (u, some u) * cY (some u) none
          ≤ ∑ v : Option (Fin 3), pUV0 (u, v) * cY v none :=
            Finset.single_le_sum (fun v _ => mul_nonneg (isPMF_pUV0_impl.1 (u, v)) ((hcY v).1 none))
              (Finset.mem_univ (some u))
        _ ≤ ∑ u' : Fin 3, ∑ v : Option (Fin 3), pUV0 (u', v) * cY v none :=
            Finset.single_le_sum (fun u' _ =>
              Finset.sum_nonneg fun v _ => mul_nonneg (isPMF_pUV0_impl.1 (u', v)) ((hcY v).1 none))
              (Finset.mem_univ u)
    rw [← hynone, hcy_none, mul_one] at hge
    have hpu : (1 / 8 : ℝ) * (1 - eps0) ≤ pUV0 (u, some u) := by
      simp only [pUV0, chU0, ↓reduceIte]
      have hpos : (0 : ℝ) ≤ 1 - eps0 := by norm_num [eps0]
      exact mul_le_mul_of_nonneg_right (pU0_ge u) hpos
    have : (1 / 8 : ℝ) * (1 - eps0) ≤ 1 / 16 := le_trans hpu hge
    norm_num [eps0] at this
  have hmarg : (1 / 4 : ℝ) = pU0 0 * cX 0 false + pU0 1 * cX 1 false + pU0 2 * cX 2 false := by
    have hsum_y : ∑ y : Option Bool, pXY0 (false, y) = 1 / 4 := by
      simp only [pXY0, ← Finset.mul_sum, sum_chX0, mul_one, pX0]
    rw [← hsum_y]
    calc ∑ y : Option Bool, pXY0 (false, y)
        = ∑ y : Option Bool, ∑ u : Fin 3, ∑ v : Option (Fin 3),
            pUV0 (u, v) * cX u false * cY v y := by
          refine Finset.sum_congr rfl fun y _ => hreal false y
      _ = ∑ u : Fin 3, ∑ v : Option (Fin 3),
            pUV0 (u, v) * cX u false * ∑ y : Option Bool, cY v y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ u : Fin 3, pU0 u * cX u false := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [fun v => (hcY v).2, mul_one, pUV0]
          calc ∑ v : Option (Fin 3), pU0 u * chU0 u v * cX u false
              = (pU0 u * ∑ v : Option (Fin 3), chU0 u v) * cX u false := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
            _ = pU0 u * cX u false := by rw [sum_chU0 u, mul_one]
      _ = pU0 0 * cX 0 false + pU0 1 * cX 1 false + pU0 2 * cX 2 false := by
          rw [Fin.sum_univ_three]
  rcases hdet 0 with h0 | h0 <;> rcases hdet 1 with h1 | h1 <;> rcases hdet 2 with h2 | h2 <;>
    simp only [h0, h1, h2, pU0] at hmarg <;> norm_num at hmarg

/-- Splitting `Fin (m + k) → α` into `(Fin m → α) × (Fin k → α)`. -/
private def splitFinEquiv (m k : ℕ) (α : Type*) :
    (Fin (m + k) → α) ≃ (Fin m → α) × (Fin k → α) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl α)).trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin k) α)

/-- Block concatenation preserves exact simulation. -/
private lemma exactSimulable_add {U V X Y : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    {pUV : U × V → ℝ} {pXY : X × Y → ℝ} {m k : ℕ}
    (hm : ExactSimulable pUV pXY m) (hk : ExactSimulable pUV pXY k) :
    ExactSimulable pUV pXY (m + k) := by
  rcases hm with ⟨kXm, kYm, hkXm, hkYm, heqm⟩
  rcases hk with ⟨kXk, kYk, hkXk, hkYk, heqk⟩
  let e : Fin m ⊕ Fin k ≃ Fin (m + k) := finSumFinEquiv
  let eqU := splitFinEquiv m k U
  let eqV := splitFinEquiv m k V
  let eqX := splitFinEquiv m k X
  let eqY := splitFinEquiv m k Y
  let kX : (Fin (m + k) → U) → (Fin (m + k) → X) → ℝ := fun u x =>
    kXm (eqU u).1 (eqX x).1 * kXk (eqU u).2 (eqX x).2
  let kY : (Fin (m + k) → V) → (Fin (m + k) → Y) → ℝ := fun v y =>
    kYm (eqV v).1 (eqY y).1 * kYk (eqV v).2 (eqY y).2
  refine ⟨kX, kY, ?_, ?_, ?_⟩
  · intro u
    refine ⟨fun x => mul_nonneg ((hkXm _).1 _) ((hkXk _).1 _), ?_⟩
    have := Fintype.sum_equiv eqX (fun x => kX u x)
      (fun p : (Fin m → X) × (Fin k → X) => kXm (eqU u).1 p.1 * kXk (eqU u).2 p.2)
      (fun _ => rfl)
    rw [this, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (hkXk _).2, mul_one, (hkXm _).2]
  · intro v
    refine ⟨fun y => mul_nonneg ((hkYm _).1 _) ((hkYk _).1 _), ?_⟩
    have := Fintype.sum_equiv eqY (fun y => kY v y)
      (fun p : (Fin m → Y) × (Fin k → Y) => kYm (eqV v).1 p.1 * kYk (eqV v).2 p.2)
      (fun _ => rfl)
    rw [this, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (hkYk _).2, mul_one, (hkYm _).2]
  · funext xy
    unfold inducedDist iidPair
    have hprod_xy : (∏ i : Fin (m + k), pXY (xy.1 i, xy.2 i)) =
        (∏ i : Fin m, pXY ((eqX xy.1).1 i, (eqY xy.2).1 i)) *
        (∏ j : Fin k, pXY ((eqX xy.1).2 j, (eqY xy.2).2 j)) := by
      rw [← Fintype.prod_equiv e (fun s => pXY (xy.1 (e s), xy.2 (e s)))
        (fun i => pXY (xy.1 i, xy.2 i)) (fun _ => rfl), Fintype.prod_sum_type]
      rfl
    let eqUV : ((Fin (m + k) → U) × (Fin (m + k) → V)) ≃
        ((Fin m → U) × (Fin m → V)) × ((Fin k → U) × (Fin k → V)) :=
      { toFun := fun uv => (((eqU uv.1).1, (eqV uv.2).1), ((eqU uv.1).2, (eqV uv.2).2))
        invFun := fun p => (eqU.symm (p.1.1, p.2.1), eqV.symm (p.1.2, p.2.2))
        left_inv := fun uv => by
          rcases uv with ⟨u, v⟩
          simp
        right_inv := fun p => by
          rcases p with ⟨⟨u1, v1⟩, ⟨u2, v2⟩⟩
          simp }
    have hsum_uv := Fintype.sum_equiv eqUV
      (fun uv : (Fin (m + k) → U) × (Fin (m + k) → V) =>
        (∏ i : Fin (m + k), pUV (uv.1 i, uv.2 i)) * kX uv.1 xy.1 * kY uv.2 xy.2)
      (fun p : ((Fin m → U) × (Fin m → V)) × ((Fin k → U) × (Fin k → V)) =>
        ((∏ i : Fin m, pUV (p.1.1 i, p.1.2 i)) * kXm p.1.1 (eqX xy.1).1 * kYm p.1.2 (eqY xy.2).1) *
        ((∏ j : Fin k, pUV (p.2.1 j, p.2.2 j)) * kXk p.2.1 (eqX xy.1).2 * kYk p.2.2 (eqY xy.2).2))
      (fun uv => by
        have hprod_uv : (∏ i : Fin (m + k), pUV (uv.1 i, uv.2 i)) =
            (∏ i : Fin m, pUV ((eqU uv.1).1 i, (eqV uv.2).1 i)) *
            (∏ j : Fin k, pUV ((eqU uv.1).2 j, (eqV uv.2).2 j)) := by
          rw [← Fintype.prod_equiv e (fun s => pUV (uv.1 (e s), uv.2 (e s)))
            (fun i => pUV (uv.1 i, uv.2 i)) (fun _ => rfl), Fintype.prod_sum_type]
          rfl
        change (∏ i : Fin (m + k), pUV (uv.1 i, uv.2 i)) *
            (kXm (eqU uv.1).1 (eqX xy.1).1 * kXk (eqU uv.1).2 (eqX xy.1).2) *
            (kYm (eqV uv.2).1 (eqY xy.2).1 * kYk (eqV uv.2).2 (eqY xy.2).2) =
            ((∏ i : Fin m, pUV ((eqU uv.1).1 i, (eqV uv.2).1 i)) *
              kXm (eqU uv.1).1 (eqX xy.1).1 * kYm (eqV uv.2).1 (eqY xy.2).1) *
            ((∏ j : Fin k, pUV ((eqU uv.1).2 j, (eqV uv.2).2 j)) *
              kXk (eqU uv.1).2 (eqX xy.1).2 * kYk (eqV uv.2).2 (eqY xy.2).2)
        rw [hprod_uv]
        ring)
    rw [hsum_uv, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have h1 : (∑ p2 : (Fin k → U) × (Fin k → V),
        (∏ j : Fin k, pUV (p2.1 j, p2.2 j)) * kXk p2.1 (eqX xy.1).2 * kYk p2.2 (eqY xy.2).2) =
        ∏ j : Fin k, pXY ((eqX xy.1).2 j, (eqY xy.2).2 j) :=
      congr_fun heqk ((eqX xy.1).2, (eqY xy.2).2)
    have h2 : (∑ p1 : (Fin m → U) × (Fin m → V),
        (∏ i : Fin m, pUV (p1.1 i, p1.2 i)) * kXm p1.1 (eqX xy.1).1 * kYm p1.2 (eqY xy.2).1) =
        ∏ i : Fin m, pXY ((eqX xy.1).1 i, (eqY xy.2).1 i) :=
      congr_fun heqm ((eqX xy.1).1, (eqY xy.2).1)
    rw [h1, ← Finset.sum_mul, h2, hprod_xy]

/-- Unified exact simulation from any deterministic partition of `pU0^{⊗n}` into `pX0^{⊗n}`
when `1 - (1 - eps0)^n ≤ (1/16)^n`. -/
private lemma exactSimulable_of_partition (n : ℕ) (fn : (Fin n → Fin 3) → (Fin n → Bool))
    (hpart : ∀ x : Fin n → Bool,
      (∑ u : Fin n → Fin 3, if fn u = x then ∏ i, pU0 (u i) else 0) = ∏ i, pX0 (x i))
    (heps : 1 - (1 - eps0) ^ n ≤ (1 / 16 : ℝ) ^ n) :
    ExactSimulable pUV0 pXY0 n := by
  let qE : ℝ := (1 - eps0) ^ n
  let pE : ℝ := 1 - qE
  have hqE_pos : 0 < qE := pow_pos (by norm_num [eps0]) n
  let chX_n (x : Fin n → Bool) (y : Fin n → Option Bool) : ℝ :=
    ∏ i : Fin n, chX0 (x i) (y i)
  have hchX_nonneg : ∀ x y, 0 ≤ chX_n x y := fun x y =>
    Finset.prod_nonneg fun i _ => chX0_nonneg (x i) (y i)
  have hchX_sum : ∀ x, ∑ y : Fin n → Option Bool, chX_n x y = 1 := by
    intro x
    have := (Fintype.prod_sum (fun (i : Fin n) (yi : Option Bool) => chX0 (x i) yi)).symm
    change ∑ y : Fin n → Option Bool, ∏ i : Fin n, chX0 (x i) (y i) = 1
    rw [this]
    simp_rw [sum_chX0]
    simp
  have hchX_none : ∀ x, chX_n x (fun _ => none) = (1 / 16 : ℝ) ^ n := by
    intro x
    simp [chX_n, chX0]
  let kX : (Fin n → Fin 3) → (Fin n → Bool) → ℝ := fun u x => if fn u = x then 1 else 0
  let kY : (Fin n → Option (Fin 3)) → (Fin n → Option Bool) → ℝ := fun v y =>
    if h : ∃ u : Fin n → Fin 3, v = fun i => some (u i) then
      let u := Classical.choose h
      if y = (fun _ => none) then (chX_n (fn u) y - pE) / qE
      else chX_n (fn u) y / qE
    else
      if y = (fun _ => none) then 1 else 0
  have hkY_some : ∀ (u : Fin n → Fin 3) (y : Fin n → Option Bool),
      kY (fun i => some (u i)) y =
        if y = (fun _ => none) then (chX_n (fn u) y - pE) / qE else chX_n (fn u) y / qE := by
    intro u y
    have hex : ∃ u' : Fin n → Fin 3, (fun i => some (u i)) = fun i => some (u' i) := ⟨u, rfl⟩
    have hch : Classical.choose hex = u := by
      funext i
      exact (Option.some.inj (congr_fun (Classical.choose_spec hex) i)).symm
    simp only [kY, dite_eq_left hex, hch]
  have hkY_not_some : ∀ (v : Fin n → Option (Fin 3)) (y : Fin n → Option Bool),
      (¬ ∃ u : Fin n → Fin 3, v = fun i => some (u i)) →
      kY v y = if y = (fun _ => none) then 1 else 0 := by
    intro v y hnot
    simp only [kY, dite_eq_right hnot]
  refine ⟨kX, kY, ?_, ?_, ?_⟩
  · intro u
    refine ⟨fun x => by dsimp only [kX]; split_ifs <;> norm_num, ?_⟩
    simp [kX]
  · intro v
    by_cases h : ∃ u : Fin n → Fin 3, v = fun i => some (u i)
    · rcases h with ⟨u, rfl⟩
      refine ⟨fun y => ?_, ?_⟩
      · rw [hkY_some]
        split_ifs with hy
        · rw [hy, hchX_none]
          exact div_nonneg (sub_nonneg.mpr heps) (le_of_lt hqE_pos)
        · exact div_nonneg (hchX_nonneg _ _) (le_of_lt hqE_pos)
      · simp_rw [hkY_some]
        have hsplit : (∑ y : Fin n → Option Bool,
            if y = (fun _ => none) then (chX_n (fn u) y - pE) / qE else chX_n (fn u) y / qE) =
            (∑ y : Fin n → Option Bool, chX_n (fn u) y / qE) - pE / qE := by
          have hsub : ∀ y : Fin n → Option Bool,
              (if y = (fun _ => none) then (chX_n (fn u) y - pE) / qE else chX_n (fn u) y / qE) =
              chX_n (fn u) y / qE - (if y = (fun _ => none) then pE / qE else 0) := by
            intro y
            split_ifs <;> ring
          simp_rw [hsub]
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp
        rw [hsplit]
        have hsd : (∑ y : Fin n → Option Bool, chX_n (fn u) y / qE) =
            (∑ y : Fin n → Option Bool, chX_n (fn u) y) / qE := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        rw [hsd, hchX_sum, ← sub_div]
        have : 1 - pE = qE := by dsimp only [pE]; ring
        rw [this, div_self (ne_of_gt hqE_pos)]
    · refine ⟨fun y => by rw [hkY_not_some v y h]; split_ifs <;> norm_num, ?_⟩
      simp_rw [hkY_not_some v _ h]
      simp
  · funext ⟨x, y⟩
    unfold inducedDist iidPair
    rw [Fintype.sum_prod_type]
    have hinner : ∀ u : Fin n → Fin 3,
        (∑ v : Fin n → Option (Fin 3),
          (∏ i : Fin n, pUV0 (u i, v i)) * kX u x * kY v y) =
        (if fn u = x then ∏ i : Fin n, pU0 (u i) else 0) * chX_n x y := by
      intro u
      by_cases hfx : fn u = x
      · simp only [kX, hfx, ↓reduceIte, mul_one]
        let v_all : Fin n → Option (Fin 3) := fun i => some (u i)
        have hsum_all_v : (∑ v : Fin n → Option (Fin 3), ∏ i : Fin n, pUV0 (u i, v i)) =
            ∏ i : Fin n, pU0 (u i) := by
          have := (Fintype.prod_sum (fun (i : Fin n) (vi : Option (Fin 3)) => pUV0 (u i, vi))).symm
          rw [this]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [pUV0, ← Finset.mul_sum, sum_chU0, mul_one]
        have hv_all_val : (∏ i : Fin n, pUV0 (u i, v_all i)) = (∏ i : Fin n, pU0 (u i)) * qE := by
          simp only [pUV0, v_all, chU0, ↓reduceIte, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, qE]
        have hother : ∀ v : Fin n → Option (Fin 3), v ≠ v_all →
            (∏ i : Fin n, pUV0 (u i, v i)) * kY v y =
            (∏ i : Fin n, pUV0 (u i, v i)) * (if y = (fun _ => none) then 1 else 0) := by
          intro v hvne
          by_cases hs : ∃ u' : Fin n → Fin 3, v = fun i => some (u' i)
          · rcases hs with ⟨u', rfl⟩
            have hune : u' ≠ u := fun h => hvne (by subst h; rfl)
            have hex : ∃ i : Fin n, u i ≠ u' i := by
              by_contra hall
              push Not at hall
              exact hune (funext fun i => (hall i).symm)
            rcases hex with ⟨i0, hi0⟩
            have hzero : ∏ i : Fin n, pUV0 (u i, some (u' i)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [pUV0, chU0, hi0])
            simp [hzero]
          · rw [hkY_not_some v y hs]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v_all)]
        have herase : (∑ v ∈ Finset.univ.erase v_all, (∏ i : Fin n, pUV0 (u i, v i)) * kY v y) =
            (∑ v ∈ Finset.univ.erase v_all, ∏ i : Fin n, pUV0 (u i, v i)) *
              (if y = (fun _ => none) then 1 else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v hv => hother v (Finset.ne_of_mem_erase hv)
        rw [herase]
        have hsum_erase : (∑ v ∈ Finset.univ.erase v_all, ∏ i : Fin n, pUV0 (u i, v i)) =
            (∏ i : Fin n, pU0 (u i)) * pE := by
          have := Finset.add_sum_erase Finset.univ (fun v => ∏ i : Fin n, pUV0 (u i, v i))
            (Finset.mem_univ v_all)
          rw [hsum_all_v, hv_all_val] at this
          dsimp only [pE]
          linarith
        rw [hsum_erase, hv_all_val, hkY_some u y, hfx]
        split_ifs with hy
        · field_simp [ne_of_gt hqE_pos]
          ring
        · field_simp [ne_of_gt hqE_pos]
          ring
      · simp [kX, hfx]
    simp_rw [hinner]
    rw [← Finset.sum_mul, hpart x]
    simp only [chX_n, pXY0, Finset.prod_mul_distrib]

private def wU0 : Fin 3 → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 4

private def wX0 : Bool → ℕ
  | false => 1
  | true => 3

private lemma pU0_eq_div (u : Fin 3) : pU0 u = (wU0 u : ℝ) / 8 := by
  fin_cases u <;> norm_num [pU0, wU0]

private lemma pX0_eq_div (x : Bool) : pX0 x = (wX0 x : ℝ) / 4 := by
  cases x <;> norm_num [pX0, wX0]

private def part2Pair (a b : Fin 3) : Bool × Bool :=
  match a, b with
  | 0, 2 => (false, false)
  | 1, 2 => (false, true)
  | 2, 1 => (true, false)
  | _, _ => (true, true)

private def part2 (u : Fin 2 → Fin 3) : Fin 2 → Bool :=
  fun i => match i with
  | ⟨0, _⟩ => (part2Pair (u 0) (u 1)).1
  | ⟨1, _⟩ => (part2Pair (u 0) (u 1)).2

private lemma part2_eq_iff (u : Fin 2 → Fin 3) (x : Fin 2 → Bool) :
    part2 u = x ↔ part2Pair (u 0) (u 1) = (x 0, x 1) := by
  constructor
  · intro h
    ext
    · exact congr_fun h 0
    · exact congr_fun h 1
  · intro h
    funext i
    fin_cases i
    · exact congr_arg Prod.fst h
    · exact congr_arg Prod.snd h

private lemma part2_nat_weights (x0 x1 : Bool) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      if part2Pair a b = (x0, x1) then wU0 a * wU0 b else 0) =
    4 * wX0 x0 * wX0 x1 := by
  revert x0 x1
  decide

private lemma exactSimulable_two : ExactSimulable pUV0 pXY0 2 := by
  apply exactSimulable_of_partition 2 part2
  · intro x
    let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
      { toFun := fun u => (u 0, u 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun u => by funext i; fin_cases i <;> rfl
        right_inv := fun p => by cases p; rfl }
    have hsum : (∑ u : Fin 2 → Fin 3, if part2 u = x then ∏ i : Fin 2, pU0 (u i) else 0) =
        ∑ p : Fin 3 × Fin 3,
          if part2Pair p.1 p.2 = (x 0, x 1) then pU0 p.1 * pU0 p.2 else 0 := by
      refine Fintype.sum_equiv e _ _ fun u => ?_
      simp [e, part2_eq_iff, Fin.prod_univ_two]
    rw [hsum, Fintype.sum_prod_type]
    have hnat : ((∑ a : Fin 3, ∑ b : Fin 3,
        if part2Pair a b = (x 0, x 1) then wU0 a * wU0 b else 0 : ℕ) : ℝ) =
        ((4 * wX0 (x 0) * wX0 (x 1) : ℕ) : ℝ) := by
      exact_mod_cast part2_nat_weights (x 0) (x 1)
    have hlhs : (∑ a : Fin 3, ∑ b : Fin 3,
        if part2Pair a b = (x 0, x 1) then pU0 a * pU0 b else 0) =
        ((∑ a : Fin 3, ∑ b : Fin 3,
          if part2Pair a b = (x 0, x 1) then wU0 a * wU0 b else 0 : ℕ) : ℝ) / 64 := by
      push_cast
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · simp [pU0_eq_div]; ring
      · simp
    rw [hlhs, hnat, Fin.prod_univ_two, pX0_eq_div, pX0_eq_div]
    push_cast
    ring
  · norm_num [eps0]

private def part3Trip (a b c : Fin 3) : Bool × Bool × Bool :=
  match a, b, c with
  | 0, 0, 2 => (false, false, false)
  | 0, 2, 0 => (false, false, false)
  | 0, 1, 2 => (false, false, true)
  | 0, 2, 1 => (false, false, true)
  | 1, 0, 2 => (false, true, false)
  | 1, 2, 0 => (false, true, false)
  | 2, 0, 1 => (true, false, false)
  | 2, 1, 0 => (true, false, false)
  | 1, 1, 2 => (false, true, true)
  | 1, 2, 1 => (false, true, true)
  | 2, 1, 1 => (true, false, true)
  | 1, 1, 1 => (true, false, true)
  | 0, 1, 1 => (true, false, true)
  | 1, 2, 2 => (true, true, false)
  | 0, 2, 2 => (true, true, false)
  | 2, 0, 0 => (true, true, false)
  | 0, 0, 1 => (true, true, false)
  | 0, 0, 0 => (true, true, false)
  | _, _, _ => (true, true, true)

private def part3 (u : Fin 3 → Fin 3) : Fin 3 → Bool :=
  fun i => match i with
  | ⟨0, _⟩ => (part3Trip (u 0) (u 1) (u 2)).1
  | ⟨1, _⟩ => (part3Trip (u 0) (u 1) (u 2)).2.1
  | ⟨2, _⟩ => (part3Trip (u 0) (u 1) (u 2)).2.2

private lemma part3_eq_iff (u : Fin 3 → Fin 3) (x : Fin 3 → Bool) :
    part3 u = x ↔ part3Trip (u 0) (u 1) (u 2) = (x 0, x 1, x 2) := by
  constructor
  · intro h
    refine Prod.ext (congr_fun h 0) (Prod.ext (congr_fun h 1) (congr_fun h 2))
  · intro h
    funext i
    fin_cases i
    · exact congr_arg Prod.fst h
    · exact congr_arg (fun p => p.2.1) h
    · exact congr_arg (fun p => p.2.2) h

private lemma part3_nat_weights (x0 x1 x2 : Bool) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      if part3Trip a b c = (x0, x1, x2) then wU0 a * wU0 b * wU0 c else 0) =
    8 * wX0 x0 * wX0 x1 * wX0 x2 := by
  revert x0 x1 x2
  decide

private lemma exactSimulable_three : ExactSimulable pUV0 pXY0 3 := by
  apply exactSimulable_of_partition 3 part3
  · intro x
    let e : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
      { toFun := fun u => (u 0, (u 1, u 2))
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun u => by funext i; fin_cases i <;> rfl
        right_inv := fun p => by rcases p with ⟨a, b, c⟩; rfl }
    have hsum : (∑ u : Fin 3 → Fin 3, if part3 u = x then ∏ i : Fin 3, pU0 (u i) else 0) =
        ∑ p : Fin 3 × Fin 3 × Fin 3,
          if part3Trip p.1 p.2.1 p.2.2 = (x 0, x 1, x 2) then
            pU0 p.1 * pU0 p.2.1 * pU0 p.2.2 else 0 := by
      refine Fintype.sum_equiv e _ _ fun u => ?_
      simp [e, part3_eq_iff, Fin.prod_univ_three]
    rw [hsum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hnat : ((∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        if part3Trip a b c = (x 0, x 1, x 2) then wU0 a * wU0 b * wU0 c else 0 : ℕ) : ℝ) =
        ((8 * wX0 (x 0) * wX0 (x 1) * wX0 (x 2) : ℕ) : ℝ) := by
      exact_mod_cast part3_nat_weights (x 0) (x 1) (x 2)
    have hlhs : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        if part3Trip a b c = (x 0, x 1, x 2) then pU0 a * pU0 b * pU0 c else 0) =
        ((∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          if part3Trip a b c = (x 0, x 1, x 2) then wU0 a * wU0 b * wU0 c else 0 : ℕ) : ℝ) / 512 := by
      push_cast
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      split_ifs
      · simp [pU0_eq_div]; ring
      · simp
    rw [hlhs, hnat, Fin.prod_univ_three, pX0_eq_div, pX0_eq_div, pX0_eq_div]
    push_cast
    ring
  · norm_num [eps0]

lemma witness_exactSimulable_impl (n : ℕ) (hn : 2 ≤ n) : ExactSimulable pUV0 pXY0 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => omega
    | 2 => exact exactSimulable_two
    | 3 => exact exactSimulable_three
    | k + 4 =>
      have hk : ExactSimulable pUV0 pXY0 (k + 2) := ih (k + 2) (by omega) (by omega)
      have heq : k + 4 = (k + 2) + 2 := by omega
      rw [heq]
      exact exactSimulable_add hk exactSimulable_two

private lemma exactSimulable_imp_nEpsSimulable {U V X Y : Type*}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    {pUV : U × V → ℝ} {pXY : X × Y → ℝ} {n : ℕ} {ε : ℝ}
    (hEx : ExactSimulable pUV pXY n) (hε : 0 ≤ ε) :
    NEpsSimulable pUV pXY n ε := by
  rcases hEx with ⟨kX, kY, hkX, hkY, heq⟩
  refine ⟨kX, kY, hkX, hkY, ?_⟩
  rw [heq]
  refine ⟨fun _ h => h, ?_⟩
  have hzero : ∑ xy : (Fin n → X) × (Fin n → Y),
      iidPair pXY n xy * Real.log (iidPair pXY n xy / iidPair pXY n xy) = 0 := by
    refine Finset.sum_eq_zero fun xy _ => ?_
    by_cases h : iidPair pXY n xy = 0
    · simp [h]
    · simp [div_self h]
  rw [hzero]
  exact hε

lemma witness_simulable_impl : Simulable pUV0 pXY0 := by
  intro ε hε
  exact ⟨2, fun n hn => exactSimulable_imp_nEpsSimulable (witness_exactSimulable_impl n hn) (le_of_lt hε)⟩

end ConcreteWitness

section AnalogDirection

lemma markovRealizable_imp_exactSimulable {U V X Y : Type*}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    (pUV : U × V → ℝ) (pXY : X × Y → ℝ)
    (h : MarkovRealizable pUV pXY) (n : ℕ) :
    ExactSimulable pUV pXY n := by
  rcases h with ⟨cX, cY, hcX, hcY, hreal⟩
  let kX : (Fin n → U) → (Fin n → X) → ℝ := fun u x => ∏ i : Fin n, cX (u i) (x i)
  let kY : (Fin n → V) → (Fin n → Y) → ℝ := fun v y => ∏ i : Fin n, cY (v i) (y i)
  refine ⟨kX, kY, ?_, ?_, ?_⟩
  · intro u
    refine ⟨fun x => Finset.prod_nonneg fun i _ => (hcX (u i)).1 (x i), ?_⟩
    have := (Fintype.prod_sum (fun (i : Fin n) (xi : X) => cX (u i) xi)).symm
    change ∑ x : Fin n → X, ∏ i : Fin n, cX (u i) (x i) = 1
    rw [this]
    simp_rw [fun i => (hcX (u i)).2]
    simp
  · intro v
    refine ⟨fun y => Finset.prod_nonneg fun i _ => (hcY (v i)).1 (y i), ?_⟩
    have := (Fintype.prod_sum (fun (i : Fin n) (yi : Y) => cY (v i) yi)).symm
    change ∑ y : Fin n → Y, ∏ i : Fin n, cY (v i) (y i) = 1
    rw [this]
    simp_rw [fun i => (hcY (v i)).2]
    simp
  · funext ⟨x, y⟩
    unfold inducedDist iidPair
    let e : ((Fin n → U) × (Fin n → V)) ≃ (Fin n → U × V) :=
      { toFun := fun uv i => (uv.1 i, uv.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hsum := Fintype.sum_equiv e
      (fun uv : (Fin n → U) × (Fin n → V) =>
        (∏ i : Fin n, pUV (uv.1 i, uv.2 i)) * kX uv.1 x * kY uv.2 y)
      (fun f : Fin n → U × V =>
        ∏ i : Fin n, (pUV (f i) * cX (f i).1 (x i) * cY (f i).2 (y i)))
      (fun uv => by
        simp only [kX, kY, e, Equiv.coe_fn_mk, Finset.prod_mul_distrib])
    rw [hsum]
    have hps := (Fintype.prod_sum (fun (i : Fin n) (uv : U × V) =>
      pUV uv * cX uv.1 (x i) * cY uv.2 (y i))).symm
    rw [hps]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    exact (hreal (x i) (y i)).symm

lemma markovRealizable_imp_simulable_impl {U V X Y : Type*}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    (pUV : U × V → ℝ) (pXY : X × Y → ℝ)
    (h : MarkovRealizable pUV pXY) :
    Simulable pUV pXY := by
  intro ε hε
  exact ⟨0, fun n _ => exactSimulable_imp_nEpsSimulable
    (markovRealizable_imp_exactSimulable pUV pXY h n) (le_of_lt hε)⟩

end AnalogDirection

section UniverseTransport

private lemma isPMF_ulift.{u_1, u_2} {α β : Type} [Fintype α] [Fintype β]
    {p : α × β → ℝ} (hp : IsPMF p) :
    IsPMF (fun ab : ULift.{u_1} α × ULift.{u_2} β => p (ab.1.down, ab.2.down)) := by
  refine ⟨fun ab => hp.1 (ab.1.down, ab.2.down), ?_⟩
  let e : ULift.{u_1} α × ULift.{u_2} β ≃ α × β := Equiv.prodCongr Equiv.ulift Equiv.ulift
  have hsum := Fintype.sum_equiv e (fun ab : ULift.{u_1} α × ULift.{u_2} β => p (ab.1.down, ab.2.down)) p
    (fun _ => rfl)
  rw [hsum, hp.2]

private lemma gkCommonInfo_ulift.{u_1, u_2} {U V : Type} [Fintype U] [Fintype V] [DecidableEq U]
    {pUV : U × V → ℝ} (hGK : gkCommonInfo pUV = 0) :
    gkCommonInfo (fun uv : ULift.{u_1} U × ULift.{u_2} V => pUV (uv.1.down, uv.2.down)) = 0 := by
  unfold gkCommonInfo at hGK ⊢
  let p' : ULift.{u_1} U × ULift.{u_2} V → ℝ := fun uv => pUV (uv.1.down, uv.2.down)
  let e : ULift.{u_1} U × ULift.{u_2} V ≃ U × V := Equiv.prodCongr Equiv.ulift Equiv.ulift
  have hsets :
      {h : ℝ | ∃ (f : ULift.{u_1} U → ULift.{u_1} U) (g : ULift.{u_2} V → ULift.{u_1} U),
        AgreesAS p' f g ∧ h = entropyOf p' f} =
      {h : ℝ | ∃ (f : U → U) (g : V → U), AgreesAS pUV f g ∧ h = entropyOf pUV f} := by
    ext h
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, g, hagree, rfl⟩
      refine ⟨fun u => (f (ULift.up u)).down, fun v => (g (ULift.up v)).down, ?_, ?_⟩
      · unfold AgreesAS at hagree ⊢
        rw [← hagree]
        exact (Fintype.sum_equiv e _ _ fun uv => by
          rcases uv with ⟨⟨u⟩, ⟨v⟩⟩
          simp [e, p', ULift.down_inj]).symm
      · unfold entropyOf
        exact Fintype.sum_equiv Equiv.ulift _ _ fun k => by
          congr 1
          exact Fintype.sum_equiv e _ _ fun uv => by
            rcases uv with ⟨⟨u⟩, ⟨v⟩⟩
            rcases k with ⟨k0⟩
            have hiff : (f { down := u } = { down := k0 }) ↔ ((f { down := u }).down = k0) := by
              cases f { down := u }; simp
            simp [e, p', hiff]
    · rintro ⟨f, g, hagree, rfl⟩
      refine ⟨fun u => ULift.up (f u.down), fun v => ULift.up (g v.down), ?_, ?_⟩
      · unfold AgreesAS at hagree ⊢
        rw [← hagree]
        exact Fintype.sum_equiv e _ _ fun uv => by
          rcases uv with ⟨⟨u⟩, ⟨v⟩⟩
          simp [e, p']
      · unfold entropyOf
        exact (Fintype.sum_equiv Equiv.ulift _ _ fun k => by
          congr 1
          exact Fintype.sum_equiv e _ _ fun uv => by
            rcases uv with ⟨⟨u⟩, ⟨v⟩⟩
            rcases k with ⟨k0⟩
            simp [e, p']).symm
  rw [hsets, hGK]

private lemma markovRealizable_of_ulift.{u_1, u_2, u_3, u_4} {U V X Y : Type}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    {pUV : U × V → ℝ} {pXY : X × Y → ℝ}
    (h : MarkovRealizable
      (fun uv : ULift.{u_1} U × ULift.{u_2} V => pUV (uv.1.down, uv.2.down))
      (fun xy : ULift.{u_3} X × ULift.{u_4} Y => pXY (xy.1.down, xy.2.down))) :
    MarkovRealizable pUV pXY := by
  rcases h with ⟨cX, cY, hcX, hcY, hreal⟩
  refine ⟨fun u x => cX (ULift.up u) (ULift.up x), fun v y => cY (ULift.up v) (ULift.up y),
    ?_, ?_, ?_⟩
  · intro u
    refine ⟨fun x => (hcX (ULift.up u)).1 (ULift.up x), ?_⟩
    rw [← (hcX (ULift.up u)).2]
    exact (Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl).symm
  · intro v
    refine ⟨fun y => (hcY (ULift.up v)).1 (ULift.up y), ?_⟩
    rw [← (hcY (ULift.up v)).2]
    exact (Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl).symm
  · intro x y
    have hxy := hreal (ULift.up x) (ULift.up y)
    dsimp only at hxy
    rw [hxy]
    refine Fintype.sum_equiv Equiv.ulift _ _ fun u => ?_
    exact Fintype.sum_equiv Equiv.ulift _ _ fun v => rfl

private lemma simulable_ulift.{u_1, u_2, u_3, u_4} {U V X Y : Type}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y]
    {pUV : U × V → ℝ} {pXY : X × Y → ℝ} (hS : Simulable pUV pXY) :
    Simulable
      (fun uv : ULift.{u_1} U × ULift.{u_2} V => pUV (uv.1.down, uv.2.down))
      (fun xy : ULift.{u_3} X × ULift.{u_4} Y => pXY (xy.1.down, xy.2.down)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hS ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨kX, kY, hkX, hkY, hKL⟩ := hN n hn
  let eU : (Fin n → ULift.{u_1} U) ≃ (Fin n → U) := Equiv.arrowCongr (Equiv.refl _) Equiv.ulift
  let eV : (Fin n → ULift.{u_2} V) ≃ (Fin n → V) := Equiv.arrowCongr (Equiv.refl _) Equiv.ulift
  let eX : (Fin n → ULift.{u_3} X) ≃ (Fin n → X) := Equiv.arrowCongr (Equiv.refl _) Equiv.ulift
  let eY : (Fin n → ULift.{u_4} Y) ≃ (Fin n → Y) := Equiv.arrowCongr (Equiv.refl _) Equiv.ulift
  let kX' : (Fin n → ULift.{u_1} U) → (Fin n → ULift.{u_3} X) → ℝ := fun u x => kX (eU u) (eX x)
  let kY' : (Fin n → ULift.{u_2} V) → (Fin n → ULift.{u_4} Y) → ℝ := fun v y => kY (eV v) (eY y)
  refine ⟨kX', kY', ?_, ?_, ?_⟩
  · intro u
    refine ⟨fun x => (hkX (eU u)).1 (eX x), ?_⟩
    rw [Fintype.sum_equiv eX _ _ (fun _ => rfl), (hkX (eU u)).2]
  · intro v
    refine ⟨fun y => (hkY (eV v)).1 (eY y), ?_⟩
    rw [Fintype.sum_equiv eY _ _ (fun _ => rfl), (hkY (eV v)).2]
  · have hind : ∀ xy, inducedDist (fun uv : ULift.{u_1} U × ULift.{u_2} V => pUV (uv.1.down, uv.2.down))
        n kX' kY' xy = inducedDist pUV n kX kY (eX xy.1, eY xy.2) := by
      intro xy
      unfold inducedDist
      exact Fintype.sum_equiv (Equiv.prodCongr eU eV) _ _ fun _ => rfl
    have hiid : ∀ xy, iidPair (fun xy : ULift.{u_3} X × ULift.{u_4} Y => pXY (xy.1.down, xy.2.down))
        n xy = iidPair pXY n (eX xy.1, eY xy.2) := fun _ => rfl
    refine ⟨fun xy h0 => ?_, ?_⟩
    · rw [hind xy]
      exact hKL.1 (eX xy.1, eY xy.2) h0
    · have hsum := Fintype.sum_equiv (Equiv.prodCongr eX eY)
        (fun xy => inducedDist (fun uv : ULift.{u_1} U × ULift.{u_2} V => pUV (uv.1.down, uv.2.down))
          n kX' kY' xy * Real.log (inducedDist (fun uv : ULift.{u_1} U × ULift.{u_2} V =>
            pUV (uv.1.down, uv.2.down)) n kX' kY' xy /
            iidPair (fun xy : ULift.{u_3} X × ULift.{u_4} Y => pXY (xy.1.down, xy.2.down)) n xy))
        (fun xy => inducedDist pUV n kX kY xy *
          Real.log (inducedDist pUV n kX kY xy / iidPair pXY n xy))
        (fun xy => by rw [hind xy, hiid xy]; rfl)
      rw [hsum]
      exact hKL.2

lemma not_conjecture_1_impl.{u_1, u_2, u_3, u_4} :
    ¬ (∀ {U : Type u_1} {V : Type u_2} {X : Type u_3} {Y : Type u_4}
      [Fintype U] [Fintype V] [Fintype X] [Fintype Y] [DecidableEq U]
      (pUV : U × V → ℝ) (pXY : X × Y → ℝ),
      IsPMF pUV → IsPMF pXY → gkCommonInfo pUV = 0 →
      (Simulable pUV pXY ↔ MarkovRealizable pUV pXY)) := by
  intro hconj
  have hiff := hconj
    (fun uv : ULift.{u_1} (Fin 3) × ULift.{u_2} (Option (Fin 3)) => pUV0 (uv.1.down, uv.2.down))
    (fun xy : ULift.{u_3} Bool × ULift.{u_4} (Option Bool) => pXY0 (xy.1.down, xy.2.down))
    (isPMF_ulift.{u_1, u_2} isPMF_pUV0_impl)
    (isPMF_ulift.{u_3, u_4} isPMF_pXY0_impl)
    (gkCommonInfo_ulift.{u_1, u_2} gkCommonInfo_pUV0_impl)
  have hmark : MarkovRealizable
      (fun uv : ULift.{u_1} (Fin 3) × ULift.{u_2} (Option (Fin 3)) => pUV0 (uv.1.down, uv.2.down))
      (fun xy : ULift.{u_3} Bool × ULift.{u_4} (Option Bool) => pXY0 (xy.1.down, xy.2.down)) :=
    hiff.mp (simulable_ulift.{u_1, u_2, u_3, u_4} witness_simulable_impl)
  exact witness_not_markovRealizable_impl (markovRealizable_of_ulift.{u_1, u_2, u_3, u_4} hmark)

end UniverseTransport

end DistributedSourceSimulation
