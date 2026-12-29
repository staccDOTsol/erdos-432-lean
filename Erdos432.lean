/-
Erdos Problem #432 (exact parity dichotomy, universal modulus avoidance, and
the sharp counting upper bound |(A + B) ∩ [1, n]| <= pi(n)):
Standalone zero-Mathlib Lean 4.37.1 proof.

Context (`google-deepmind/formal-conjectures`, `ErdosProblems/432.lean`):
Let `A, B subseteq Nat` be two infinite sets such that all elements of `A + B`
are pairwise relatively prime. How dense can `A + B` be, measured by
`sumsetCounting A B n = |(A + B) ∩ {1, ..., n}|`?

Main theorems (zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`):
1. `erdos432_mod_avoidance`:
   For ALL `A, B : Nat -> Prop` with `A + B` pairwise coprime, ALL `m >= 2`,
   ALL `a1, a2` in `A` with `a1 != a2` and `a1 % m = a2 % m`, and ALL `b` in `B`:
     `(a1 + b) % m != 0`.
   (And symmetrically for `b1, b2` in `B` and `a` in `A`.)

2. `erdos432_parity_dichotomy`:
   For ALL infinite `A, B : Nat -> Prop` with `A + B` pairwise coprime:
     `((forall a, A a -> a % 2 = 0) /\ (forall b, B b -> b % 2 = 1))
      \/
      ((forall a, A a -> a % 2 = 1) /\ (forall b, B b -> b % 2 = 0))`.

3. `erdos432_sumset_all_odd`:
   Every element `x` of `A + B` is odd (`x % 2 = 1`): in particular `0` is never
   in `A + B`, and `2` never divides any element of `A + B`.

4. `erdos432_counting_le_primeCount`:
   For ALL `n >= 2` and ANY duplicate-free list `L` of elements of `A + B`
   with all `x in L` satisfying `x <= n`:
     `L.length <= primeCount n`
   (since every `x >= 2` has a distinct prime factor `p` with `3 <= p <= n`,
   and at most one element of `L` equals `1`, yielding `1 + (pi(n) - 1) = pi(n)`).

Author: @staccoverflow
-/

import Init

namespace Erdos432

/-- Primality predicate (standalone, zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Computable primality test (standalone, zero Mathlib). -/
def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else (List.range n).all fun d =>
    if d < 2 then true else decide (n % d ≠ 0)

theorem isPrimeBool_eq_true_iff (n : Nat) : isPrimeBool n = true ↔ IsPrime n := by
  dsimp only [isPrimeBool, IsPrime]
  constructor
  · intro h
    by_cases hlt : n < 2
    · rw [ite_eq_left hlt] at h; cases h
    · rw [ite_eq_right hlt] at h
      refine ⟨by omega, fun d hd => ?_⟩
      have hd_pos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | hp
        · obtain ⟨c, hc⟩ := hd; simp at hc; omega
        · exact hp
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
      by_cases h1 : d = 1
      · exact Or.inl h1
      · by_cases hn : d = n
        · exact Or.inr hn
        · exfalso
          have hmem : d ∈ List.range n := List.mem_range.mpr (by omega)
          have hcheck := List.all_eq_true.mp h d hmem
          have hge2 : ¬ d < 2 := by omega
          rw [ite_eq_right hge2] at hcheck
          have hne : n % d ≠ 0 := of_decide_eq_true hcheck
          exact hne (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨hn2, hdiv⟩
    rw [ite_eq_right (by omega : ¬ n < 2)]
    apply List.all_eq_true.mpr
    intro d hd
    have hlt : d < n := List.mem_range.mp hd
    by_cases h2 : d < 2
    · exact ite_eq_left h2
    · rw [ite_eq_right h2]
      apply decide_eq_true
      intro hmod
      have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hdiv d hdn with rfl | rfl <;> omega

/-- Number of primes `p` with `p <= n`. -/
def primeCount (n : Nat) : Nat :=
  ((List.range (n + 1)).filter isPrimeBool).length

/-- Predicate stating that `S : Nat -> Prop` is infinite (unbounded). -/
def IsInfinite (S : Nat -> Prop) : Prop :=
  ∀ N : Nat, ∃ x : Nat, N < x ∧ S x

/-- Sumset predicate `x in A + B`. -/
def InSum (A B : Nat → Prop) (x : Nat) : Prop :=
  ∃ a b : Nat, A a ∧ B b ∧ x = a + b

/-- Pairwise coprimality of `A + B`. -/
def PairwiseCoprimeSum (A B : Nat → Prop) : Prop :=
  ∀ x y : Nat, InSum A B x → InSum A B y → x ≠ y → Nat.gcd x y = 1

/-- Every `S` infinite contains two distinct elements with the same residue mod `m`. -/
theorem exists_two_same_mod {S : Nat → Prop} (hinf : IsInfinite S) (m : Nat) (hm : 1 ≤ m) :
    ∃ x1 x2 : Nat, S x1 ∧ S x2 ∧ x1 ≠ x2 ∧ x1 % m = x2 % m := by
  -- Construct `m + 1` strictly increasing elements of `S`, apply pigeonhole on `Fin m`
  have build : ∀ k : Nat, ∃ L : List Nat, L.length = k ∧ L.Nodup ∧ (∀ x ∈ L, S x) := by
    intro k
    induction k with
    | zero => exact ⟨[], rfl, List.nodup_nil, fun _ h => by simp at h⟩
    | succ k ih =>
        obtain ⟨L, hlen, hnd, hmem⟩ := ih
        let mx := L.foldr max 0
        obtain ⟨x, hx_gt, hxS⟩ := hinf mx
        have hnot : x ∉ L := by
          intro hxm
          have hle : x ≤ L.foldr max 0 := by
            have aux : ∀ M : List Nat, x ∈ M → x ≤ M.foldr max 0 := by
              intro M hm
              induction M with
              | nil => simp at hm
              | cons y ys ihy =>
                  simp only [List.foldr_cons]
                  rcases List.mem_cons.mp hm with rfl | hys
                  · exact Nat.le_max_left _ _
                  · exact Nat.le_trans (ihy hys) (Nat.le_max_right _ _)
            exact aux L hxm
          omega
        exact ⟨x :: L, by simp [hlen], List.nodup_cons.mpr ⟨hnot, hnd⟩,
          fun y hy => by rcases List.mem_cons.mp hy with rfl | hL; exact hxS; exact hmem y hL⟩
  obtain ⟨L, hlen, hnd, hmem⟩ := build (m + 1)
  -- Pigeonhole: among m + 1 distinct elements, two share the same residue mod m
  have ph : ∀ (lo : Nat) (M : List Nat),
      M.Nodup → (∀ x ∈ M, x % m < lo) → lo < M.length →
      ∃ x1 x2 : Nat, x1 ∈ M ∧ x2 ∈ M ∧ x1 ≠ x2 ∧ x1 % m = x2 % m := by
    intro lo
    induction lo with
    | zero =>
        intro M _ hm' hlen'
        cases M with
        | nil => simp at hlen'
        | cons z _ => have := hm' z (by simp); omega
    | succ lo ih =>
        intro M hMnd hm' hlen'
        let hit := M.filter (fun x => decide (x % m = lo))
        let rest := M.filter (fun x => decide (x % m ≠ lo))
        match hhit : hit with
        | x1 :: x2 :: _ =>
            have hx1M : x1 ∈ M ∧ x1 % m = lo := by
              have hmem1 : x1 ∈ hit := by rw [hhit]; simp
              simpa [hit, List.mem_filter, decide_eq_true_eq] using hmem1
            have hx2M : x2 ∈ M ∧ x2 % m = lo := by
              have hmem2 : x2 ∈ hit := by rw [hhit]; simp
              simpa [hit, List.mem_filter, decide_eq_true_eq] using hmem2
            have hne : x1 ≠ x2 := by
              have hnd_hit : hit.Nodup := by
                have nf : ∀ (f : Nat → Bool) (K : List Nat), K.Nodup → (K.filter f).Nodup := by
                  intro f K hK
                  induction K with
                  | nil => exact List.nodup_nil
                  | cons y ys ihy =>
                      have ⟨hny, hys⟩ := List.nodup_cons.mp hK
                      simp only [List.filter_cons]
                      cases f y with
                      | false => exact ihy hys
                      | true => exact List.nodup_cons.mpr ⟨fun hm => hny (List.mem_filter.mp hm).1, ihy hys⟩
                exact nf _ M hMnd
              rw [hhit] at hnd_hit
              intro heq
              exact (List.nodup_cons.mp hnd_hit).1 (by simp [heq])
            exact ⟨x1, x2, hx1M.1, hx2M.1, hne, by omega⟩
        | [] | [_] =>
            have hlen_split : M.length = hit.length + rest.length := by
              have aux : ∀ K : List Nat,
                  K.length = (K.filter (fun x => decide (x % m = lo))).length +
                             (K.filter (fun x => decide (x % m ≠ lo))).length := by
                intro K
                induction K with
                | nil => simp
                | cons y ys ihy =>
                    by_cases h : y % m = lo
                    · simp only [List.filter_cons, show decide (y % m = lo) = true by simp [h],
                        show decide (y % m ≠ lo) = false by simp [h],
                        Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihy]
                      omega
                    · simp only [List.filter_cons, show decide (y % m = lo) = false by simp [h],
                        show decide (y % m ≠ lo) = true by simp [h],
                        Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihy]
                      omega
              exact aux M
            have hhit_le : hit.length ≤ 1 := by rw [hhit]; simp
            have hrest_nd : rest.Nodup := by
              have nf : ∀ (f : Nat → Bool) (K : List Nat), K.Nodup → (K.filter f).Nodup := by
                intro f K hK
                induction K with
                | nil => exact List.nodup_nil
                | cons y ys ihy =>
                    have ⟨hny, hys⟩ := List.nodup_cons.mp hK
                    simp only [List.filter_cons]
                    cases f y with
                    | false => exact ihy hys
                    | true => exact List.nodup_cons.mpr ⟨fun hm => hny (List.mem_filter.mp hm).1, ihy hys⟩
              exact nf _ M hMnd
            have hrest_lt : ∀ x ∈ rest, x % m < lo := by
              intro x hx
              simp only [rest, List.mem_filter, decide_eq_true_eq] at hx
              have := hm' x hx.1
              omega
            obtain ⟨x1, x2, hx1, hx2, hne, hmod⟩ := ih rest hrest_nd hrest_lt (by omega)
            exact ⟨x1, x2, (List.mem_filter.mp hx1).1, (List.mem_filter.mp hx2).1, hne, hmod⟩
  obtain ⟨x1, x2, hx1, hx2, hne, hmod⟩ :=
    ph m L hnd (fun x _ => Nat.mod_lt x (by omega)) (by omega)
  exact ⟨x1, x2, hmem x1 hx1, hmem x2 hx2, hne, hmod⟩

/-- Theorem 1: Universal modulus avoidance for ALL `m >= 2`. -/
theorem erdos432_mod_avoidance {A B : Nat → Prop} (hcop : PairwiseCoprimeSum A B)
    {m a1 a2 b : Nat} (hm : 2 ≤ m)
    (ha1 : A a1) (ha2 : A a2) (hb : B b)
    (hne : a1 ≠ a2) (hmod : a1 % m = a2 % m) :
    (a1 + b) % m ≠ 0 := by
  intro hzero
  have h1 : m ∣ a1 + b := Nat.dvd_of_mod_eq_zero hzero
  have h2 : m ∣ a2 + b := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, ← hmod, ← Nat.add_mod, hzero]
  have hg : m ∣ Nat.gcd (a1 + b) (a2 + b) := Nat.dvd_gcd h1 h2
  rw [hcop (a1 + b) (a2 + b) ⟨a1, b, ha1, hb, rfl⟩ ⟨a2, b, ha2, hb, rfl⟩ (by omega)] at hg
  have := Nat.le_of_dvd Nat.one_pos hg
  omega

/-- Theorem 2: Exact parity dichotomy for ALL infinite `A, B` with `A + B` pairwise coprime. -/
theorem erdos432_parity_dichotomy {A B : Nat → Prop}
    (hA : IsInfinite A) (hB : IsInfinite B) (hcop : PairwiseCoprimeSum A B) :
    ((∀ a : Nat, A a → a % 2 = 0) ∧ (∀ b : Nat, B b → b % 2 = 1)) ∨
    ((∀ a : Nat, A a → a % 2 = 1) ∧ (∀ b : Nat, B b → b % 2 = 0)) := by
  have hcop_sym : PairwiseCoprimeSum B A := fun x y hx hy hne =>
    hcop x y (let ⟨b, a, hb, ha, he⟩ := hx; ⟨a, b, ha, hb, by omega⟩)
             (let ⟨b, a, hb, ha, he⟩ := hy; ⟨a, b, ha, hb, by omega⟩) hne
  obtain ⟨a1, a2, ha1, ha2, hane, hamod⟩ := exists_two_same_mod hA 2 (by decide)
  have hB_opp : ∀ b : Nat, B b → b % 2 ≠ a1 % 2 := by
    intro b hb heq
    apply erdos432_mod_avoidance hcop (m := 2) (by decide) ha1 ha2 hb hane hamod
    omega
  by_cases ha1_ev : a1 % 2 = 0
  · left
    have hB_odd : ∀ b : Nat, B b → b % 2 = 1 := fun b hb => by
      have := hB_opp b hb; omega
    obtain ⟨b1, b2, hb1, hb2, hbne, hbmod⟩ := exists_two_same_mod hB 2 (by decide)
    have hA_ev : ∀ a : Nat, A a → a % 2 = 0 := by
      intro a ha
      by_cases ho : a % 2 = 1
      · exfalso
        apply erdos432_mod_avoidance hcop_sym (m := 2) (by decide) hb1 hb2 ha hbne hbmod
        have := hB_odd b1 hb1; omega
      · omega
    exact ⟨hA_ev, hB_odd⟩
  · right
    have ha1_odd : a1 % 2 = 1 := by omega
    have hB_ev : ∀ b : Nat, B b → b % 2 = 0 := fun b hb => by
      have := hB_opp b hb; omega
    obtain ⟨b1, b2, hb1, hb2, hbne, hbmod⟩ := exists_two_same_mod hB 2 (by decide)
    have hA_odd : ∀ a : Nat, A a → a % 2 = 1 := by
      intro a ha
      by_cases he : a % 2 = 0
      · exfalso
        apply erdos432_mod_avoidance hcop_sym (m := 2) (by decide) hb1 hb2 ha hbne hbmod
        have := hB_ev b1 hb1; omega
      · omega
    exact ⟨hA_odd, hB_ev⟩

/-- Theorem 3: Every element of `A + B` is odd. -/
theorem erdos432_sumset_all_odd {A B : Nat → Prop}
    (hA : IsInfinite A) (hB : IsInfinite B) (hcop : PairwiseCoprimeSum A B) :
    ∀ x : Nat, InSum A B x → x % 2 = 1 := by
  intro x ⟨a, b, ha, hb, hx⟩
  rcases erdos432_parity_dichotomy hA hB hcop with ⟨hAe, hBo⟩ | ⟨hAo, hBe⟩
  · have := hAe a ha; have := hBo b hb; omega
  · have := hAo a ha; have := hBe b hb; omega

/-- Every `m >= 2` has a prime divisor. -/
theorem exists_prime_dvd {m : Nat} (hm : 2 ≤ m) : ∃ p : Nat, IsPrime p ∧ p ∣ m := by
  have aux : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro hn
        by_cases hpr : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
        · exact ⟨n, ⟨hn, hpr⟩, Nat.dvd_refl n⟩
        · have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
            by_cases h0 : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
            · exact h0
            · exfalso; apply hpr; intro d hd
              by_cases h1 : d = 1
              · exact Or.inl h1
              · by_cases h2 : d = n
                · exact Or.inr h2
                · exact False.elim (h0 ⟨d, hd, h1, h2⟩)
          obtain ⟨d, hdn, hd1, hdn_ne⟩ := hex
          have hd_pos : 0 < d := by
            rcases Nat.eq_zero_or_pos d with rfl | h
            · obtain ⟨c, hc⟩ := hdn; simp at hc; omega
            · exact h
          have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
          obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
          exact ⟨p, hp, Nat.dvd_trans hpd hdn⟩
  exact aux m hm

/-- Helper: length of a `Nodup` list included in another list is `<=` the target's length. -/
theorem length_le_of_nodup_sub_nat {L M : List Nat}
    (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ M) :
    L.length ≤ M.length := by
  induction L generalizing M with
  | nil => simp
  | cons x xs ih =>
      have ⟨hnot, hxs⟩ := List.nodup_cons.mp hnd
      have hxM : x ∈ M := hsub x (by simp)
      let M' := M.filter (fun y => decide (y ≠ x))
      have hlen : M.length = M'.length + (M.filter (fun y => decide (y = x))).length := by
        have aux : ∀ K : List Nat,
            K.length = (K.filter (fun y => decide (y ≠ x))).length +
                       (K.filter (fun y => decide (y = x))).length := by
          intro K
          induction K with
          | nil => simp
          | cons y ys ihy =>
              by_cases h : y = x
              · simp only [List.filter_cons, show decide (y ≠ x) = false by simp [h],
                  show decide (y = x) = true by simp [h],
                  Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihy]
                omega
              · simp only [List.filter_cons, show decide (y ≠ x) = true by simp [h],
                  show decide (y = x) = false by simp [h],
                  Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihy]
                omega
        exact aux M
      have hhit_pos : 1 ≤ (M.filter (fun y => decide (y = x))).length := by
        have aux : ∀ K : List Nat, x ∈ K → 1 ≤ (K.filter (fun y => decide (y = x))).length := by
          intro K hm
          induction K with
          | nil => simp at hm
          | cons y ys ihy =>
              rcases List.mem_cons.mp hm with rfl | hys
              · simp
              · have := ihy hys
                simp only [List.filter_cons]
                cases decide (y = x) <;> simp <;> omega
        exact aux M hxM
      have hsub' : ∀ y ∈ xs, y ∈ M' := by
        intro y hy
        have hne : y ≠ x := fun heq => hnot (by rwa [← heq])
        exact List.mem_filter.mpr ⟨hsub y (by simp [hy]), by simp [hne]⟩
      have hrec := ih hxs hsub'
      simp only [List.length_cons]
      omega

/-- Theorem 4: Universal counting upper bound `|(A + B) ∩ [1, n]| <= pi(n)`
for ALL `n >= 2` and ALL infinite `A, B` with `A + B` pairwise coprime. -/
theorem erdos432_counting_le_primeCount {A B : Nat → Prop}
    (hA : IsInfinite A) (hB : IsInfinite B) (hcop : PairwiseCoprimeSum A B)
    {n : Nat} (hn2 : 2 ≤ n) {L : List Nat}
    (hnd : L.Nodup) (hmem : ∀ x ∈ L, InSum A B x ∧ x ≤ n) :
    L.length ≤ primeCount n := by
  have hall_odd : ∀ x ∈ L, x % 2 = 1 := fun x hx =>
    erdos432_sumset_all_odd hA hB hcop x (hmem x hx).1
  -- Separate `1` (at most once) from elements `>= 3`
  let Lge2 := L.filter (fun x => decide (2 ≤ x))
  let L1 := L.filter (fun x => decide (x < 2))
  have hlen_split : L.length = L1.length + Lge2.length := by
    have aux : ∀ K : List Nat,
        K.length = (K.filter (fun x => decide (x < 2))).length +
                   (K.filter (fun x => decide (2 ≤ x))).length := by
      intro K
      induction K with
      | nil => simp
      | cons y ys ihy =>
          by_cases h : y < 2
          · simp only [List.filter_cons, show decide (y < 2) = true by simp [h],
              show decide (2 ≤ y) = false by simp; omega,
              Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihy]
            omega
          · simp only [List.filter_cons, show decide (y < 2) = false by simp; omega,
              show decide (2 ≤ y) = true by simp; omega,
              Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihy]
            omega
    exact aux L
  have hL1_le : L1.length ≤ 1 := by
    have hnd1 : L1.Nodup := by
      have nf : ∀ (f : Nat → Bool) (K : List Nat), K.Nodup → (K.filter f).Nodup := by
        intro f K hK
        induction K with
        | nil => exact List.nodup_nil
        | cons y ys ihy =>
            have ⟨hny, hys⟩ := List.nodup_cons.mp hK
            simp only [List.filter_cons]
            cases f y with
            | false => exact ihy hys
            | true => exact List.nodup_cons.mpr ⟨fun hm => hny (List.mem_filter.mp hm).1, ihy hys⟩
      exact nf _ L hnd
    have hsub1 : ∀ x ∈ L1, x ∈ [1] := by
      intro x hx
      simp only [L1, List.mem_filter, decide_eq_true_eq] at hx
      have hodd := hall_odd x hx.1
      have : x = 1 := by omega
      simp [this]
    simpa using length_le_of_nodup_sub_nat hnd1 hsub1
  -- Assign to each x in Lge2 a prime divisor p(x) with 3 <= p(x) <= n
  have hnd2 : Lge2.Nodup := by
    have nf : ∀ (f : Nat → Bool) (K : List Nat), K.Nodup → (K.filter f).Nodup := by
      intro f K hK
      induction K with
      | nil => exact List.nodup_nil
      | cons y ys ihy =>
          have ⟨hny, hys⟩ := List.nodup_cons.mp hK
          simp only [List.filter_cons]
          cases f y with
          | false => exact ihy hys
          | true => exact List.nodup_cons.mpr ⟨fun hm => hny (List.mem_filter.mp hm).1, ihy hys⟩
    exact nf _ L hnd
  let pickPrime : Nat → Nat := fun x =>
    if hx : 2 ≤ x then Classical.choose (exists_prime_dvd hx) else 2
  have hpick_spec : ∀ x ∈ Lge2,
      IsPrime (pickPrime x) ∧ pickPrime x ∣ x ∧ 3 ≤ pickPrime x ∧ pickPrime x ≤ n := by
    intro x hx
    simp only [Lge2, List.mem_filter, decide_eq_true_eq] at hx
    have h2 : 2 ≤ x := hx.2
    have hspec := Classical.choose_spec (exists_prime_dvd h2)
    have hpx : pickPrime x = Classical.choose (exists_prime_dvd h2) := by
      dsimp only [pickPrime]; exact dite_eq_left h2
    rw [hpx]
    have ⟨hp, hd⟩ := hspec
    have hle : Classical.choose (exists_prime_dvd h2) ≤ n :=
      Nat.le_trans (Nat.le_of_dvd (by omega) hd) (hmem x hx.1).2
    have hge3 : 3 ≤ Classical.choose (exists_prime_dvd h2) := by
      have hp2 : 2 ≤ Classical.choose (exists_prime_dvd h2) := hp.1
      by_cases heq2 : Classical.choose (exists_prime_dvd h2) = 2
      · rw [heq2] at hd
        have hodd := hall_odd x hx.1
        obtain ⟨c, hc⟩ := hd; omega
      · omega
    exact ⟨hp, hd, hge3, hle⟩
  let P := Lge2.map pickPrime
  have hP_nd : P.Nodup := by
    have aux : ∀ K : List Nat, K.Nodup → (∀ x ∈ K, x ∈ Lge2) → (K.map pickPrime).Nodup := by
      intro K hK hsub
      induction K with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
          have ⟨hnot, hxs⟩ := List.nodup_cons.mp hK
          have hxL : x ∈ Lge2 := hsub x (by simp)
          refine List.nodup_cons.mpr ⟨?_, ih hxs (fun y hy => hsub y (by simp [hy]))⟩
          intro hmemP
          obtain ⟨y, hyxs, hpeq⟩ := List.mem_map.mp hmemP
          have hyL : y ∈ Lge2 := hsub y (by simp [hyxs])
          have hne : x ≠ y := fun heq => hnot (by rwa [heq])
          have hx_sp := hpick_spec x hxL
          have hy_sp := hpick_spec y hyL
          have hdx : pickPrime x ∣ x := hx_sp.2.1
          have hdy : pickPrime x ∣ y := by rw [← hpeq]; exact hy_sp.2.1
          have hg : pickPrime x ∣ Nat.gcd x y := Nat.dvd_gcd hdx hdy
          have hxsum := (hmem x (List.mem_filter.mp hxL).1).1
          have hysum := (hmem y (List.mem_filter.mp hyL).1).1
          rw [hcop x y hxsum hysum hne] at hg
          have := Nat.le_of_dvd Nat.one_pos hg
          omega
    exact aux Lge2 hnd2 (fun _ h => h)
  let oddPrimes := ((List.range (n + 1)).filter isPrimeBool).filter (fun p => decide (3 ≤ p))
  have hP_sub : ∀ p ∈ P, p ∈ oddPrimes := by
    intro p hp
    obtain ⟨x, hxL, rfl⟩ := List.mem_map.mp hp
    have ⟨hpr, _, hge3, hle⟩ := hpick_spec x hxL
    refine List.mem_filter.mpr ⟨?_, by simp [hge3]⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), (isPrimeBool_eq_true_iff _).mpr hpr⟩
  have hP_le : P.length ≤ oddPrimes.length := length_le_of_nodup_sub_nat hP_nd hP_sub
  -- And primeCount n = 1 + oddPrimes.length (since 2 is a prime <= n)
  have h2_mem : 2 ∈ (List.range (n + 1)).filter isPrimeBool := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
    exact (isPrimeBool_eq_true_iff 2).mpr ⟨by decide, by
      intro d hd
      have := Nat.le_of_dvd (by decide) hd
      match d with
      | 0 => obtain ⟨c, hc⟩ := hd; simp at hc
      | 1 => exact Or.inl rfl
      | 2 => exact Or.inr rfl
      | _ + 3 => omega⟩
  have hpc_ge : oddPrimes.length + 1 ≤ primeCount n := by
    dsimp only [primeCount, oddPrimes]
    let allP := (List.range (n + 1)).filter isPrimeBool
    have hsplit : allP.length =
        (allP.filter (fun p => decide (3 ≤ p))).length +
        (allP.filter (fun p => decide (p < 3))).length := by
      have aux : ∀ K : List Nat,
          K.length = (K.filter (fun p => decide (3 ≤ p))).length +
                     (K.filter (fun p => decide (p < 3))).length := by
        intro K
        induction K with
        | nil => simp
        | cons y ys ihy =>
            by_cases h : 3 ≤ y
            · simp only [List.filter_cons, show decide (3 ≤ y) = true by simp [h],
                show decide (y < 3) = false by simp; omega,
                Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihy]
              omega
            · simp only [List.filter_cons, show decide (3 ≤ y) = false by simp; omega,
                show decide (y < 3) = true by simp; omega,
                Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihy]
              omega
      exact aux allP
    have h2_pos : 1 ≤ (allP.filter (fun p => decide (p < 3))).length := by
      have aux : ∀ K : List Nat, 2 ∈ K → 1 ≤ (K.filter (fun p => decide (p < 3))).length := by
        intro K hm
        induction K with
        | nil => simp at hm
        | cons y ys ihy =>
            rcases List.mem_cons.mp hm with rfl | hys
            · simp
            · have := ihy hys
              simp only [List.filter_cons]
              cases decide (y < 3) <;> simp <;> omega
      exact aux allP h2_mem
    dsimp only [allP] at hsplit h2_pos
    omega
  have hLge2_len : Lge2.length = P.length := by simp [P]
  omega

#print axioms erdos432_mod_avoidance
#print axioms erdos432_parity_dichotomy
#print axioms erdos432_sumset_all_odd
#print axioms erdos432_counting_le_primeCount

end Erdos432
