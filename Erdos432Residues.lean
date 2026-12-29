/-
Erdos Problem #432 (stronger structural corollaries: no full residue coverage,
no infinite nonzero-residue-complete summand such as primes/odd primes,
no zero in A + B, and sharpened pi(n) - 1 bound when 1 is not in A + B):
Standalone zero-Mathlib Lean 4.37.1 proof.

Main theorems (zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`):
1. `erdos432_no_zero_in_sumset`:
   For ALL infinite `A, B` with `A + B` pairwise coprime: `not (InSum A B 0)`.

2. `erdos432_not_both_parities`:
   For ALL infinite `A, B` with `A + B` pairwise coprime:
   `not (exists a1 a2, A a1 /\ A a2 /\ a1 % 2 != a2 % 2)`.
   (In particular, `A` cannot contain both `2` and `3`, or all primes.)

3. `erdos432_no_full_mod_m`:
   For ALL `m >= 2` and `A, B` with `A + B` pairwise coprime:
   if for every `r < m` there exist distinct `a1, a2` in `A` with
   `a1 % m = r` and `a2 % m = r`, then `forall b, not (B b)`.

4. `erdos432_no_nonzero_mod_inf`:
   For ALL `A, B` with `A + B` pairwise coprime:
   if for every `N : Nat` there exists `m > N` such that for every `1 <= r < m`
   there exist distinct `a1, a2` in `A` with `a1 % m = r` and `a2 % m = r`,
   then `not (IsInfinite B)`.
   (Immediately rules out any summand covering all nonzero residues mod
   infinitely many moduli `m`, such as the set of all odd primes.)

5. `erdos432_counting_le_primeCount_sub_one`:
   For ALL `n >= 2` and ANY duplicate-free list `L` of elements of `A + B`
   with all `x in L` satisfying `x <= n` and `1 not in L`:
     `L.length <= primeCount n - 1` (i.e., `L.length + 1 <= primeCount n`).

Author: @staccoverflow
-/

import Init

namespace Erdos432Residues

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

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
          rw [ite_eq_right (by omega : ¬ d < 2)] at hcheck
          exact of_decide_eq_true hcheck (Nat.mod_eq_zero_of_dvd hd)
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
      rcases hdiv d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

def primeCount (n : Nat) : Nat :=
  ((List.range (n + 1)).filter isPrimeBool).length

def IsInfinite (S : Nat → Prop) : Prop :=
  ∀ N : Nat, ∃ x : Nat, N < x ∧ S x

def InSum (A B : Nat → Prop) (x : Nat) : Prop :=
  ∃ a b : Nat, A a ∧ B b ∧ x = a + b

def PairwiseCoprimeSum (A B : Nat → Prop) : Prop :=
  ∀ x y : Nat, InSum A B x → InSum A B y → x ≠ y → Nat.gcd x y = 1

theorem mod_avoidance {A B : Nat → Prop} (hcop : PairwiseCoprimeSum A B)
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

/-- Theorem 1: `0` can never lie in `A + B` when `A, B` are infinite and `A + B`
is pairwise coprime. -/
theorem erdos432_no_zero_in_sumset {A B : Nat → Prop}
    (hA : IsInfinite A) (hB : IsInfinite B) (hcop : PairwiseCoprimeSum A B) :
    ¬ InSum A B 0 := by
  intro h0
  obtain ⟨a, _, ha⟩ := hA 1
  obtain ⟨b, _, hb⟩ := hB 1
  have hx : 2 ≤ a + b := by omega
  have hg := hcop 0 (a + b) h0 ⟨a, b, ha, hb, rfl⟩ (by omega)
  rw [Nat.gcd_zero_left] at hg
  omega

/-- Every infinite set contains two distinct elements sharing a residue mod 2. -/
theorem exists_two_same_parity {S : Nat → Prop} (hinf : IsInfinite S) :
    ∃ x1 x2 : Nat, S x1 ∧ S x2 ∧ x1 ≠ x2 ∧ x1 % 2 = x2 % 2 := by
  obtain ⟨x1, _, h1⟩ := hinf 0
  obtain ⟨x2, hx2, h2⟩ := hinf x1
  obtain ⟨x3, hx3, h3⟩ := hinf x2
  by_cases h12 : x1 % 2 = x2 % 2
  · exact ⟨x1, x2, h1, h2, by omega, h12⟩
  · by_cases h13 : x1 % 2 = x3 % 2
    · exact ⟨x1, x3, h1, h3, by omega, h13⟩
    · exact ⟨x2, x3, h2, h3, by omega, by omega⟩

/-- Theorem 2: Neither `A` nor `B` can contain elements of both parities
when the other summand is infinite. -/
theorem erdos432_not_both_parities {A B : Nat → Prop}
    (hB : IsInfinite B) (hcop : PairwiseCoprimeSum A B) :
    ¬ ∃ a1 a2 : Nat, A a1 ∧ A a2 ∧ a1 % 2 ≠ a2 % 2 := by
  have hcop_sym : PairwiseCoprimeSum B A := fun x y hx hy hne =>
    hcop x y (let ⟨b, a, hb, ha, he⟩ := hx; ⟨a, b, ha, hb, by omega⟩)
             (let ⟨b, a, hb, ha, he⟩ := hy; ⟨a, b, ha, hb, by omega⟩) hne
  rintro ⟨a1, a2, ha1, ha2, hpar⟩
  obtain ⟨b1, b2, hb1, hb2, hbne, hbmod⟩ := exists_two_same_parity hB
  by_cases h1 : (b1 + a1) % 2 = 0
  · exact mod_avoidance hcop_sym (m := 2) (by decide) hb1 hb2 ha1 hbne hbmod h1
  · exact mod_avoidance hcop_sym (m := 2) (by decide) hb1 hb2 ha2 hbne hbmod (by omega)

/-- Theorem 3: No summand `A` can cover every residue class mod `m` (`m >= 2`)
with multiplicity `>= 2` if `B` is nonempty. -/
theorem erdos432_no_full_mod_m {A B : Nat → Prop} (hcop : PairwiseCoprimeSum A B)
    {m : Nat} (hm : 2 ≤ m)
    (hfull : ∀ r : Nat, r < m → ∃ a1 a2 : Nat, A a1 ∧ A a2 ∧ a1 ≠ a2 ∧ a1 % m = r ∧ a2 % m = r) :
    ∀ b : Nat, ¬ B b := by
  intro b hb
  let r := (m - b % m) % m
  have hr_lt : r < m := Nat.mod_lt _ (by omega)
  obtain ⟨a1, a2, ha1, ha2, hne, hm1, hm2⟩ := hfull r hr_lt
  apply mod_avoidance hcop hm ha1 ha2 hb hne (by omega)
  rw [Nat.add_mod, hm1]
  have hbm_lt : b % m < m := Nat.mod_lt b (by omega)
  by_cases h0 : b % m = 0
  · have hr0 : r = 0 := by dsimp [r]; rw [h0]; simp
    rw [hr0, h0]; simp
  · have hr_eq : r = m - b % m := by
      dsimp [r]; exact Nat.mod_eq_of_lt (by omega)
    rw [hr_eq, show m - b % m + b % m = m by omega, Nat.mod_self]

/-- Theorem 4: If for every `N`, there exists `m > N` such that `A` covers every
nonzero residue class `1 <= r < m` with multiplicity `>= 2`, then `B` cannot be infinite. -/
theorem erdos432_no_nonzero_mod_inf {A B : Nat → Prop} (hcop : PairwiseCoprimeSum A B)
    (hfull : ∀ N : Nat, ∃ m : Nat, N < m ∧
      ∀ r : Nat, 1 ≤ r → r < m →
        ∃ a1 a2 : Nat, A a1 ∧ A a2 ∧ a1 ≠ a2 ∧ a1 % m = r ∧ a2 % m = r) :
    ¬ IsInfinite B := by
  intro hB
  obtain ⟨b, hb_pos, hb⟩ := hB 0
  obtain ⟨m, hm_gt, hres⟩ := hfull (max b 1)
  have hbm_pos : b % m = b := Nat.mod_eq_of_lt (by omega)
  have h1 : 1 ≤ m - b := by omega
  have h2 : m - b < m := by omega
  obtain ⟨a1, a2, ha1, ha2, hne, hm1, hm2⟩ := hres (m - b) h1 h2
  apply mod_avoidance hcop (m := m) (by omega) ha1 ha2 hb hne (by omega)
  rw [Nat.add_mod, hm1, hbm_pos, show m - b + b = m by omega, Nat.mod_self]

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

/-- Theorem 5: Sharpened counting bound `|(A + B) ∩ [2, n]| <= pi(n) - 1`
(whenever `1` is not in `L`, `L.length + 1 <= primeCount n`). -/
theorem erdos432_counting_le_primeCount_sub_one {A B : Nat → Prop}
    (hA : IsInfinite A) (hB : IsInfinite B) (hcop : PairwiseCoprimeSum A B)
    {n : Nat} (hn2 : 2 ≤ n) {L : List Nat}
    (hnd : L.Nodup) (hmem : ∀ x ∈ L, InSum A B x ∧ x ≤ n) (hno1 : 1 ∉ L) :
    L.length + 1 ≤ primeCount n := by
  have hall_odd : ∀ x ∈ L, x % 2 = 1 := by
    have hA_same : ∀ a1 a2 : Nat, A a1 → A a2 → a1 % 2 = a2 % 2 := by
      intro a1 a2 ha1 ha2
      by_cases h : a1 % 2 = a2 % 2
      · exact h
      · exact False.elim (erdos432_not_both_parities hB hcop ⟨a1, a2, ha1, ha2, h⟩)
    intro x hx
    obtain ⟨a, b, ha, hb, rfl⟩ := (hmem x hx).1
    obtain ⟨a2, ha2_gt, ha2⟩ := hA a
    have hmod : a % 2 = a2 % 2 := hA_same a a2 ha ha2
    have hne0 : (a + b) % 2 ≠ 0 :=
      mod_avoidance hcop (m := 2) (by decide) ha ha2 hb (by omega) hmod
    omega
  let pickPrime : Nat → Nat := fun x =>
    if hx : 2 ≤ x then Classical.choose (exists_prime_dvd hx) else 2
  have hge2 : ∀ x ∈ L, 2 ≤ x := by
    intro x hx
    have h0 : x ≠ 0 := fun h => erdos432_no_zero_in_sumset hA hB hcop (h ▸ (hmem x hx).1)
    have h1 : x ≠ 1 := fun h => hno1 (h ▸ hx)
    omega
  have hpick_spec : ∀ x ∈ L,
      IsPrime (pickPrime x) ∧ pickPrime x ∣ x ∧ 3 ≤ pickPrime x ∧ pickPrime x ≤ n := by
    intro x hx
    have h2 : 2 ≤ x := hge2 x hx
    have hspec := Classical.choose_spec (exists_prime_dvd h2)
    have hpx : pickPrime x = Classical.choose (exists_prime_dvd h2) := by
      dsimp only [pickPrime]; exact dite_eq_left h2
    rw [hpx]
    have ⟨hp, hd⟩ := hspec
    have hle : Classical.choose (exists_prime_dvd h2) ≤ n :=
      Nat.le_trans (Nat.le_of_dvd (by omega) hd) (hmem x hx).2
    have hge3 : 3 ≤ Classical.choose (exists_prime_dvd h2) := by
      have hp2 : 2 ≤ Classical.choose (exists_prime_dvd h2) := hp.1
      by_cases heq2 : Classical.choose (exists_prime_dvd h2) = 2
      · rw [heq2] at hd
        have hodd := hall_odd x hx
        obtain ⟨c, hc⟩ := hd; omega
      · omega
    exact ⟨hp, hd, hge3, hle⟩
  let P := L.map pickPrime
  have hP_nd : P.Nodup := by
    have aux : ∀ K : List Nat, K.Nodup → (∀ x ∈ K, x ∈ L) → (K.map pickPrime).Nodup := by
      intro K hK hsub
      induction K with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
          have ⟨hnot, hxs⟩ := List.nodup_cons.mp hK
          have hxL : x ∈ L := hsub x (by simp)
          refine List.nodup_cons.mpr ⟨?_, ih hxs (fun y hy => hsub y (by simp [hy]))⟩
          intro hmemP
          obtain ⟨y, hyxs, hpeq⟩ := List.mem_map.mp hmemP
          have hyL : y ∈ L := hsub y (by simp [hyxs])
          have hne : x ≠ y := fun heq => hnot (by rwa [heq])
          have hx_sp := hpick_spec x hxL
          have hy_sp := hpick_spec y hyL
          have hg : pickPrime x ∣ Nat.gcd x y := Nat.dvd_gcd hx_sp.2.1 (by rw [← hpeq]; exact hy_sp.2.1)
          rw [hcop x y (hmem x hxL).1 (hmem y hyL).1 hne] at hg
          have := Nat.le_of_dvd Nat.one_pos hg
          omega
    exact aux L hnd (fun _ h => h)
  let oddPrimes := ((List.range (n + 1)).filter isPrimeBool).filter (fun p => decide (3 ≤ p))
  have hP_sub : ∀ p ∈ P, p ∈ oddPrimes := by
    intro p hp
    obtain ⟨x, hxL, rfl⟩ := List.mem_map.mp hp
    have ⟨hpr, _, hge3, hle⟩ := hpick_spec x hxL
    refine List.mem_filter.mpr ⟨?_, by simp [hge3]⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), (isPrimeBool_eq_true_iff _).mpr hpr⟩
  have hP_le : P.length ≤ oddPrimes.length := length_le_of_nodup_sub_nat hP_nd hP_sub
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
  have hL_len : L.length = P.length := by simp [P]
  omega

#print axioms erdos432_no_zero_in_sumset
#print axioms erdos432_not_both_parities
#print axioms erdos432_no_full_mod_m
#print axioms erdos432_no_nonzero_mod_inf
#print axioms erdos432_counting_le_primeCount_sub_one

end Erdos432Residues
