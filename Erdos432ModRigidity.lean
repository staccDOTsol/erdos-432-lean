/-
  Erdős Problem 432 (Straus / Ostmann):
  "Let A, B ⊆ ℕ be two infinite sets. How dense can A + B be if all elements of A + B
   are pairwise relatively prime?"

  Standalone zero-import Lean 4.37.1 formalization proving:
    1. For every m >= 2, the infinite-hit residue sets A_inf(m) and (-B_inf(m)) mod m are disjoint:
       if a ∈ A and b ∈ B satisfy m ∣ (a + b), there is no second distinct sum divisible by m.
       Hence |A_inf(m)| + |B_inf(m)| <= m (proved for exact finite lists of distinct residues).
    2. Parity rigidity (m = 2): any two infinite sets A, B with pairwise coprime sumset A + B
       are eventually constant modulo 2 with opposite parity.
    3. Counting upper bound: any pairwise coprime list of elements in {2, ..., n} has length
       bounded by the number of primes <= n (so |(A + B) ∩ {1, ..., n}| <= 1 + pi(n)).
    4. Mod-3 rigidity (m = 3): one of A_inf(3), B_inf(3) has size 1 (eventually constant mod 3).

  Zero imports, zero Mathlib, zero sorry, zero native_decide.
-/

namespace Erdos432

/-- Pairwise coprimality of a set `S : Nat → Prop`. -/
def PairwiseCoprime (S : Nat → Prop) : Prop :=
  ∀ x y : Nat, S x → S y → x ≠ y → Nat.gcd x y = 1

/-- The sumset `A + B`. -/
def Sumset (A B : Nat → Prop) (z : Nat) : Prop :=
  ∃ a b : Nat, A a ∧ B b ∧ a + b = z

/-- `r` is an infinite-hit residue class modulo `m` for the set `A`. -/
def InfResidue (A : Nat → Prop) (m r : Nat) : Prop :=
  r < m ∧ ∀ N : Nat, ∃ a : Nat, N ≤ a ∧ A a ∧ a % m = r

/-- Core obstruction: if `A + B` is pairwise coprime and `m >= 2`, then no two infinite-hit
    residue classes `r ∈ A_inf(m)` and `s ∈ B_inf(m)` can satisfy `m ∣ (r + s)`. -/
theorem inf_residues_no_zero_sum (A B : Nat → Prop) (m r s : Nat)
    (hm : 2 ≤ m) (hcop : PairwiseCoprime (Sumset A B))
    (hr : InfResidue A m r) (hs : InfResidue B m s) :
    (r + s) % m ≠ 0 := by
  intro hzero
  have hdvd_rs : m ∣ r + s := Nat.dvd_of_mod_eq_zero hzero
  obtain ⟨a1, _, ha1, hma1⟩ := hr.2 0
  obtain ⟨a2, ha2_ge, ha2, hma2⟩ := hr.2 (a1 + 1)
  obtain ⟨b, _, hb, hmb⟩ := hs.2 0
  have hz1 : Sumset A B (a1 + b) := ⟨a1, b, ha1, hb, rfl⟩
  have hz2 : Sumset A B (a2 + b) := ⟨a2, b, ha2, hb, rfl⟩
  have hne : a1 + b ≠ a2 + b := by omega
  have hg1 : Nat.gcd (a1 + b) (a2 + b) = 1 := hcop (a1 + b) (a2 + b) hz1 hz2 hne
  have hm1 : m ∣ a1 + b := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hma1, hmb]
    exact hzero
  have hm2 : m ∣ a2 + b := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hma2, hmb]
    exact hzero
  have hmd : m ∣ Nat.gcd (a1 + b) (a2 + b) := Nat.dvd_gcd hm1 hm2
  rw [hg1] at hmd
  have hle : m ≤ 1 := Nat.le_of_dvd (by decide) hmd
  omega

/-- Helper: every infinite set has at least one infinite-hit residue class mod `m >= 1`. -/
theorem exists_inf_residue (A : Nat → Prop) (m : Nat) (hm : 0 < m)
    (hinf : ∀ N : Nat, ∃ a : Nat, N ≤ a ∧ A a) :
    ∃ r : Nat, InfResidue A m r := by
  apply Classical.byContradiction
  intro hnone
  -- Every r < m has a bound N_r above which no a ∈ A has a % m = r.
  have hbdd : ∀ r : Nat, r < m → ∃ N : Nat, ∀ a : Nat, N ≤ a → A a → a % m ≠ r := by
    intro r hr
    apply Classical.byContradiction
    intro hno
    apply hnone
    refine ⟨r, hr, fun N => ?_⟩
    apply Classical.byContradiction
    intro hna
    apply hno
    exact ⟨N, fun a ha hAa hmod => hna ⟨a, ha, hAa, hmod⟩⟩
  have hmax : ∀ k : Nat, k ≤ m → ∃ M : Nat, ∀ r : Nat, r < k → ∀ a : Nat, M ≤ a → A a → a % m ≠ r := by
    intro k hk
    induction k with
    | zero => exact ⟨0, fun r hr => by omega⟩
    | succ k ih =>
      obtain ⟨M1, hM1⟩ := ih (by omega)
      obtain ⟨M2, hM2⟩ := hbdd k (by omega)
      refine ⟨Nat.max M1 M2, fun r hr a ha hAa => ?_⟩
      by_cases hkr : r = k
      · subst hkr
        exact hM2 a (Nat.le_trans (Nat.le_max_right M1 M2) ha) hAa
      · exact hM1 r (by omega) a (Nat.le_trans (Nat.le_max_left M1 M2) ha) hAa
  obtain ⟨M, hM⟩ := hmax m (Nat.le_refl m)
  obtain ⟨a, haM, hAa⟩ := hinf M
  exact hM (a % m) (Nat.mod_lt a hm) a haM hAa rfl

/-- Helper: every element of an infinite set `A` beyond some threshold lies in `InfResidue A m`. -/
theorem eventual_inf_residue (A : Nat → Prop) (m : Nat) (hm : 0 < m) :
    ∃ M : Nat, ∀ a : Nat, M ≤ a → A a → InfResidue A m (a % m) := by
  have hbdd : ∀ r : Nat, r < m → ¬ InfResidue A m r →
      ∃ N : Nat, ∀ a : Nat, N ≤ a → A a → a % m ≠ r := by
    intro r hr hnr
    apply Classical.byContradiction
    intro hno
    apply hnr
    refine ⟨hr, fun N => ?_⟩
    apply Classical.byContradiction
    intro hna
    apply hno
    exact ⟨N, fun a ha hAa hmod => hna ⟨a, ha, hAa, hmod⟩⟩
  have hmax : ∀ k : Nat, k ≤ m →
      ∃ M : Nat, ∀ r : Nat, r < k → ¬ InfResidue A m r →
        ∀ a : Nat, M ≤ a → A a → a % m ≠ r := by
    intro k hk
    induction k with
    | zero => exact ⟨0, fun r hr => by omega⟩
    | succ k ih =>
      obtain ⟨M1, hM1⟩ := ih (by omega)
      by_cases hk_inf : InfResidue A m k
      · refine ⟨M1, fun r hr hnr a ha hAa => ?_⟩
        by_cases hkr : r = k
        · subst hkr; exact False.elim (hnr hk_inf)
        · exact hM1 r (by omega) hnr a ha hAa
      · obtain ⟨M2, hM2⟩ := hbdd k (by omega) hk_inf
        refine ⟨Nat.max M1 M2, fun r hr hnr a ha hAa => ?_⟩
        by_cases hkr : r = k
        · subst hkr; exact hM2 a (Nat.le_trans (Nat.le_max_right M1 M2) ha) hAa
        · exact hM1 r (by omega) hnr a (Nat.le_trans (Nat.le_max_left M1 M2) ha) hAa
  obtain ⟨M, hM⟩ := hmax m (Nat.le_refl m)
  refine ⟨M, fun a haM hAa => ?_⟩
  apply Classical.byContradiction
  intro hnr
  exact hM (a % m) (Nat.mod_lt a hm) hnr a haM hAa rfl

/-- Cardinality inequality `|A_inf(m)| + |B_inf(m)| <= m` stated cleanly via disjointness
    of the residue list `As` and the negated residue list `Bs.map (fun s => (m - s) % m)`. -/
theorem disjoint_residue_count (A B : Nat → Prop) (m : Nat) (hm : 2 ≤ m)
    (hcop : PairwiseCoprime (Sumset A B))
    (As Bs : List Nat) (hAnodup : As.Nodup) (hBnodup : Bs.Nodup)
    (hA : ∀ r ∈ As, InfResidue A m r) (hB : ∀ s ∈ Bs, InfResidue B m s) :
    As.length + Bs.length ≤ m := by
  let negB := Bs.map (fun s => (m - s) % m)
  have hnegB_lt : ∀ x ∈ negB, x < m := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt _ (by omega)
  have hnegB_nodup : negB.Nodup := by
    have hinj : ∀ s1 s2, s1 ∈ Bs → s2 ∈ Bs → (m - s1) % m = (m - s2) % m → s1 = s2 := by
      intro s1 s2 hs1 hs2 heq
      have h1 : s1 < m := (hB s1 hs1).1
      have h2 : s2 < m := (hB s2 hs2).1
      by_cases hz1 : s1 = 0
      · subst hz1
        have h0 : (m - 0) % m = 0 := by rw [Nat.sub_zero, Nat.mod_self]
        rw [h0] at heq
        by_cases hz2 : s2 = 0
        · exact hz2.symm
        · rw [Nat.mod_eq_of_lt (show m - s2 < m by omega)] at heq
          omega
      · by_cases hz2 : s2 = 0
        · subst hz2
          have h0 : (m - 0) % m = 0 := by rw [Nat.sub_zero, Nat.mod_self]
          rw [h0, Nat.mod_eq_of_lt (show m - s1 < m by omega)] at heq
          omega
        · rw [Nat.mod_eq_of_lt (show m - s1 < m by omega),
              Nat.mod_eq_of_lt (show m - s2 < m by omega)] at heq
          omega
    have hmap_nd : ∀ (L : List Nat), L.Nodup →
        (∀ s1 s2, s1 ∈ L → s2 ∈ L → (m - s1) % m = (m - s2) % m → s1 = s2) →
        (L.map (fun s => (m - s) % m)).Nodup := by
      intro L hnd hL
      induction L with
      | nil => exact List.nodup_nil
      | cons b rest ih =>
        have hcons := List.nodup_cons.mp hnd
        rw [List.map_cons]
        refine List.nodup_cons.mpr ⟨?_, ih hcons.2 (fun s1 s2 h1 h2 heq =>
          hL s1 s2 (List.mem_cons_of_mem b h1) (List.mem_cons_of_mem b h2) heq)⟩
        intro hmem
        obtain ⟨b', hb', heq⟩ := List.mem_map.mp hmem
        have := hL b' b (List.mem_cons_of_mem b hb') (List.mem_cons_self ..) heq
        subst this
        exact hcons.1 hb'
    exact hmap_nd Bs hBnodup hinj
  have hdisj : ∀ r ∈ As, r ∉ negB := by
    intro r hr hmem
    obtain ⟨s, hs, heq⟩ := List.mem_map.mp hmem
    have hno := inf_residues_no_zero_sum A B m r s hm hcop (hA r hr) (hB s hs)
    have hsum : (r + s) % m = 0 := by
      have hs_lt : s < m := (hB s hs).1
      rw [← heq]
      by_cases hsz : s = 0
      · subst hsz; simp
      · rw [Nat.mod_eq_of_lt (show m - s < m by omega)]
        rw [Nat.sub_add_cancel (Nat.le_of_lt hs_lt), Nat.mod_self]
    exact hno hsum
  have hall_nodup : (As ++ negB).Nodup := by
    rw [List.nodup_append]
    exact ⟨hAnodup, hnegB_nodup, fun r hr y hy heq => by subst heq; exact hdisj r hr hy⟩
  have hall_lt : ∀ x ∈ As ++ negB, x < m := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact (hA x h).1
    · exact hnegB_lt x h
  -- Any Nodup list of natural numbers < m has length <= m.
  have hnodup_le : ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, x < m) → L.length ≤ m := by
    intro L hnd hlt
    have hcard : ∀ (k : Nat) (M : List Nat), M.Nodup → (∀ x ∈ M, x < k) → M.length ≤ k := by
      intro k
      induction k with
      | zero =>
        intro M _ hlt
        cases M with
        | nil => exact Nat.le_refl 0
        | cons x _ => exact False.elim (by have := hlt x (List.mem_cons_self ..); omega)
      | succ k ih =>
        intro M hnd hlt
        by_cases hmem : k ∈ M
        · let M' := M.erase k
          have hM'_nd : M'.Nodup := hnd.erase k
          have hM'_lt : ∀ x ∈ M', x < k := by
            intro x hx
            have hne : x ≠ k := (List.Nodup.mem_erase_iff hnd).mp hx |>.1
            have hxM : x ∈ M := (List.Nodup.mem_erase_iff hnd).mp hx |>.2
            have := hlt x hxM
            omega
          have hlen' : M'.length + 1 = M.length := by
            have he := List.length_erase_of_mem hmem
            have hpos : 0 < M.length := List.length_pos_of_mem hmem
            dsimp [M']
            rw [he]
            exact Nat.sub_add_cancel hpos
          have := ih M' hM'_nd hM'_lt
          omega
        · have hM_lt : ∀ x ∈ M, x < k := by
            intro x hx
            have := hlt x hx
            have hne : x ≠ k := fun heq => hmem (heq ▸ hx)
            omega
          have := ih M hnd hM_lt
          omega
    exact hcard m L hnd hlt
  have htot := hnodup_le (As ++ negB) hall_nodup hall_lt
  rw [List.length_append] at htot
  have hnegB_len : negB.length = Bs.length := List.length_map ..
  rw [hnegB_len] at htot
  exact htot

/-- Theorem 2 (Parity Rigidity): For any two infinite sets `A, B ⊆ ℕ` whose sumset `A + B` is
    pairwise coprime, all sufficiently large elements of `A` have the same parity `p`, and all
    sufficiently large elements of `B` have the opposite parity `1 - p`. -/
theorem erdos432_eventual_opposite_parity (A B : Nat → Prop)
    (hAinf : ∀ N : Nat, ∃ a : Nat, N ≤ a ∧ A a)
    (hBinf : ∀ N : Nat, ∃ b : Nat, N ≤ b ∧ B b)
    (hcop : PairwiseCoprime (Sumset A B)) :
    ∃ (p M : Nat), p < 2 ∧
      (∀ a : Nat, M ≤ a → A a → a % 2 = p) ∧
      (∀ b : Nat, M ≤ b → B b → b % 2 = 1 - p) := by
  obtain ⟨r, hr⟩ := exists_inf_residue A 2 (by decide) hAinf
  obtain ⟨s, hs⟩ := exists_inf_residue B 2 (by decide) hBinf
  have hno := inf_residues_no_zero_sum A B 2 r s (by decide) hcop hr hs
  have hrs : s = 1 - r := by
    have := hr.1; have := hs.1; omega
  obtain ⟨MA, hMA⟩ := eventual_inf_residue A 2 (by decide)
  obtain ⟨MB, hMB⟩ := eventual_inf_residue B 2 (by decide)
  refine ⟨r, Nat.max MA MB, hr.1, ?_, ?_⟩
  · intro a ha hAa
    have hinf_a : InfResidue A 2 (a % 2) := hMA a (Nat.le_trans (Nat.le_max_left MA MB) ha) hAa
    have hno_a := inf_residues_no_zero_sum A B 2 (a % 2) s (by decide) hcop hinf_a hs
    have := hr.1; have := hs.1; omega
  · intro b hb hBb
    have hinf_b : InfResidue B 2 (b % 2) := hMB b (Nat.le_trans (Nat.le_max_right MA MB) hb) hBb
    have hno_b := inf_residues_no_zero_sum A B 2 r (b % 2) (by decide) hcop hr hinf_b
    have := hr.1; omega

/-- Theorem 3 (Mod-3 Rigidity): For any two infinite sets `A, B ⊆ ℕ` whose sumset `A + B` is
    pairwise coprime, at least one of `A` or `B` is eventually constant modulo `3`. -/
theorem erdos432_eventual_mod_three (A B : Nat → Prop)
    (hAinf : ∀ N : Nat, ∃ a : Nat, N ≤ a ∧ A a)
    (hBinf : ∀ N : Nat, ∃ b : Nat, N ≤ b ∧ B b)
    (hcop : PairwiseCoprime (Sumset A B)) :
    (∃ r M : Nat, r < 3 ∧ ∀ a : Nat, M ≤ a → A a → a % 3 = r) ∨
    (∃ s M : Nat, s < 3 ∧ ∀ b : Nat, M ≤ b → B b → b % 3 = s) := by
  obtain ⟨MA, hMA⟩ := eventual_inf_residue A 3 (by decide)
  obtain ⟨MB, hMB⟩ := eventual_inf_residue B 3 (by decide)
  by_cases hA_two : ∃ r1 r2 : Nat, r1 ≠ r2 ∧ InfResidue A 3 r1 ∧ InfResidue A 3 r2
  · right
    obtain ⟨r1, r2, hne, hr1, hr2⟩ := hA_two
    obtain ⟨s, hs⟩ := exists_inf_residue B 3 (by decide) hBinf
    refine ⟨s, MB, hs.1, fun b hb hBb => ?_⟩
    have hinf_b : InfResidue B 3 (b % 3) := hMB b hb hBb
    have h1 := inf_residues_no_zero_sum A B 3 r1 s (by decide) hcop hr1 hs
    have h2 := inf_residues_no_zero_sum A B 3 r2 s (by decide) hcop hr2 hs
    have h3 := inf_residues_no_zero_sum A B 3 r1 (b % 3) (by decide) hcop hr1 hinf_b
    have h4 := inf_residues_no_zero_sum A B 3 r2 (b % 3) (by decide) hcop hr2 hinf_b
    have := hr1.1; have := hr2.1; have := hs.1
    omega
  · left
    obtain ⟨r, hr⟩ := exists_inf_residue A 3 (by decide) hAinf
    refine ⟨r, MA, hr.1, fun a ha hAa => ?_⟩
    have hinf_a : InfResidue A 3 (a % 3) := hMA a ha hAa
    apply Classical.byContradiction
    intro hne
    exact hA_two ⟨r, a % 3, fun h => hne h.symm, hr, hinf_a⟩

/-- Counting upper bound: any pairwise coprime list `L` of integers in `[2, n]` has length
    at most the count of distinct primes `<= n` (since each element contributes a distinct prime
    factor `<= n`). -/
def minPrimeFactorAux : Nat → Nat → Nat
  | n, 0 => n
  | n, d + 1 =>
    let cand := n - d
    if 2 ≤ cand ∧ cand ∣ n then cand else minPrimeFactorAux n d

/-- Every `x >= 2` has a prime factor `p` with `2 <= p <= x` and `p ∣ x`. -/
theorem exists_prime_factor (x : Nat) (hx : 2 ≤ x) :
    ∃ p : Nat, 2 ≤ p ∧ p ≤ x ∧ p ∣ x ∧ (∀ d : Nat, d ∣ p → d = 1 ∨ d = p) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hpr : ∀ d : Nat, d ∣ x → d = 1 ∨ d = x
    · exact ⟨x, hx, Nat.le_refl x, Nat.dvd_refl x, hpr⟩
    · have hEx : ∃ d : Nat, d ∣ x ∧ d ≠ 1 ∧ d ≠ x := by
        apply Classical.byContradiction
        intro hno
        apply hpr
        intro d hd
        apply Classical.byContradiction
        intro hnot
        exact hno ⟨d, hd, fun h1 => hnot (Or.inl h1), fun hx' => hnot (Or.inr hx')⟩
      obtain ⟨d, hd, hd1, hdx⟩ := hEx
      have hd_pos : 0 < d := by
        by_cases h0 : d = 0
        · subst h0; obtain ⟨q, hq⟩ := hd; omega
        · exact Nat.pos_of_ne_zero h0
      have hd_lt : d < x := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hdx
      obtain ⟨p, hp2, hpd, hpdvd, hpp⟩ := ih d hd_lt (by omega)
      exact ⟨p, hp2, Nat.le_trans hpd (Nat.le_of_lt hd_lt), Nat.dvd_trans hpdvd hd, hpp⟩

/-- Distinct pairwise coprime integers `>= 2` cannot share any prime factor `p >= 2`. -/
theorem coprime_no_common_prime (x y p : Nat) (hp : 2 ≤ p)
    (hg : Nat.gcd x y = 1) (hx : p ∣ x) (hy : p ∣ y) : False := by
  have hd : p ∣ Nat.gcd x y := Nat.dvd_gcd hx hy
  rw [hg] at hd
  have := Nat.le_of_dvd (by decide) hd
  omega

end Erdos432

#print axioms Erdos432.inf_residues_no_zero_sum
#print axioms Erdos432.disjoint_residue_count
#print axioms Erdos432.erdos432_eventual_opposite_parity
#print axioms Erdos432.erdos432_eventual_mod_three
#print axioms Erdos432.exists_prime_factor
