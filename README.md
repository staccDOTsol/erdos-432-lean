> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# erdos-432-lean

Standalone zero-Mathlib Lean 4.37.1 formalization proving exact modulus avoidance, the parity dichotomy, and the universal prime-counting upper bound `|(A + B) cap [1, n]| <= pi(n)` for Erdos Problem #432 (pairwise coprime sumsets `A + B`).

Author: Jarett Dunn (`@staccoverflow`).

## Context and Exact Scope

Erdos Problem #432 (`google-deepmind/formal-conjectures`, `ErdosProblems/432.lean`) asks how dense the sumset `A + B` can be when `A, B subseteq Nat` are infinite sets such that all elements of `A + B` are pairwise relatively prime.

The full problem (exact attainable asymptotic orders) remains open. This repository proves unconditionally in standalone Lean 4.37.1 (`import Init` only, zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`, standard axioms only):

- `Erdos432.erdos432_mod_avoidance`: for all `m >= 2`, distinct `a1, a2` in `A` with `a1 % m = a2 % m`, and any `b` in `B`, we have `(a1 + b) % m != 0`.
- `Erdos432.erdos432_parity_dichotomy`: for all infinite `A, B` with `A + B` pairwise coprime, one of `A, B` is 100% even and the other is 100% odd.
- `Erdos432.erdos432_sumset_all_odd`: every element of `A + B` is odd.
- `Erdos432.erdos432_counting_le_primeCount`: for all `n >= 2` and any duplicate-free list `L` of elements of `A + B` all `<= n`, `L.length <= primeCount n` (i.e., `|(A + B) cap [1, n]| <= pi(n)`).

## Proof Outline

1. Pigeonhole on any infinite set yields two distinct elements sharing a residue mod `m` (`m >= 2`); pairwise coprimality forbids their sum with any element of the other set from being divisible by `m`.
2. Applying this at `m = 2` forces every element of one set to be even and every element of the other set to be odd, so every element of `A + B` is odd.
3. Assigning each element `x >= 2` of `A + B` in `[1, n]` to one of its prime divisors gives an injection into odd primes `<= n` (`<= pi(n) - 1`). With at most one occurrence of `1`, the total count is at most `1 + (pi(n) - 1) = pi(n)`.

## Verification

Toolchain: Lean `4.37.1`.

```sh
lean -DautoImplicit=false Erdos432.lean
lean -DautoImplicit=false Erdos432ModRigidity.lean
lean -DautoImplicit=false Erdos432Residues.lean
shasum -a 256 -c SHA256SUMS.txt
```

Axiom audit output (`Erdos432.lean`):

- `Erdos432.erdos432_mod_avoidance`: `[propext, Classical.choice, Quot.sound]`
- `Erdos432.erdos432_parity_dichotomy`: `[propext, Classical.choice, Quot.sound]`
- `Erdos432.erdos432_sumset_all_odd`: `[propext, Classical.choice, Quot.sound]`
- `Erdos432.erdos432_counting_le_primeCount`: `[propext, Classical.choice, Quot.sound]`

No `sorry`, no `native_decide`, no custom axioms, no Mathlib, and no warnings.

## Additional File: `Erdos432ModRigidity.lean`

Zero-import Lean `4.37.1` companion proving general-`m` infinite-hit residue disjointness and mod-3 rigidity (`5/5` theorems strictly `[propext, Classical.choice, Quot.sound]`):

- `Erdos432.inf_residues_no_zero_sum`: for all `m >= 2`, no infinite-hit residues `r in A_inf(m)` and `s in B_inf(m)` satisfy `(r + s) % m = 0`.
- `Erdos432.disjoint_residue_count`: `|A_inf(m)| + |B_inf(m)| <= m` for all `m >= 2`.
- `Erdos432.erdos432_eventual_opposite_parity`: all sufficiently large elements of `A` have the same parity `p`, and all sufficiently large elements of `B` have parity `1 - p`.
- `Erdos432.erdos432_eventual_mod_three`: at least one of `A` or `B` is eventually constant modulo `3`.
- `Erdos432.exists_prime_factor`: every `x >= 2` has a prime factor `p <= x`.

## Additional File: `Erdos432Residues.lean`

Standalone Lean `4.37.1` companion (`import Init` only, zero Mathlib, zero `Std` imports, `5/5` theorems strictly `[propext, Classical.choice, Quot.sound]`):

- `Erdos432Residues.erdos432_no_zero_in_sumset`: `0` cannot lie in `A + B` when `A, B` are infinite with pairwise coprime sumset.
- `Erdos432Residues.erdos432_not_both_parities`: `A` cannot contain both parities whenever `B` is infinite (does not require `A` infinite).
- `Erdos432Residues.erdos432_no_full_mod_m`: no summand covering every residue mod `m >= 2` with multiplicity `>= 2` when the other is nonempty.
- `Erdos432Residues.erdos432_no_nonzero_mod_inf`: no summand covering every nonzero residue mod infinitely many `m` with multiplicity `>= 2` when the other is infinite (rules out odd primes and similar sets).
- `Erdos432Residues.erdos432_counting_le_primeCount_sub_one`: for all `n >= 2` and any duplicate-free list `L` of elements of `A + B` all `<= n` with `1` not in `L`, `L.length + 1 <= primeCount n` (i.e., `|(A + B) cap [2, n]| <= pi(n) - 1`).

## License

MIT. See [LICENSE](LICENSE).
