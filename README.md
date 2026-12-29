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
shasum -a 256 -c SHA256SUMS.txt
```

Axiom audit output:

- `Erdos432.erdos432_mod_avoidance`: `[propext, Classical.choice, Quot.sound]`
- `Erdos432.erdos432_parity_dichotomy`: `[propext, Classical.choice, Quot.sound]`
- `Erdos432.erdos432_sumset_all_odd`: `[propext, Classical.choice, Quot.sound]`
- `Erdos432.erdos432_counting_le_primeCount`: `[propext, Classical.choice, Quot.sound]`

No `sorry`, no `native_decide`, no custom axioms, no Mathlib, and no warnings.

## License

MIT. See [LICENSE](LICENSE).
