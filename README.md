> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# MathOverflow 508509 (Lean 4.37.1)

Standalone, zero-import Lean `4.37.1` formalization targeting `google-deepmind/formal-conjectures#12828` (MathOverflow 508509: pairs `(a, p)` with `p` prime, `1 < a < p - 1`, and multiplicative order `5` modulo `p^2`).

Author: [@staccoverflow](https://x.com/staccoverflow)

## Contents

- `MO508509.lean` (`456` lines, `20,219` bytes, SHA256 `eae2bd09d3ec268637828762ea1af876bcbc64a7ae0b5e233d03ab2347427887`)
  - Zero imports (no Mathlib, no Std)
  - Zero `sorry`, zero `native_decide`, zero errors, zero warnings under `-DautoImplicit=false`

## Proved Theorems

1. `Mathoverflow508509.phi5_factor`: Exact identity `a^5 = (a - 1) * phi5 a + 1` for all `a >= 1`, where `phi5 a = a^4 + a^3 + a^2 + a + 1`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
2. `Mathoverflow508509.order5_iff_phi5_dvd`: For any prime `p` and `1 < a < p`, `p * p ∣ a^5 - 1 <-> p * p ∣ phi5 a`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
3. `Mathoverflow508509.fermat_little`: Self-contained proof of Fermat's Little Theorem (`a^(p - 1) % p = 1` for prime `p` and `1 <= a < p`).
   Axioms: `[propext, Classical.choice, Quot.sound]`.
4. `Mathoverflow508509.order5_forces_p_mod5`: Every prime `p` admitting `1 < a < p` with `p * p ∣ phi5 a` satisfies `p % 5 = 1`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
5. `Mathoverflow508509.known_pairs_ok`: Kernel-verified proof that `(3, 11)`, `(9, 11)`, and `(58, 131)` all satisfy the exact order-5 condition mod `p^2`, with `9 = 3^2`.
   Axioms: none (`0` axioms).
6. `Mathoverflow508509.checkLe200_ok` & `Mathoverflow508509.primes_le_200_covered`: Exhaustive kernel verification across all primes `p <= 200` with `p % 5 = 1` and all `1 < a < p - 1`, confirming only `(3, 11)`, `(9, 11)`, and `(58, 131)` satisfy `p * p ∣ phi5 a`.
   Axioms: `primes_le_200_covered` (`0` axioms), `checkP11..checkP101` (`0` axioms), `checkLe200_ok` (`[propext, Classical.choice, Quot.sound]`).

## Docstring Notes

The `.lean` file is kept byte-for-byte identical to the audited build:

- The header comment at line 20 mentions `order5_four_distinct_roots`, which is not included in this file.
- The header comment mentions `0` axioms next to `checkLe200_ok`; `checkLe200_ok` depends on `[propext, Classical.choice, Quot.sound]` (while `known_pairs_ok`, `checkP11..checkP101`, and `primes_le_200_covered` depend on `0` axioms).
- `isPrimeBool` checks divisors `d < 20` with `d * d <= p`, which is exact for all `p < 400` (and in particular all `p <= 200`).

## Honest Scope

This formalization proves the cyclotomic characterization `p^2 ∣ phi5 a`, the congruence `p ≡ 1 (mod 5)` via self-contained Fermat's Little Theorem, exact verification of `(3, 11)`, `(9, 11)`, and `(58, 131)`, and exhaustive kernel exclusion of all other pairs with `p <= 200`. An offline C++ sweep checked all `87,062` primes `p ≡ 1 (mod 5)` up to `5,000,000` with no fourth pair. Whether a fourth pair exists for `p > 5,000,000` remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO508509.lean
shasum -a 256 -c SHA256SUMS.txt
```
