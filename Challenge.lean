module

public import Mathlib

public section

/-!
# Divergent-Reciprocal Multiplicative Supports, Binary Quadratic Norm Forms, Parity-Flip Criteria, and General-Base Smooth Divisible Gaps for Erdős Problem #257

This file states fifteen flagship partial theorems toward Erdős Problem #257
(Erdős 1948, 1968, 1988; Bloom `erdosproblems.com/257`) using **only standard Mathlib primitives**
(zero custom definitions), organized as three elementary irrationality engines together with
twelve concrete applications and corollaries across four theorem groups.

## Mathematical context and scope
For an infinite set `A ⊆ ℕ_{≥ 1}` and an integer base `b ≥ 2`, **Erdős Problem #257** asks
whether the Lambert subseries `∑_{n ∈ A} 1 / (2^n - 1)` (and more generally
`∑_{n ∈ A} 1 / (b^n - 1)`) is always irrational. Chowla (1947) and Erdős (1948) initiated the
elementary divisor-function method, with Erdős (1948) proving irrationality for the full series
`A = ℕ_{≥ 1}` in every integer base `b ≥ 2` and Erdős (1968) treating sparse pairwise-coprime /
reciprocal-summable supports. More recently, Luca & Tachiya (2014, *Int. J. Number Theory* 10,
Thm. 1.1) proved irrationality for all eventually periodic rational sequences in every base
`|q| > 1`; Duverney & Tachiya (2019, *Forum Math.* 31) established irrationality and linear
independence for squarefree/s-free Lambert series; Tao & Teräväinen (2025, `arXiv:2512.01739`)
proved irrationality for the prime support `A = ℙ` (`∑_{n ≥ 1} ω(n) / 2^n`) via analytic
correlation methods; and Will Cook (`PALOMAR-2026-10-21-000018`, `PALOMAR-2026-10-21-000020`,
Apache-2.0) formalized all-base irrationality for every infinite reciprocal-summable support
`∑_{n ∈ A} 1/n < ∞` along with weighted/cover/greedy extensions.

**This submission does NOT resolve Erdős Problem #257 in full generality.** Targeting elementary
proofs across large divergent-reciprocal (`∑_{n ∈ A} 1/n = ∞`) families at base 2 — including
zero-density multiplicative supports, positive-density periodic and squarefree AP supports, and
anti-multiplicative parity-flip supports — together with a general-base (`b ≥ 2`) smooth
divisible-gap criterion, it establishes fifteen machine-verified theorems:

1. **General `Q_D`-multiplicative invariance, eventually periodic sets, and squarefree APs
   (base 2, Theorems 1.2(a)–(c)):**
   - `irrational_of_prime_mod_one_invariant`: Master criterion via an elementary cyclotomic
     prime-window engine `Φ_D(4Du)` — for `D ≥ 1` and infinite `A ⊆ ℕ_{≥ 1}`, if
     `a ∈ A ↔ p * a ∈ A` for all primes `p ≡ 1 [MOD D]` with `¬ p ∣ a`, then
     `∑_{n ∈ A} 1 / (2^n - 1)` is irrational (`D = 1, A = ℕ_{≥ 1}` recovers Erdős 1948).
   - `irrational_of_eventually_periodic`: For `D ≥ 1`, `N₀ : ℕ`, and infinite `A ⊆ ℕ_{≥ 1}`
     satisfying `a ∈ A ↔ a + D ∈ A` for all `a ≥ N₀`, `∑_{n ∈ A} 1 / (2^n - 1)` is irrational
     (subsuming all infinite arithmetic progressions; independent elementary base-2 specialization
     of Luca & Tachiya 2014, Thm. 1.1; `A = D · ℕ_{≥ 1}` recovers Erdős 1948 at base `2^D`).
   - `irrational_squarefree_mod_ap`: For `D ≥ 1` and `r : ℕ`, whenever
     `{n ≥ 1 | Squarefree n ∧ n ≡ r [MOD D]}` is infinite, its base-2 Lambert subseries is
     irrational (`D = 1` recovers Duverney & Tachiya 2019).
2. **Zero-density divergent-reciprocal sums of two squares and binary quadratic norm forms
   (base 2, Theorems 1.3(a)–(g)):**
   - `irrational_sum_two_squares`: `∑_{n ≥ 1, n = a^2 + b^2} 1 / (2^n - 1)` is irrational
     (unweighted indicator support, contrasting with Chowla 1947's weighted `r(n)` series).
   - `irrational_norm_form_of_mod_one_rep`: For `k : ℕ` (effective domain `k ≥ 1`) and `D ≥ 1`,
     if every prime `p ≡ 1 [MOD D]` is represented as `u^2 + k v^2`, then the base-2 Lambert
     subseries over `{n ≥ 1 | ∃ x y, n = x^2 + k y^2}` is irrational.
   - `irrational_x2_add_2y2`, `irrational_x2_add_3y2`, `irrational_x2_add_4y2`: Explicit
     closed-form irrationality for `x^2 + 2y^2`, `x^2 + 3y^2`, and `x^2 + 4y^2`.
   - `irrational_norm_form_mod_ap`: For `k, D₀, D, r : ℕ` with `D ≥ 1`, `D₀ ∣ D` (effective
     domain `k ≥ 1`), prime representability `p ≡ 1 [MOD D₀] → ∃ u v, p = u^2 + k v^2`, and
     infinite support `{n ≥ 1 | n ≡ r [MOD D] ∧ ∃ x y, n = x^2 + k y^2}`, its base-2 Lambert
     subseries is irrational (specializing at `k = 1, D₀ = 4` to sums of two squares in infinite
     arithmetic progressions modulo `4m`, i.e., `4 ∣ D`).
   - `irrational_symmDiff_finite_norm_form`: For `k : ℕ` (effective domain `k ≥ 1`), `D ≥ 1`,
     prime representability `p ≡ 1 [MOD D] → ∃ u v, p = u^2 + k v^2`, and `A ⊆ ℕ_{≥ 1}` with
     `symmDiff A {n ≥ 1 | ∃ x y, n = x^2 + k y^2}` finite, `∑_{n ∈ A} 1 / (2^n - 1)` is
     irrational.
3. **Prime-exponent predicates, `S(Q_D)` monoids, modular exponent-divisibility supports, and
   cofinite prime parity-flip criteria (base 2, Theorems 1.4(a)–(d)):**
   - `irrational_prime_exp_pred_mod`: For `D ≥ 1`, `P : ℕ → ℕ → Prop` with `P p 0 ↔ P p 1` for
     all primes `p ≡ 1 [MOD D]`, and `R : Set ℕ`, whenever
     `{n ≥ 1 | n % D ∈ R ∧ ∀ q prime, P q (n.factorization q)}` is infinite, its base-2 Lambert
     subseries is irrational (subsuming Erdős 1948 at `D = 1, R = Set.univ, P ≡ True`, purely
     periodic Luca–Tachiya 2014 at `P ≡ True`, and `s`-free/squarefree Duverney–Tachiya 2019 at
     `D = 1, R = Set.univ, P q e := e < s` for `s ≥ 2`).
   - `irrational_primes_mod_one_monoid`: For every `D ≥ 1`, the multiplicative monoid
     `S(Q_D) = {n ≥ 1 | ∀ p prime, p ∣ n → p ≡ 1 [MOD D]}` (asymptotic density `0` for `D ≥ 3`,
     divergent reciprocal sum; `D = 1` recovers Erdős 1948) yields an irrational base-2 Lambert
     subseries.
   - `irrational_div_exp_mod_set`: For `D ≥ 1`, `k : ℕ`, and `Bad : Set ℕ` with `1 % D ∉ Bad`,
     `{n ≥ 1 | ∀ q prime, q % D ∈ Bad → k ∣ n.factorization q}` yields an irrational base-2
     Lambert subseries (recovering prime-avoidance sets at `k = 0`, `S(Q_D)` at
     `k = 0, Bad = {r | r ≠ 1 % D}`, sums of two squares at `D = 4, k = 2, Bad = {3}`, and
     Erdős 1948 at `Bad = ∅`).
   - `irrational_of_cofinite_prime_parity_flip`: Orthogonal anti-multiplicative parity-flip
     engine — for infinite `A ⊆ ℕ_{≥ 1}` and `N₀ : ℕ`, if `a ∈ A ↔ p * a ∉ A` for all primes
     `p ≥ N₀` with `¬ p ∣ a`, then `∑_{n ∈ A} 1 / (2^n - 1)` is irrational (immediately
     encompassing both `ω(n)` even/odd and Liouville `Ω(n)` even/odd supports).
4. **General-base (`b ≥ 2`) `P`-smooth divisible-gap criterion (Theorem 1.5):**
   - `irrational_base_b_of_smooth_divisible_gaps`: For integer base `b ≥ 2`, finite prime set `P`,
     `B : Set ℕ` (effective domain `0 ∉ B`), and infinite `A ⊆ ℕ_{≥ 1}` with
     `A ⊆ B ∪ S(P)` (where `S(P) = {n ≥ 1 | ∀ p prime, p ∣ n → p ∈ P}`), if for every `K : ℕ`
     there exist `M, m, W : ℕ` with `3 ≤ M`, `2 ≤ m`, `(∏ p ∈ P, p)^m ∣ M`,
     `∀ n ∈ B, n ≤ M + W → n ∣ M`, and `K * (M + min W (2^m - 1) + 2) < b ^ (min W (2^m - 1))`,
     then `∑_{n ∈ A} 1 / (b^n - 1)` is irrational.

All fifteen theorems are stated directly in Mathlib primitives (`Irrational`, `tsum`, `Nat.Prime`,
`Nat.ModEq`, `Squarefree`, `Nat.factorization`, `symmDiff`, `Finset.prod`) with zero custom
definitions. Dedicated reciprocal-summable criteria (previously formalized on Palomar by W. Cook,
`PALOMAR-2026-10-21-000018` and `PALOMAR-2026-10-21-000020`, inspected for technique inspiration
only with zero copied code) are omitted from `comparator.json`; however, general-base Theorem 1.5
accepts both reciprocal-summable subcases (e.g., `B = ∅, A ⊆ S(P)`, overlapping Cook's entries)
and divergent-reciprocal supports (e.g., upper-density-1 block sets `B_blk ∪ S(P)`) outside
reciprocal-summable criteria. Likewise, `D = 1` / `A = D · ℕ_{≥ 1}` inside Theorems 1.2(a)–(b)
and 1.4(b)–(c) recover Erdős (1948), Theorem 1.2(b) independently reproves a base-2 case of
Luca & Tachiya (2014, Thm. 1.1), and `D = 1` inside Theorem 1.2(c) recovers Duverney & Tachiya
(2019). Wider literature priority outside the cited references is unknown.
-/

namespace Erdos257

/-- **Theorem 1.2(a) (Master `Q_D`-multiplicative invariance criterion, base 2):**
If `D ≥ 1`, `A ⊆ ℕ_{≥ 1}` is infinite, and `a ∈ A ↔ p * a ∈ A` for every prime `p ≡ 1 [MOD D]`
and every `a` not divisible by `p`, then `∑_{n ∈ A} 1 / (2^n - 1)` is irrational. -/
theorem irrational_of_prime_mod_one_invariant (D : ℕ) (hD : 1 ≤ D) (A : Set ℕ)
    (hAsub : A ⊆ Set.Ici 1) (hAinf : A.Infinite)
    (hinv : ∀ p, p.Prime → p ≡ 1 [MOD D] → ∀ a, ¬ p ∣ a → (a ∈ A ↔ p * a ∈ A)) :
    Irrational (∑' n : A, (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  sorry

/-- **Theorem 1.2(b) (Eventually periodic supports, base 2):**
If `D ≥ 1`, `N₀ : ℕ`, and `A ⊆ ℕ_{≥ 1}` is infinite and satisfies `a ∈ A ↔ a + D ∈ A` for all
`a ≥ N₀`, then `∑_{n ∈ A} 1 / (2^n - 1)` is irrational. (Independent elementary base-2
specialization of Luca & Tachiya 2014, Thm. 1.1.) -/
theorem irrational_of_eventually_periodic (D N₀ : ℕ) (hD : 1 ≤ D) (A : Set ℕ)
    (hAsub : A ⊆ Set.Ici 1) (hAinf : A.Infinite)
    (hper : ∀ a, N₀ ≤ a → (a ∈ A ↔ a + D ∈ A)) :
    Irrational (∑' n : A, (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  sorry

/-- **Theorem 1.2(c) (Squarefree integers in an arithmetic progression, base 2):**
If `D ≥ 1` and `{n ≥ 1 | Squarefree n ∧ n ≡ r [MOD D]}` is infinite, then its base-2 Lambert
subseries is irrational (`D = 1` recovers Duverney & Tachiya 2019). -/
theorem irrational_squarefree_mod_ap (D r : ℕ) (hD : 1 ≤ D)
    (hinf : {n : ℕ | 1 ≤ n ∧ Squarefree n ∧ n ≡ r [MOD D]}.Infinite) :
    Irrational
      (∑' n : {n : ℕ | 1 ≤ n ∧ Squarefree n ∧ n ≡ r [MOD D]},
        (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  sorry

/-- **Theorem 1.3(a) (Sums of two squares, base 2):**
The base-2 Lambert subseries over positive integers expressible as a sum of two squares
`n = a^2 + b^2` is irrational. -/
theorem irrational_sum_two_squares :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∃ a b : ℕ, n = a ^ 2 + b ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  sorry

/-- **Theorem 1.3(b) (General binary quadratic norm form `x^2 + k y^2`, base 2):**
If `D ≥ 1` and every prime `p ≡ 1 [MOD D]` is representable as `u^2 + k v^2` (effective domain
`k ≥ 1`), then the base-2 Lambert subseries over `{n ≥ 1 | ∃ x y, n = x^2 + k y^2}` is
irrational. -/
theorem irrational_norm_form_of_mod_one_rep (k D : ℕ) (hD : 1 ≤ D)
    (hrep : ∀ p, p.Prime → p ≡ 1 [MOD D] → ∃ u v : ℕ, p = u ^ 2 + k * v ^ 2) :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∃ x y : ℕ, n = x ^ 2 + k * y ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  sorry

/-- **Theorem 1.3(c) (Norm form `x^2 + 2y^2`, base 2):**
The base-2 Lambert subseries over `{n ≥ 1 | ∃ x y, n = x^2 + 2 y^2}` is irrational. -/
theorem irrational_x2_add_2y2 :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∃ x y : ℕ, n = x ^ 2 + 2 * y ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  sorry

/-- **Theorem 1.3(d) (Norm form `x^2 + 3y^2`, base 2):**
The base-2 Lambert subseries over `{n ≥ 1 | ∃ x y, n = x^2 + 3 y^2}` is irrational. -/
theorem irrational_x2_add_3y2 :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∃ x y : ℕ, n = x ^ 2 + 3 * y ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  sorry

/-- **Theorem 1.3(e) (Norm form `x^2 + 4y^2`, base 2):**
The base-2 Lambert subseries over `{n ≥ 1 | ∃ x y, n = x^2 + 4 y^2}` is irrational. -/
theorem irrational_x2_add_4y2 :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∃ x y : ℕ, n = x ^ 2 + 4 * y ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  sorry

/-- **Theorem 1.3(f) (Binary norm forms in arithmetic progressions, base 2):**
If `D ≥ 1`, `D₀ ∣ D`, every prime `p ≡ 1 [MOD D₀]` is representable as `u^2 + k v^2` (effective
domain `k ≥ 1`), and `{n ≥ 1 | n ≡ r [MOD D] ∧ ∃ x y, n = x^2 + k y^2}` is infinite, then its
base-2 Lambert subseries is irrational. -/
theorem irrational_norm_form_mod_ap (k D₀ D r : ℕ) (hD : 1 ≤ D) (hdvd : D₀ ∣ D)
    (hrep : ∀ p, p.Prime → p ≡ 1 [MOD D₀] → ∃ u v : ℕ, p = u ^ 2 + k * v ^ 2)
    (hinf : {n : ℕ | 1 ≤ n ∧ n ≡ r [MOD D] ∧ ∃ x y : ℕ, n = x ^ 2 + k * y ^ 2}.Infinite) :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ n ≡ r [MOD D] ∧ ∃ x y : ℕ, n = x ^ 2 + k * y ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  sorry

/-- **Theorem 1.3(g) (Finite symmetric-difference stability for binary norm forms, base 2):**
If `D ≥ 1`, every prime `p ≡ 1 [MOD D]` is representable as `u^2 + k v^2` (effective domain
`k ≥ 1`), `A ⊆ ℕ_{≥ 1}`, and `symmDiff A {n ≥ 1 | ∃ x y, n = x^2 + k y^2}` is finite, then
`∑_{n ∈ A} 1 / (2^n - 1)` is irrational. -/
theorem irrational_symmDiff_finite_norm_form (k D : ℕ) (hD : 1 ≤ D)
    (hrep : ∀ p, p.Prime → p ≡ 1 [MOD D] → ∃ u v : ℕ, p = u ^ 2 + k * v ^ 2)
    (A : Set ℕ) (hAsub : A ⊆ Set.Ici 1)
    (hfin : (symmDiff A {n : ℕ | 1 ≤ n ∧ ∃ x y : ℕ, n = x ^ 2 + k * y ^ 2}).Finite) :
    Irrational (∑' n : A, (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  sorry

/-- **Theorem 1.4(a) (Local prime-exponent predicates with modulus constraint, base 2):**
If `D ≥ 1`, `P : ℕ → ℕ → Prop` satisfies `P p 0 ↔ P p 1` for every prime `p ≡ 1 [MOD D]`, and
`{n ≥ 1 | n % D ∈ R ∧ ∀ q prime, P q (n.factorization q)}` is infinite, then its base-2 Lambert
subseries is irrational. -/
theorem irrational_prime_exp_pred_mod (D : ℕ) (hD : 1 ≤ D)
    (P : ℕ → ℕ → Prop) (R : Set ℕ)
    (hP1 : ∀ p, p.Prime → p ≡ 1 [MOD D] → (P p 0 ↔ P p 1))
    (hinf : ({n : ℕ | 1 ≤ n ∧ n % D ∈ R ∧ ∀ q, q.Prime → P q (n.factorization q)}).Infinite) :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ n % D ∈ R ∧ ∀ q, q.Prime → P q (n.factorization q)},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  sorry

/-- **Theorem 1.4(b) (Multiplicative monoid `S(Q_D)` of `p ≡ 1 [MOD D]` primes, base 2):**
For every `D ≥ 1`, the base-2 Lambert subseries over
`{n ≥ 1 | ∀ p prime, p ∣ n → p ≡ 1 [MOD D]}` is irrational. -/
theorem irrational_primes_mod_one_monoid (D : ℕ) (hD : 1 ≤ D) :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∀ p, p.Prime → p ∣ n → p ≡ 1 [MOD D]},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  sorry

/-- **Theorem 1.4(c) (Modular prime-exponent divisibility sets, base 2):**
For every `D ≥ 1`, `k : ℕ`, and `Bad ⊆ ℕ` with `1 % D ∉ Bad`, the base-2 Lambert subseries over
`{n ≥ 1 | ∀ q prime, q % D ∈ Bad → k ∣ n.factorization q}` is irrational. Setting `k = 0`
recovers prime-avoidance supports `{n ≥ 1 | ∀ q prime, q ∣ n → q % D ∉ Bad}`. -/
theorem irrational_div_exp_mod_set (D k : ℕ) (Bad : Set ℕ)
    (hD : 1 ≤ D) (h1 : 1 % D ∉ Bad) :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∀ q, q.Prime → q % D ∈ Bad → k ∣ n.factorization q},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  sorry

/-- **Theorem 1.4(d) (Cofinite prime parity-flip criterion, base 2):**
If `A ⊆ ℕ_{≥ 1}` is infinite and there exists `N₀ : ℕ` such that `a ∈ A ↔ p * a ∉ A` for all
primes `p ≥ N₀` with `¬ p ∣ a`, then `∑_{n ∈ A} 1 / (2^n - 1)` is irrational. -/
theorem irrational_of_cofinite_prime_parity_flip (A : Set ℕ)
    (hAsub : A ⊆ Set.Ici 1) (hAinf : A.Infinite) (N₀ : ℕ)
    (hflip : ∀ p, Nat.Prime p → N₀ ≤ p → ∀ a, ¬ p ∣ a → (a ∈ A ↔ p * a ∉ A)) :
    Irrational (∑' n : A, (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  sorry

/-- **Theorem 1.5 (General base-`b` `P`-smooth divisible-gap criterion):**
Let `b ≥ 2`, let `P` be a finite set of primes, let `B ⊆ ℕ` (effective domain `0 ∉ B`), and let
`A ⊆ ℕ_{≥ 1}` be infinite with `A ⊆ B ∪ {n ≥ 1 | ∀ p prime, p ∣ n → p ∈ P}`. If for every `K : ℕ`
there exist `M m W : ℕ` with `3 ≤ M`, `2 ≤ m`, `(∏ p ∈ P, p)^m ∣ M`,
`∀ n ∈ B, n ≤ M + W → n ∣ M`, and
`K * (M + min W (2^m - 1) + 2) < b ^ (min W (2^m - 1))`, then `∑_{n ∈ A} 1 / (b^n - 1)` is
irrational. -/
theorem irrational_base_b_of_smooth_divisible_gaps
    (A B : Set ℕ) (P : Finset ℕ) (b : ℕ) (hb : 2 ≤ b)
    (hP : ∀ p ∈ P, Nat.Prime p) (hpos : ∀ n ∈ A, 1 ≤ n) (hAinf : A.Infinite)
    (hsub : A ⊆ B ∪ {n : ℕ | 1 ≤ n ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → p ∈ P})
    (hgaps : ∀ K : ℕ, ∃ M m W : ℕ, 3 ≤ M ∧ 2 ≤ m ∧ (∏ p ∈ P, p) ^ m ∣ M ∧
      (∀ n ∈ B, n ≤ M + W → n ∣ M) ∧
      K * (M + min W (2 ^ m - 1) + 2) < b ^ (min W (2 ^ m - 1))) :
    Irrational (∑' n : A, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1)) := by
  sorry

end Erdos257
