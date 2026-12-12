module

public import Mathlib

public section

/-!
# Self-Contained Solution for Erdős Problem #257 Partial Results

Proves all fifteen public theorems under `namespace Erdos257` with zero `sorry`, zero `admit`,
zero `native_decide`, zero warnings under `-DwarningAsError=true`, and only Lean's three standard
axioms (`[propext, Quot.sound, Classical.choice]`). All internal proof machinery is marked
`private`, and all fifteen proofs are elementary (including prime existence `p ≡ 1 [MOD D]` via
the cyclotomic prime-window engine rather than analytic Dirichlet `L`-functions).
-/

namespace Erdos257


private lemma c1_two_pow_sub_one_pos {n : ℕ} (hn : 0 < n) : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn)
  linarith

private lemma c1_two_pow_sub_one_ge {n : ℕ} (hn : 0 < n) : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n - 1 := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

private lemma c1_lambert_term_le {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / ((2 : ℝ) ^ n - 1) ≤ 2 * ((1 / 2 : ℝ) ^ n) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := c1_two_pow_sub_one_pos hn
  have hge : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n - 1 := c1_two_pow_sub_one_ge hn
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have h1 : (1 : ℝ) / ((2 : ℝ) ^ n - 1) ≤ (1 : ℝ) / (2 : ℝ) ^ (n - 1) :=
    one_div_le_one_div_of_le hpow hge
  have h2 : (1 : ℝ) / (2 : ℝ) ^ (n - 1) = 2 * ((1 / 2 : ℝ) ^ n) := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, one_div, inv_pow, pow_succ]
      ring
  linarith

private lemma c1_summable_lambert_nat :
    Summable (fun n : ℕ => if 0 < n then (1 : ℝ) / ((2 : ℝ) ^ n - 1) else 0) := by
  have hdom : Summable (fun n : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_two).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hdom
  · split_ifs with h
    · exact div_nonneg (by norm_num) (le_of_lt (c1_two_pow_sub_one_pos h))
    · exact le_rfl
  · split_ifs with h
    · exact c1_lambert_term_le h
    · positivity

private noncomputable def c1_lambertTerm (n : ℕ) : ℝ :=
  if 0 < n then (1 : ℝ) / ((2 : ℝ) ^ n - 1) else 0

private lemma c1_summable_lambert_indicator (A : Set ℕ) :
    Summable (A.indicator c1_lambertTerm) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) c1_summable_lambert_nat
  · by_cases hA : n ∈ A
    · simp only [Set.indicator_of_mem hA, c1_lambertTerm]
      split_ifs with h0
      · exact div_nonneg (by norm_num) (le_of_lt (c1_two_pow_sub_one_pos h0))
      · exact le_rfl
    · simp only [Set.indicator_of_notMem hA, le_rfl]
  · by_cases hA : n ∈ A
    · simp only [Set.indicator_of_mem hA, c1_lambertTerm, le_rfl]
    · simp only [Set.indicator_of_notMem hA]
      split_ifs with h0
      · exact div_nonneg (by norm_num) (le_of_lt (c1_two_pow_sub_one_pos h0))
      · exact le_rfl

private lemma c1_tsum_subtype_eq_indicator (A : Set ℕ) :
    (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) =
      ∑' n : ℕ, A.indicator c1_lambertTerm n := by
  rw [tsum_subtype A (fun n : ℕ => (1 : ℝ) / ((2 : ℝ) ^ n - 1))]
  congr 1
  ext n
  by_cases hA : n ∈ A
  · simp only [Set.indicator_of_mem hA, c1_lambertTerm]
    by_cases h0 : 0 < n
    · simp only [h0, ↓reduceIte]
    · have hn0 : n = 0 := by omega
      subst hn0
      simp
  · simp only [Set.indicator_of_notMem hA]

private noncomputable def c3_divCount (A : Set ℕ) (m : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 m).filter (fun d => d ∈ A ∧ d ∣ m)).card

private lemma c3_divCount_le (A : Set ℕ) (m : ℕ) : c3_divCount A m ≤ m := by
  classical
  unfold c3_divCount
  calc ((Finset.Icc 1 m).filter (fun d => d ∈ A ∧ d ∣ m)).card
      ≤ (Finset.Icc 1 m).card := Finset.card_filter_le _ _
    _ = m := by simp

private lemma c3_divCount_zero (A : Set ℕ) : c3_divCount A 0 = 0 := by
  classical
  unfold c3_divCount
  simp

private lemma c3_divCount_pos_of_mem (A : Set ℕ) {n : ℕ} (hn : n ∈ A) (hpos : 0 < n) :
    0 < c3_divCount A n := by
  classical
  unfold c3_divCount
  rw [Finset.card_pos]
  refine ⟨n, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by omega, le_rfl⟩, hn, dvd_refl n⟩

private lemma c2_nat_le_pow_two_half (m : ℕ) : (m : ℝ) / (2 : ℝ) ^ m ≤ 4 * ((3 / 4 : ℝ) ^ m) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ hpow]
  have hr : (4 : ℝ) * ((3 / 4 : ℝ) ^ m) * (2 : ℝ) ^ m = 4 * ((3 / 2 : ℝ) ^ m) := by
    rw [mul_assoc, ← mul_pow]
    norm_num
  rw [hr]
  clear hpow hr
  induction m with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h2 : (4 : ℝ) * ((3 / 2 : ℝ) ^ k * (3 / 2 : ℝ)) =
        4 * (3 / 2 : ℝ) ^ k + 2 * (3 / 2 : ℝ) ^ k := by ring
    linarith

private lemma c2_summable_nat_div_pow_two :
    Summable (fun m : ℕ => (m : ℝ) / (2 : ℝ) ^ m) := by
  have hgeom : Summable (fun m : ℕ => (4 : ℝ) * ((3 / 4 : ℝ) ^ m)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun m => by positivity) c2_nat_le_pow_two_half hgeom

private lemma c3_summable_divCount (A : Set ℕ) :
    Summable (fun m : ℕ => (c3_divCount A m : ℝ) / (2 : ℝ) ^ m) := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) c2_summable_nat_div_pow_two
  exact div_le_div_of_nonneg_right (by exact_mod_cast c3_divCount_le A m) (by positivity)

private noncomputable def c4_divTerm (A : Set ℕ) (m n : ℕ) : ℝ := by
  classical
  exact if n ∈ A ∧ 0 < n ∧ 0 < m ∧ n ∣ m then (1 : ℝ) / (2 : ℝ) ^ m else 0

private lemma c4_divTerm_nonneg (A : Set ℕ) (m n : ℕ) : 0 ≤ c4_divTerm A m n := by
  classical
  unfold c4_divTerm
  split_ifs
  · positivity
  · exact le_rfl

private lemma c4_tsum_divTerm_over_n (A : Set ℕ) (m : ℕ) :
    (∑' n : ℕ, c4_divTerm A m n) = (c3_divCount A m : ℝ) / (2 : ℝ) ^ m := by
  classical
  by_cases hm : m = 0
  · subst hm
    simp [c4_divTerm, c3_divCount_zero]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hsupp : ∀ n ∉ Finset.Icc 1 m, c4_divTerm A m n = 0 := by
      intro n hn
      unfold c4_divTerm
      split_ifs with h
      · exfalso
        apply hn
        rw [Finset.mem_Icc]
        exact ⟨by omega, Nat.le_of_dvd hm_pos h.2.2.2⟩
      · rfl
    rw [tsum_eq_sum hsupp]
    unfold c4_divTerm c3_divCount
    have hsum : (∑ n ∈ Finset.Icc 1 m,
        if n ∈ A ∧ 0 < n ∧ 0 < m ∧ n ∣ m then (1 : ℝ) / (2 : ℝ) ^ m else 0) =
      ∑ n ∈ (Finset.Icc 1 m).filter (fun d => d ∈ A ∧ d ∣ m), (1 : ℝ) / (2 : ℝ) ^ m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn1 : 0 < n := by
        rw [Finset.mem_Icc] at hn
        omega
      by_cases hA : n ∈ A <;> by_cases hd : n ∣ m <;> simp [hA, hd, hn1, hm_pos]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one_div]

private lemma c4_summable_divTerm_over_n (A : Set ℕ) (m : ℕ) :
    Summable (fun n : ℕ => c4_divTerm A m n) := by
  classical
  refine summable_of_ne_finset_zero (s := Finset.Icc 1 m) (fun n hn => ?_)
  unfold c4_divTerm
  split_ifs with h
  · exfalso
    apply hn
    rw [Finset.mem_Icc]
    exact ⟨by omega, Nat.le_of_dvd h.2.2.1 h.2.2.2⟩
  · rfl

private lemma c5_summable_divCount_shift (A : Set ℕ) (N : ℕ) :
    Summable (fun k : ℕ => (c3_divCount A (N + k) : ℝ) / (2 : ℝ) ^ (N + k)) := by
  have hdom : Summable (fun k : ℕ => ((N + k : ℕ) : ℝ) / (2 : ℝ) ^ (N + k)) := by
    have hrew : (fun k : ℕ => ((N + k : ℕ) : ℝ) / (2 : ℝ) ^ (N + k)) =
        fun k : ℕ => ((N : ℝ) / (2 : ℝ) ^ N) * ((1 / 2 : ℝ) ^ k) +
          (1 / (2 : ℝ) ^ N) * ((k : ℝ) / (2 : ℝ) ^ k) := by
      ext k
      push_cast
      rw [pow_add, one_div, inv_pow]
      ring
    rw [hrew]
    exact (summable_geometric_two.mul_left _).add (c2_summable_nat_div_pow_two.mul_left _)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hdom
  exact div_le_div_of_nonneg_right (by exact_mod_cast c3_divCount_le A (N + k)) (by positivity)

private lemma c5_tsum_divCount_split (A : Set ℕ) (N : ℕ) :
    (∑' m : ℕ, (c3_divCount A m : ℝ) / (2 : ℝ) ^ m) =
      (∑ i ∈ Finset.range N, (c3_divCount A i : ℝ) / (2 : ℝ) ^ i) +
        ∑' k : ℕ, (c3_divCount A (N + k) : ℝ) / (2 : ℝ) ^ (N + k) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hstep := (c5_summable_divCount_shift A n).tsum_eq_zero_add
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    rw [hstep]
    simp only [add_zero]
    congr 1
    congr 1
    ext k
    have heq : n + (k + 1) = n + 1 + k := by omega
    rw [heq]

private lemma c5_summable_shifted_nat_div_pow_two (M L : ℕ) :
    Summable (fun k : ℕ => ((M + L + 1 + k : ℕ) : ℝ) / (2 : ℝ) ^ (L + 1 + k)) := by
  have hrew : (fun k : ℕ => ((M + L + 1 + k : ℕ) : ℝ) / (2 : ℝ) ^ (L + 1 + k)) =
      fun k : ℕ => (((M + L + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L + 1)) * ((1 / 2 : ℝ) ^ k) +
        (1 / (2 : ℝ) ^ (L + 1)) * ((k : ℝ) / (2 : ℝ) ^ k) := by
    ext k
    push_cast
    rw [pow_add, one_div, inv_pow]
    ring
  rw [hrew]
  exact (summable_geometric_two.mul_left _).add (c2_summable_nat_div_pow_two.mul_left _)

private lemma c5_summable_divCount_tail (A : Set ℕ) (M L : ℕ) :
    Summable (fun k : ℕ => (c3_divCount A (M + L + 1 + k) : ℝ) / (2 : ℝ) ^ (L + 1 + k)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (c5_summable_shifted_nat_div_pow_two M L)
  exact div_le_div_of_nonneg_right (by exact_mod_cast c3_divCount_le A (M + L + 1 + k)) (by positivity)

private lemma c2_lambert_geom_eq (n : ℕ) (hn : 0 < n) :
    (1 : ℝ) / ((2 : ℝ) ^ n - 1) = ∑' k : ℕ, ((1 : ℝ) / (2 : ℝ) ^ n) ^ (k + 1) := by
  have h2n : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by linarith
  have hr_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ n := by positivity
  have hr_lt : (1 : ℝ) / (2 : ℝ) ^ n < 1 := by
    rw [div_lt_one h2n_pos]
    exact h2n
  have hgeom := tsum_geometric_of_lt_one hr_nonneg hr_lt
  have hshift : (∑' k : ℕ, ((1 : ℝ) / (2 : ℝ) ^ n) ^ (k + 1)) =
      ((1 : ℝ) / (2 : ℝ) ^ n) * ∑' k : ℕ, ((1 : ℝ) / (2 : ℝ) ^ n) ^ k := by
    rw [← tsum_mul_left]
    congr 1
    ext k
    ring
  rw [hshift, hgeom]
  have hsub : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
  have h1sub : 1 - (1 : ℝ) / (2 : ℝ) ^ n ≠ 0 := by linarith
  field_simp

private lemma c2_summable_divTerm_prod (A : Set ℕ) :
    Summable (Function.uncurry (c4_divTerm A)) := by
  change Summable (fun p : ℕ × ℕ => c4_divTerm A p.1 p.2)
  rw [summable_prod_of_nonneg (fun p => c4_divTerm_nonneg A p.1 p.2)]
  refine ⟨fun m => c4_summable_divTerm_over_n A m, ?_⟩
  have hfun : (fun m : ℕ => ∑' n : ℕ, c4_divTerm A m n) =
      fun m : ℕ => (c3_divCount A m : ℝ) / (2 : ℝ) ^ m := by
    ext m
    exact c4_tsum_divTerm_over_n A m
  rw [hfun]
  exact c3_summable_divCount A

private noncomputable def c2_divTail (A : Set ℕ) (M : ℕ) : ℝ :=
  ∑' j : ℕ, (c3_divCount A (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)

private lemma c2_summable_divTail (A : Set ℕ) (M : ℕ) :
    Summable (fun j : ℕ => (c3_divCount A (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) := by
  have h := c5_summable_divCount_tail A M 0
  have heq : (fun j : ℕ => (c3_divCount A (M + 0 + 1 + j) : ℝ) / (2 : ℝ) ^ (0 + 1 + j)) =
      (fun j : ℕ => (c3_divCount A (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) := by
    ext j
    have h1 : M + 0 + 1 + j = M + 1 + j := by omega
    have h2 : 0 + 1 + j = j + 1 := by omega
    rw [h1, h2]
  rw [← heq]
  exact h

private lemma c2_two_pow_mul_tsum_divCount (A : Set ℕ) (M : ℕ) :
    (2 : ℝ) ^ M * (∑' m : ℕ, (c3_divCount A m : ℝ) / (2 : ℝ) ^ m) =
      ((∑ i ∈ Finset.range (M + 1), c3_divCount A i * 2 ^ (M - i) : ℕ) : ℝ) +
        c2_divTail A M := by
  rw [c5_tsum_divCount_split A (M + 1), mul_add]
  congr 1
  · rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ i * (2 : ℝ) ^ (M - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    have h2i : (2 : ℝ) ^ i ≠ 0 := by positivity
    rw [hpow]
    field_simp
  · unfold c2_divTail
    rw [← tsum_mul_left]
    congr 1
    ext j
    have hpow : (2 : ℝ) ^ (M + 1 + j) = (2 : ℝ) ^ M * (2 : ℝ) ^ (j + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
    have h2j : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    rw [hpow]
    field_simp

private lemma c2_divTail_succ (B : Set ℕ) (M : ℕ) :
    c2_divTail B M = (c3_divCount B (M + 1) : ℝ) / 2 + c2_divTail B (M + 1) / 2 := by
  unfold c2_divTail
  rw [(c2_summable_divTail B M).tsum_eq_zero_add]
  congr 1
  · simp
  · rw [← tsum_div_const]
    congr 1
    ext j
    have h1 : M + 1 + (j + 1) = M + 1 + 1 + j := by omega
    rw [h1, pow_succ, div_div]

private lemma c4_divTail_zero_eq_tsum (A : Set ℕ) :
    c2_divTail A 0 = ∑' m : ℕ, (c3_divCount A m : ℝ) / (2 : ℝ) ^ m := by
  have h := c2_two_pow_mul_tsum_divCount A 0
  simp only [pow_zero, one_mul, Finset.range_one, Finset.sum_singleton, c3_divCount_zero,
    zero_mul, Nat.cast_zero, zero_add] at h
  exact h.symm

private lemma c4_tsum_inv_two_pow_mul (g : ℕ) (hg : 0 < g) :
    (∑' k : ℕ, (1 : ℝ) / (2 : ℝ) ^ ((k + 1) * g)) = 1 / ((2 : ℝ) ^ g - 1) := by
  rw [c2_lambert_geom_eq g hg]
  congr 1
  ext k
  rw [one_div, one_div, inv_pow, ← pow_mul, mul_comm]

private lemma c12_tsum_divTerm_over_m (A : Set ℕ) (n : ℕ) :
    (∑' m : ℕ, c4_divTerm A m n) = A.indicator c1_lambertTerm n := by
  by_cases hA : n ∈ A
  · by_cases hn : 0 < n
    · rw [Set.indicator_of_mem hA]
      unfold c1_lambertTerm
      rw [ite_eq_left hn, ← c4_tsum_inv_two_pow_mul n hn]
      have hinj : Function.Injective (fun k : ℕ => (k + 1) * n) := by
        intro k1 k2 h
        have h' : k1 + 1 = k2 + 1 := Nat.eq_of_mul_eq_mul_right hn h
        omega
      have hsupp : Function.support (fun m : ℕ => c4_divTerm A m n) ⊆
          Set.range (fun k : ℕ => (k + 1) * n) := by
        intro m hm
        simp only [Function.mem_support, ne_eq] at hm
        unfold c4_divTerm at hm
        by_cases hc : n ∈ A ∧ 0 < n ∧ 0 < m ∧ n ∣ m
        · rcases hc.2.2.2 with ⟨q, hq⟩
          have hq_pos : 0 < q := by
            rcases Nat.eq_zero_or_pos q with rfl | hqp
            · simp only [mul_zero] at hq; omega
            · exact hqp
          refine ⟨q - 1, ?_⟩
          dsimp only
          have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq_pos
          rw [hq1, mul_comm, ← hq]
        · rw [ite_eq_right hc] at hm
          exact False.elim (hm rfl)
      rw [← hinj.tsum_eq hsupp]
      congr 1
      funext k
      unfold c4_divTerm
      rw [ite_eq_left ⟨hA, hn, Nat.mul_pos (Nat.succ_pos k) hn, dvd_mul_left n (k + 1)⟩]
    · rw [Set.indicator_of_mem hA]
      unfold c1_lambertTerm
      rw [ite_eq_right hn]
      have hzero : ∀ m : ℕ, c4_divTerm A m n = 0 := by
        intro m; unfold c4_divTerm; rw [ite_eq_right (fun h => hn h.2.1)]
      simp only [hzero, tsum_zero]
  · rw [Set.indicator_of_notMem hA]
    have hzero : ∀ m : ℕ, c4_divTerm A m n = 0 := by
      intro m; unfold c4_divTerm; rw [ite_eq_right (fun h => hA h.1)]
    simp only [hzero, tsum_zero]

private lemma c13_lambert_tsum_eq_divTail_zero (A : Set ℕ) :
    (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) = c2_divTail A 0 := by
  rw [c1_tsum_subtype_eq_indicator]
  simp_rw [← c12_tsum_divTerm_over_m A]
  have hprod := c2_summable_divTerm_prod A
  have hm : ∀ m, Summable (fun n => c4_divTerm A m n) := fun m => c4_summable_divTerm_over_n A m
  have hn : ∀ n, Summable (fun m => c4_divTerm A m n) := fun n =>
    hprod.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  have hcomm := Summable.tsum_comm' hprod hm hn
  rw [hcomm]
  simp_rw [c4_tsum_divTerm_over_n A]
  rw [c4_divTail_zero_eq_tsum]

private lemma c19_divCount_mono {R₁ R₂ : Set ℕ} (hsub : R₁ ⊆ R₂) (m : ℕ) :
    c3_divCount R₁ m ≤ c3_divCount R₂ m := by
  classical
  unfold c3_divCount
  apply Finset.card_le_card
  intro d hd
  simp only [Finset.mem_filter] at hd ⊢
  exact ⟨hd.1, ⟨hsub hd.2.1, hd.2.2⟩⟩

private lemma c20_nat_le_two_mul_three_halves_pow (n : ℕ) :
    (n : ℝ) ≤ 2 * ((3 : ℝ) / 2) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ k := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

private lemma c20_divTail_summable (R : Set ℕ) (M : ℕ) :
    Summable (fun k : ℕ => (c3_divCount R (M + 1 + k) : ℝ) / (2 : ℝ) ^ (k + 1)) := by
  have hgeom : Summable (fun k : ℕ => (((M : ℝ) + 3) / 2) * ((3 : ℝ) / 4) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
  have hc : (c3_divCount R (M + 1 + k) : ℝ) ≤ ((M + 1 + k : ℕ) : ℝ) := by
    exact_mod_cast c3_divCount_le R (M + 1 + k)
  have hk : ((k + 1 : ℕ) : ℝ) ≤ 2 * ((3 : ℝ) / 2) ^ (k + 1) :=
    c20_nat_le_two_mul_three_halves_pow (k + 1)
  have hM : (M : ℝ) ≤ (M : ℝ) * ((3 : ℝ) / 2) ^ k :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hnum : (c3_divCount R (M + 1 + k) : ℝ) ≤ ((M : ℝ) + 3) * ((3 : ℝ) / 2) ^ k := by
    push_cast at hc hk
    rw [pow_succ] at hk
    linarith
  have hdiv : ((c3_divCount R (M + 1 + k) : ℝ)) / (2 : ℝ) ^ (k + 1) ≤
      (((M : ℝ) + 3) * ((3 : ℝ) / 2) ^ k) / (2 : ℝ) ^ (k + 1) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  have heq : (((M : ℝ) + 3) * ((3 : ℝ) / 2) ^ k) / (2 : ℝ) ^ (k + 1) =
      (((M : ℝ) + 3) / 2) * ((3 : ℝ) / 4) ^ k := by
    have h34 : ((3 : ℝ) / 4) ^ k = ((3 : ℝ) / 2) ^ k / (2 : ℝ) ^ k := by
      rw [← div_pow]; norm_num
    rw [h34, pow_succ]
    ring
  linarith

private lemma c20_divTail_mono {R₁ R₂ : Set ℕ} (hsub : R₁ ⊆ R₂) (M : ℕ) :
    c2_divTail R₁ M ≤ c2_divTail R₂ M := by
  unfold c2_divTail
  refine Summable.tsum_le_tsum (fun k => ?_) (c20_divTail_summable R₁ M) (c20_divTail_summable R₂ M)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast c19_divCount_mono hsub (M + 1 + k)

private lemma c23_divTail_ge_inv_two_pow_of_dvd (R : Set ℕ) (M k a : ℕ)
    (hk : 1 ≤ k) (haR : a ∈ R) (hapos : 1 ≤ a) (hdvd : a ∣ M + k) :
    (1 : ℝ) / (2 : ℝ) ^ k ≤ c2_divTail R M := by
  classical
  have hj_eq : M + 1 + (k - 1) = M + k := by omega
  have hk_eq : k - 1 + 1 = k := by omega
  have ha_le : a ≤ M + k := Nat.le_of_dvd (by omega) hdvd
  have ha_mem : a ∈ {d ∈ Finset.Icc 1 (M + 1 + (k - 1)) | d ∈ R ∧ d ∣ M + 1 + (k - 1)} := by
    rw [hj_eq, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hapos, ha_le⟩, haR, hdvd⟩
  have hcard : 1 ≤ c3_divCount R (M + 1 + (k - 1)) := by
    simp only [c3_divCount]
    exact Finset.card_pos.mpr ⟨a, ha_mem⟩
  have hterm : (1 : ℝ) / (2 : ℝ) ^ k ≤
      (c3_divCount R (M + 1 + (k - 1)) : ℝ) / (2 : ℝ) ^ (k - 1 + 1) := by
    rw [hk_eq]
    have hcardR : (1 : ℝ) ≤ (c3_divCount R (M + 1 + (k - 1)) : ℝ) := by exact_mod_cast hcard
    exact div_le_div_of_nonneg_right hcardR (by positivity)
  have hle_tsum : (c3_divCount R (M + 1 + (k - 1)) : ℝ) / (2 : ℝ) ^ (k - 1 + 1) ≤
      c2_divTail R M := by
    simp only [c2_divTail]
    exact Summable.le_tsum (c20_divTail_summable R M) (k - 1) (fun i _ => by positivity)
  exact le_trans hterm hle_tsum

private def c25_smoothSet (P : Finset ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n → p ∈ P}

private lemma c28_card_ap_dvd_le (P c a : ℕ) (hcop : Nat.Coprime P c) :
    ((Finset.Icc (1 : ℕ) P).filter (fun u => a ∣ P * u + c)).card ≤
      if Nat.Coprime a P then P / a + 1 else 0 := by
  split_ifs with hcop_aP
  · set S := (Finset.Icc (1 : ℕ) P).filter (fun u => a ∣ P * u + c)
    by_cases hne : S.Nonempty
    · let u₀ := S.min' hne
      have hu₀_mem : u₀ ∈ S := Finset.min'_mem S hne
      have hu₀_dvd : a ∣ P * u₀ + c := (Finset.mem_filter.mp hu₀_mem).2
      have hsub_dvd : ∀ u ∈ S, a ∣ u - u₀ := by
        intro u hu
        have hu_le : u₀ ≤ u := Finset.min'_le S u hu
        have hu_dvd : a ∣ P * u + c := (Finset.mem_filter.mp hu).2
        have hEq : P * u + c = (P * u₀ + c) + P * (u - u₀) := by
          have : P * u₀ + P * (u - u₀) = P * u := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hu_le]
          omega
        have hPmul : a ∣ P * (u - u₀) := (Nat.dvd_add_right hu₀_dvd).mp (hEq ▸ hu_dvd)
        exact hcop_aP.dvd_of_dvd_mul_left hPmul
      have hcard : S.card ≤ (Finset.range (P / a + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun u => (u - u₀) / a) ?_ ?_
        · intro u hu
          simp only [Finset.mem_coe, Finset.mem_range]
          have hu_leP : u ≤ P := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2
          have hdiv_le : (u - u₀) / a ≤ P / a := Nat.div_le_div_right (by omega)
          omega
        · intro u₁ hu₁ u₂ hu₂ heq
          simp only [Finset.mem_coe] at hu₁ hu₂
          dsimp only at heq
          have hle₁ : u₀ ≤ u₁ := Finset.min'_le S u₁ hu₁
          have hle₂ : u₀ ≤ u₂ := Finset.min'_le S u₂ hu₂
          have hd₁ : a * ((u₁ - u₀) / a) = u₁ - u₀ := Nat.mul_div_cancel' (hsub_dvd u₁ hu₁)
          have hd₂ : a * ((u₂ - u₀) / a) = u₂ - u₀ := Nat.mul_div_cancel' (hsub_dvd u₂ hu₂)
          rw [heq] at hd₁
          omega
      simpa [Finset.card_range] using hcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ hu_dvd
    have hd_a : Nat.gcd a P ∣ a := Nat.gcd_dvd_left a P
    have hd_P : Nat.gcd a P ∣ P := Nat.gcd_dvd_right a P
    have hd_sum : Nat.gcd a P ∣ P * u + c := dvd_trans hd_a hu_dvd
    have hd_Pu : Nat.gcd a P ∣ P * u := dvd_mul_of_dvd_left hd_P u
    have hd_c : Nat.gcd a P ∣ c := (Nat.dvd_add_right hd_Pu).mp hd_sum
    have hd_one : Nat.gcd a P ∣ 1 := by
      have h := Nat.dvd_gcd hd_P hd_c
      rwa [hcop.gcd_eq_one] at h
    exact hcop_aP (Nat.eq_one_of_dvd_one hd_one)

private lemma c28_divisors_hyperbola_card_le (n M : ℕ) (hn : 0 < n) (hnM : n ≤ M * M) :
    (Nat.divisors n).card ≤ 2 * ((Finset.Icc (1 : ℕ) M).filter (fun a => a ∣ n)).card := by
  set T := (Finset.Icc (1 : ℕ) M).filter (fun a => a ∣ n)
  have hsplit : (Nat.divisors n).card =
      ((Nat.divisors n).filter (fun d => d ≤ M)).card +
      ((Nat.divisors n).filter (fun d => ¬ (d ≤ M))).card :=
    (Finset.card_filter_add_card_filter_not (fun d => d ≤ M)).symm
  have h1 : ((Nat.divisors n).filter (fun d => d ≤ M)).card ≤ T.card := by
    apply Finset.card_le_card
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, T] at hd ⊢
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd.1.1 hn, hd.2⟩, hd.1.1⟩
  have h2 : ((Nat.divisors n).filter (fun d => ¬ (d ≤ M))).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun d => n / d) ?_ ?_
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, T] at hd ⊢
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 hn
      have hd_le_n : d ≤ n := Nat.le_of_dvd hn hd.1.1
      have hq_pos : 1 ≤ n / d := Nat.div_pos hd_le_n hd_pos
      have hq_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hd.1.1
      have hq_le : n / d ≤ M := by
        by_contra hgt
        have h1' : M + 1 ≤ d := by omega
        have h2' : M + 1 ≤ n / d := by omega
        have hmul : (M + 1) * (M + 1) ≤ d * (n / d) := Nat.mul_le_mul h1' h2'
        rw [Nat.mul_div_cancel' hd.1.1] at hmul
        nlinarith
      exact ⟨⟨hq_pos, hq_le⟩, hq_dvd⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      dsimp only at heq
      have hmul₁ : d₁ * (n / d₁) = n := Nat.mul_div_cancel' hd₁.1.1
      have hmul₂ : d₂ * (n / d₂) = n := Nat.mul_div_cancel' hd₂.1.1
      have hq_pos : 0 < n / d₁ := Nat.div_pos (Nat.le_of_dvd hn hd₁.1.1) (Nat.pos_of_dvd_of_pos hd₁.1.1 hn)
      rw [← heq] at hmul₂
      exact Nat.eq_of_mul_eq_mul_right hq_pos (hmul₁.trans hmul₂.symm)
  omega

private lemma c28_harmonic_two_pow_le (B : ℕ) :
    (∑ a ∈ Finset.Icc (1 : ℕ) (2 ^ B), (1 : ℝ) / (a : ℝ)) ≤ (B : ℝ) + 1 := by
  induction B with
  | zero =>
    simp
  | succ B ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (B + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ B) ∪ Finset.Icc (2 ^ B + 1 : ℕ) (2 ^ (B + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      have h1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
      have h2 : 2 ^ B ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ B)
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ B)) (Finset.Icc (2 ^ B + 1 : ℕ) (2 ^ (B + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : ∑ a ∈ Finset.Icc (2 ^ B + 1 : ℕ) (2 ^ (B + 1)), (1 : ℝ) / (a : ℝ) ≤ 1 := by
      calc ∑ a ∈ Finset.Icc (2 ^ B + 1 : ℕ) (2 ^ (B + 1)), (1 : ℝ) / (a : ℝ)
          ≤ ∑ _a ∈ Finset.Icc (2 ^ B + 1 : ℕ) (2 ^ (B + 1)), (1 : ℝ) / ((2 ^ B : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro a ha
            simp only [Finset.mem_Icc] at ha
            have hpos : (0 : ℝ) < ((2 ^ B : ℕ) : ℝ) := by positivity
            have hle : ((2 ^ B : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 2 ^ B ≤ a)
            exact one_div_le_one_div_of_le hpos hle
        _ = ((Finset.Icc (2 ^ B + 1 : ℕ) (2 ^ (B + 1))).card : ℝ) * ((1 : ℝ) / ((2 ^ B : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 := by
            have hcard : (Finset.Icc (2 ^ B + 1 : ℕ) (2 ^ (B + 1))).card = 2 ^ B := by
              rw [Nat.card_Icc, Nat.pow_succ]
              omega
            rw [hcard]
            have hne : ((2 ^ B : ℕ) : ℝ) ≠ 0 := by positivity
            rw [mul_one_div_cancel hne]
    push_cast
    linarith

private lemma c28_divCount_Ici_one_eq_card_divisors (n : ℕ) (hn : 0 < n) :
    c3_divCount (Set.Ici 1) n = (Nat.divisors n).card := by
  classical
  unfold c3_divCount
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Ici, Nat.mem_divisors]
  constructor
  · rintro ⟨_, _, hd⟩
    exact ⟨hd, hn.ne'⟩
  · rintro ⟨hd, _⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hn
    exact ⟨⟨hd_pos, Nat.le_of_dvd hn hd⟩, hd_pos, hd⟩

private lemma c28_erdos48_coprime_divisors_avg (P c B : ℕ) (hP : 1 ≤ P) (hcop : Nat.Coprime P c)
    (hc : c ≤ 2 * P) (hPB : 2 * P ≤ 2 ^ B) :
    (∑ u ∈ Finset.Icc (1 : ℕ) P, ((Nat.divisors (P * u + c)).card : ℝ)) ≤
      (P : ℝ) * (2 * (B : ℝ) + 6) := by
  have hstep1 :
      (∑ u ∈ Finset.Icc (1 : ℕ) P, ((Nat.divisors (P * u + c)).card : ℝ)) ≤
        2 * ∑ u ∈ Finset.Icc (1 : ℕ) P,
          (((Finset.Icc (1 : ℕ) (2 * P)).filter (fun a => a ∣ P * u + c)).card : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u hu
    simp only [Finset.mem_Icc] at hu
    have hn_pos : 0 < P * u + c := by nlinarith
    have hn_le : P * u + c ≤ (2 * P) * (2 * P) := by nlinarith
    have hhyp := c28_divisors_hyperbola_card_le (P * u + c) (2 * P) hn_pos hn_le
    exact_mod_cast hhyp
  have hswap :
      (∑ u ∈ Finset.Icc (1 : ℕ) P,
        (((Finset.Icc (1 : ℕ) (2 * P)).filter (fun a => a ∣ P * u + c)).card : ℝ)) =
      ∑ a ∈ Finset.Icc (1 : ℕ) (2 * P),
        (((Finset.Icc (1 : ℕ) P).filter (fun u => a ∣ P * u + c)).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  have hstep2 :
      (∑ a ∈ Finset.Icc (1 : ℕ) (2 * P),
        (((Finset.Icc (1 : ℕ) P).filter (fun u => a ∣ P * u + c)).card : ℝ)) ≤
      (P : ℝ) * (∑ a ∈ Finset.Icc (1 : ℕ) (2 * P), (1 : ℝ) / (a : ℝ)) + 2 * (P : ℝ) := by
    have hbound :
        (∑ a ∈ Finset.Icc (1 : ℕ) (2 * P),
          (((Finset.Icc (1 : ℕ) P).filter (fun u => a ∣ P * u + c)).card : ℝ)) ≤
        ∑ a ∈ Finset.Icc (1 : ℕ) (2 * P), ((P : ℝ) * ((1 : ℝ) / (a : ℝ)) + 1) := by
      apply Finset.sum_le_sum
      intro a ha
      simp only [Finset.mem_Icc] at ha
      have hcard := c28_card_ap_dvd_le P c a hcop
      have hcard' : ((Finset.Icc (1 : ℕ) P).filter (fun u => a ∣ P * u + c)).card ≤ P / a + 1 := by
        split_ifs at hcard
        · exact hcard
        · exact le_trans hcard (Nat.zero_le _)
      have hcardR : (((Finset.Icc (1 : ℕ) P).filter (fun u => a ∣ P * u + c)).card : ℝ) ≤
          ((P / a : ℕ) : ℝ) + 1 := by exact_mod_cast hcard'
      have hdiv_le : ((P / a : ℕ) : ℝ) ≤ (P : ℝ) * ((1 : ℝ) / (a : ℝ)) := by
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha.1
        rw [mul_one_div, le_div_iff₀ ha_pos]
        exact_mod_cast Nat.div_mul_le_self P a
      linarith
    calc _ ≤ ∑ a ∈ Finset.Icc (1 : ℕ) (2 * P), ((P : ℝ) * ((1 : ℝ) / (a : ℝ)) + 1) := hbound
      _ = (P : ℝ) * (∑ a ∈ Finset.Icc (1 : ℕ) (2 * P), (1 : ℝ) / (a : ℝ)) +
            ((Finset.Icc (1 : ℕ) (2 * P)).card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (P : ℝ) * (∑ a ∈ Finset.Icc (1 : ℕ) (2 * P), (1 : ℝ) / (a : ℝ)) + 2 * (P : ℝ) := by
          have hcard : (Finset.Icc (1 : ℕ) (2 * P)).card = 2 * P := by
            rw [Nat.card_Icc]; omega
          rw [hcard]; push_cast; ring
  have hharm :
      (∑ a ∈ Finset.Icc (1 : ℕ) (2 * P), (1 : ℝ) / (a : ℝ)) ≤ (B : ℝ) + 1 := by
    have hsub : Finset.Icc (1 : ℕ) (2 * P) ⊆ Finset.Icc (1 : ℕ) (2 ^ B) :=
      Finset.Icc_subset_Icc_right hPB
    have hle :
        (∑ a ∈ Finset.Icc (1 : ℕ) (2 * P), (1 : ℝ) / (a : ℝ)) ≤
        ∑ a ∈ Finset.Icc (1 : ℕ) (2 ^ B), (1 : ℝ) / (a : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => by positivity)
    exact le_trans hle (c28_harmonic_two_pow_le B)
  have hP_nn : (0 : ℝ) ≤ (P : ℝ) := by positivity
  nlinarith

private lemma c28_erdos48_coprime_div_avg (P c B : ℕ) (hP : 1 ≤ P) (hcop : Nat.Coprime P c)
    (hc : c ≤ 2 * P) (hPB : 2 * P ≤ 2 ^ B) :
    (∑ u ∈ Finset.Icc (1 : ℕ) P, (c3_divCount (Set.Ici 1) (P * u + c) : ℝ)) ≤
      (P : ℝ) * (2 * (B : ℝ) + 6) := by
  have heq :
      (∑ u ∈ Finset.Icc (1 : ℕ) P, (c3_divCount (Set.Ici 1) (P * u + c) : ℝ)) =
      ∑ u ∈ Finset.Icc (1 : ℕ) P, ((Nat.divisors (P * u + c)).card : ℝ) := by
    apply Finset.sum_congr rfl
    intro u hu
    simp only [Finset.mem_Icc] at hu
    have hpos : 0 < P * u + c := by nlinarith
    rw [c28_divCount_Ici_one_eq_card_divisors _ hpos]
  rw [heq]
  exact c28_erdos48_coprime_divisors_avg P c B hP hcop hc hPB

private lemma c28_two_pow_mul_divTail_zero_sub (A : Set ℕ) (M : ℕ) :
    ∃ N : ℕ, (2 : ℝ) ^ M * c2_divTail A 0 - c2_divTail A M = (N : ℝ) := by
  induction M with
  | zero =>
    exact ⟨0, by simp⟩
  | succ M ih =>
    rcases ih with ⟨N, hN⟩
    refine ⟨2 * N + c3_divCount A (M + 1), ?_⟩
    have hsucc := c2_divTail_succ A M
    push_cast
    rw [pow_succ']
    linarith

private lemma c28_divTail_split_head_tail (A : Set ℕ) (M k : ℕ) :
    c2_divTail A M =
      (∑ j ∈ Finset.range k, (c3_divCount A (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) +
      c2_divTail A (M + k) / (2 : ℝ) ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [ih, Finset.sum_range_succ]
    have hsucc := c2_divTail_succ A (M + k)
    have hadd : M + (k + 1) = M + k + 1 := by omega
    have hadd2 : M + 1 + k = M + k + 1 := by omega
    rw [hadd, hadd2, hsucc, pow_succ]
    ring

private lemma c28_fract_divTail_of_head_int (A : Set ℕ) (M k N : ℕ)
    (hhead : (∑ j ∈ Finset.range k, (c3_divCount A (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) = (N : ℝ))
    (ht_nn : 0 ≤ c2_divTail A (M + k) / (2 : ℝ) ^ k)
    (ht_lt : c2_divTail A (M + k) / (2 : ℝ) ^ k < 1) :
    Int.fract (c2_divTail A M) = c2_divTail A (M + k) / (2 : ℝ) ^ k := by
  rw [c28_divTail_split_head_tail A M k, hhead, add_comm]
  have hcast : (N : ℝ) = ((N : ℤ) : ℝ) := by norm_cast
  rw [hcast, Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨ht_nn, ht_lt⟩

private lemma c28_two_pow_dvd_card_divisors_of_exact_primes (n : ℕ) (S : Finset ℕ) (hn : 0 < n)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ∣ n ∧ ¬ (p ^ 2 ∣ n)) :
    2 ^ S.card ∣ (Nat.divisors n).card := by
  rw [Nat.card_divisors hn.ne']
  have hsub : S ⊆ n.primeFactors := by
    intro p hp
    rcases hS p hp with ⟨hp_prime, hp_dvd, _⟩
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hn.ne'⟩
  have hprod : 2 ^ S.card = ∏ p ∈ S, (n.factorization p + 1) := by
    have hval : ∀ p ∈ S, n.factorization p + 1 = 2 := by
      intro p hp
      rcases hS p hp with ⟨hp_prime, hp_dvd, hp2_ndvd⟩
      have hge : 1 ≤ n.factorization p :=
        (hp_prime.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using hp_dvd)
      have hlt : ¬ (2 ≤ n.factorization p) := by
        intro h2
        exact hp2_ndvd ((hp_prime.pow_dvd_iff_le_factorization hn.ne').mpr h2)
      omega
    rw [Finset.prod_congr rfl hval, Finset.prod_const]
  rw [hprod]
  exact Finset.prod_dvd_prod_of_subset S n.primeFactors (fun p => n.factorization p + 1) hsub

private lemma c28_irrational_of_small_fract_divTail (A : Set ℕ)
    (h : ∀ q : ℕ, 1 ≤ q → ∃ M : ℕ,
      0 < Int.fract (c2_divTail A M) ∧ Int.fract (c2_divTail A M) < 1 / (q : ℝ)) :
    Irrational (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  rw [c13_lambert_tsum_eq_divTail_zero]
  intro ⟨r, hr⟩
  have hq : 1 ≤ r.den := r.pos
  rcases h r.den hq with ⟨M, hpos, hlt⟩
  rcases c28_two_pow_mul_divTail_zero_sub A M with ⟨N, hN⟩
  have hq_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast hq
  have hr_eq : (r.den : ℝ) * c2_divTail A 0 = (r.num : ℝ) := by
    rw [← hr, Rat.cast_def, mul_div_cancel₀ _ hq_pos.ne']
  set k : ℤ := ((2 ^ M : ℕ) : ℤ) * r.num - (r.den : ℤ) * (N : ℤ) - (r.den : ℤ) * ⌊c2_divTail A M⌋
  have hk_eq : (k : ℝ) = (r.den : ℝ) * Int.fract (c2_divTail A M) := by
    rw [Int.fract]
    simp only [k]
    push_cast
    have hmul : (r.den : ℝ) * ((2 : ℝ) ^ M * c2_divTail A 0 - c2_divTail A M) =
        (r.den : ℝ) * (N : ℝ) := congrArg ((r.den : ℝ) * ·) hN
    have hpow : (2 : ℝ) ^ M * (r.num : ℝ) = (r.den : ℝ) * ((2 : ℝ) ^ M * c2_divTail A 0) := by
      rw [← hr_eq]; ring
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    rw [hk_eq]
    exact mul_pos hq_pos hpos
  have hk_lt : (k : ℝ) < 1 := by
    rw [hk_eq]
    have hmul := mul_lt_mul_of_pos_left hlt hq_pos
    rwa [mul_one_div_cancel hq_pos.ne'] at hmul
  have hk_pos_int : (0 : ℤ) < k := by exact_mod_cast hk_pos
  have hk_lt_int : k < 1 := by exact_mod_cast hk_lt
  omega

private lemma c28_divTail_Ici_one_pos (M : ℕ) : 0 < c2_divTail (Set.Ici 1) M := by
  rw [c2_divTail_succ]
  have hd_pos : 1 ≤ c3_divCount (Set.Ici 1) (M + 1) := by
    rw [c28_divCount_Ici_one_eq_card_divisors (M + 1) (Nat.succ_pos M)]
    exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Nat.succ_ne_zero M)⟩
  have hterm : (0 : ℝ) < (c3_divCount (Set.Ici 1) (M + 1) : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (c3_divCount (Set.Ici 1) (M + 1) : ℝ) := by exact_mod_cast hd_pos
    linarith
  have htail_nn : 0 ≤ c2_divTail (Set.Ici 1) (M + 1) := by
    unfold c2_divTail
    exact tsum_nonneg (fun j => by positivity)
  linarith

private lemma c28_sum_range_linear_div_two_pow (M N : ℕ) :
    (∑ j ∈ Finset.range N, ((M + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)) =
      (M : ℝ) + 2 - ((M + N + 2 : ℕ) : ℝ) / (2 : ℝ) ^ N := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

private lemma c29_crt_prime_sq_system (n : ℕ) (p a : ℕ → ℕ)
    (hp : ∀ i < n, Nat.Prime (p i))
    (hinc : ∀ i j, i < j → j < n → p i < p j) :
    ∃ r < ∏ i ∈ Finset.range n, p i ^ 2, ∀ i < n, r ≡ a i [MOD p i ^ 2] := by
  induction n with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    intro i hi
    omega
  | succ n ih =>
    obtain ⟨r₀, _, hr₀⟩ :=
      ih (fun i hi => hp i (by omega)) (fun i j hij hjn => hinc i j hij (by omega))
    set M := ∏ i ∈ Finset.range n, p i ^ 2
    have hcop : Nat.Coprime M (p n ^ 2) := by
      refine Nat.Coprime.prod_left fun i hi => ?_
      have hin : i < n := Finset.mem_range.mp hi
      have hne : p i ≠ p n := ne_of_lt (hinc i n hin (Nat.lt_succ_self n))
      exact ((Nat.coprime_primes (hp i (by omega)) (hp n (Nat.lt_succ_self n))).mpr hne).pow 2 2
    let x := Nat.chineseRemainder hcop r₀ (a n)
    have hM_pos : 0 < M := Finset.prod_pos fun i hi =>
      pow_pos (hp i (by have := Finset.mem_range.mp hi; omega)).pos 2
    have hpn_pos : 0 < p n ^ 2 := pow_pos (hp n (Nat.lt_succ_self n)).pos 2
    have hprod_eq : ∏ i ∈ Finset.range (n + 1), p i ^ 2 = M * p n ^ 2 :=
      Finset.prod_range_succ (fun i => p i ^ 2) n
    refine ⟨x.1 % (M * p n ^ 2), ?_, ?_⟩
    · rw [hprod_eq]
      exact Nat.mod_lt _ (Nat.mul_pos hM_pos hpn_pos)
    · intro i hi
      by_cases hin : i < n
      · have hdvd1 : p i ^ 2 ∣ M :=
          Finset.dvd_prod_of_mem (fun j => p j ^ 2) (Finset.mem_range.mpr hin)
        have hdvd2 : p i ^ 2 ∣ M * p n ^ 2 := dvd_mul_of_dvd_left hdvd1 _
        have h1 : x.1 % (M * p n ^ 2) ≡ x.1 [MOD p i ^ 2] :=
          (Nat.mod_modEq x.1 (M * p n ^ 2)).of_dvd hdvd2
        have h2 : x.1 ≡ r₀ [MOD p i ^ 2] := x.2.1.of_dvd hdvd1
        exact (h1.trans h2).trans (hr₀ i hin)
      · have hi_eq : i = n := by omega
        subst hi_eq
        have hdvd2 : p i ^ 2 ∣ M * p i ^ 2 := dvd_mul_left _ _
        have h1 : x.1 % (M * p i ^ 2) ≡ x.1 [MOD p i ^ 2] :=
          (Nat.mod_modEq x.1 (M * p i ^ 2)).of_dvd hdvd2
        exact h1.trans x.2.2

private lemma c29_exists_prime_chain (k N : ℕ) :
    ∃ p : ℕ → ℕ, ∀ i < N, Nat.Prime (p i) ∧ 2 ^ (k + i) < p i ∧ p i ≤ 2 ^ (k + i + 1) := by
  induction N with
  | zero => exact ⟨fun _ => 2, by intro i hi; omega⟩
  | succ N ih =>
    rcases ih with ⟨p, hp⟩
    obtain ⟨q, hq_prime, hq_gt, hq_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (2 ^ (k + N)) (by positivity)
    refine ⟨fun i => if i < N then p i else q, ?_⟩
    intro i hi
    by_cases hlt : i < N
    · simp only [hlt, ↓reduceIte]
      exact hp i hlt
    · have hiN : i = N := by omega
      subst hiN
      simp only [lt_self_iff_false, ↓reduceIte]
      refine ⟨hq_prime, hq_gt, ?_⟩
      simpa [pow_succ'] using hq_le

private lemma c29_sixteen_mul_pow_five_lt_two_pow (k : ℕ) (hk : 30 ≤ k) :
    16 * k ^ 5 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h_exp : (k + 1) ^ 5 = k ^ 5 + 5 * k ^ 4 + 10 * k ^ 3 + 10 * k ^ 2 + 5 * k + 1 := by ring
    have h1 : 5 * k + 1 ≤ k ^ 2 := by nlinarith
    have h2 : 11 * k ^ 2 ≤ k ^ 3 := by nlinarith
    have h3 : 11 * k ^ 3 ≤ k ^ 4 := by nlinarith
    have h4 : 6 * k ^ 4 ≤ k ^ 5 := by nlinarith
    have hstep : (k + 1) ^ 5 ≤ 2 * k ^ 5 := by omega
    calc
      16 * (k + 1) ^ 5 ≤ 16 * (2 * k ^ 5) := Nat.mul_le_mul_left 16 hstep
      _ = 2 * (16 * k ^ 5) := by ring
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma c29_sum_inv_two_pow_succ_le_one (R : ℕ) :
    (∑ r ∈ Finset.range R, (1 : ℝ) / (2 : ℝ) ^ (r + 1)) ≤ 1 := by
  induction R with
  | zero => norm_num
  | succ R ih =>
    have hsum : ∀ n : ℕ, (∑ r ∈ Finset.range n, (1 : ℝ) / (2 : ℝ) ^ (r + 1)) =
        1 - (1 : ℝ) / (2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn, pow_succ]
        ring
    rw [hsum (R + 1)]
    have hpos : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ (R + 1) := by positivity
    linarith

private lemma c29_block_head_eq_nat (A : Set ℕ) (M k : ℕ)
    (hdvd : ∀ j < k, 2 ^ (j + 1) ∣ c3_divCount A (M + 1 + j)) :
    ∃ N : ℕ, (∑ j ∈ Finset.range k, (c3_divCount A (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) = (N : ℝ) := by
  refine ⟨∑ j ∈ Finset.range k, c3_divCount A (M + 1 + j) / 2 ^ (j + 1), ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := Finset.mem_range.mp hj
  obtain ⟨q, hq⟩ := hdvd j hjk
  have h2ne : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
  have hdiv : (2 ^ (j + 1) * q) / 2 ^ (j + 1) = q :=
    Nat.mul_div_right q (by positivity)
  rw [hq, hdiv]
  push_cast
  field_simp [h2ne]

private lemma c29_prod_prime_chain_bounds (k N : ℕ) (p : ℕ → ℕ)
    (hp : ∀ i < N, Nat.Prime (p i) ∧ 2 ^ (k + i) < p i ∧ p i ≤ 2 ^ (k + i + 1)) :
    let P := ∏ i ∈ Finset.range N, p i ^ 2
    let B := Nat.log 2 (2 * P) + 1
    1 ≤ P ∧ 2 * P ≤ 2 ^ B ∧ 2 ^ B ≤ 4 * P ∧ B ≤ 2 * N * (k + N) + 2 := by
  intro P B
  have hP_pos : 0 < P := Finset.prod_pos fun i hi =>
    pow_pos (hp i (Finset.mem_range.mp hi)).1.pos 2
  have h1 : 1 ≤ P := hP_pos
  have h2 : 2 * P ≤ 2 ^ B :=
    le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * P))
  have h3 : 2 ^ B ≤ 4 * P := by
    have hlog := Nat.pow_log_le_self 2 (show 2 * P ≠ 0 by omega)
    have hB : 2 ^ B = 2 * 2 ^ Nat.log 2 (2 * P) := by
      dsimp [B]
      rw [pow_succ']
    omega
  have hP_le : P ≤ 2 ^ (2 * N * (k + N)) := by
    have hterm : ∀ i ∈ Finset.range N, p i ^ 2 ≤ 2 ^ (2 * (k + N)) := by
      intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      have hpi : p i ≤ 2 ^ (k + N) :=
        le_trans (hp i hiN).2.2 (Nat.pow_le_pow_right (by decide) (by omega))
      calc
        p i ^ 2 ≤ (2 ^ (k + N)) ^ 2 := Nat.pow_le_pow_left hpi 2
        _ = 2 ^ ((k + N) * 2) := (pow_mul 2 (k + N) 2).symm
        _ = 2 ^ (2 * (k + N)) := by ring_nf
    calc
      P ≤ ∏ _i ∈ Finset.range N, 2 ^ (2 * (k + N)) := Finset.prod_le_prod hterm
      _ = (2 ^ (2 * (k + N))) ^ N := by simp
      _ = 2 ^ (2 * (k + N) * N) := (pow_mul 2 _ N).symm
      _ = 2 ^ (2 * N * (k + N)) := by ring_nf
  have h2P_le : 2 * P ≤ 2 ^ (2 * N * (k + N) + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 hP_le
  have hlog_le : Nat.log 2 (2 * P) ≤ 2 * N * (k + N) + 1 := by
    calc
      Nat.log 2 (2 * P) ≤ Nat.log 2 (2 ^ (2 * N * (k + N) + 1)) := Nat.log_mono_right h2P_le
      _ = 2 * N * (k + N) + 1 := Nat.log_pow (by decide : 1 < 2) _
  exact ⟨h1, h2, h3, by dsimp [B]; omega⟩

private lemma c29_divTail_Ici_one_le (M : ℕ) : c2_divTail (Set.Ici 1) M ≤ (M : ℝ) + 2 := by
  have hterm : ∀ j : ℕ,
      (c3_divCount (Set.Ici 1) (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)
        ≤ ((M + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1) := by
    intro j
    have hn : 0 < M + 1 + j := by omega
    rw [c28_divCount_Ici_one_eq_card_divisors _ hn]
    have hsub : Nat.divisors (M + 1 + j) ⊆ Finset.Icc 1 (M + 1 + j) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      rw [Finset.mem_Icc]
      exact ⟨Nat.pos_of_dvd_of_pos hd.1 hn, Nat.le_of_dvd hn hd.1⟩
    have hcard : (Nat.divisors (M + 1 + j)).card ≤ M + 1 + j := by
      simpa using Finset.card_le_card hsub
    have hcardR : ((Nat.divisors (M + 1 + j)).card : ℝ) ≤ ((M + 1 + j : ℕ) : ℝ) := by
      exact_mod_cast hcard
    exact div_le_div_of_nonneg_right hcardR (by positivity)
  have hpart : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, (c3_divCount (Set.Ici 1) (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1))
        ≤ (M : ℝ) + 2 := by
    intro N
    calc
      (∑ j ∈ Finset.range N, (c3_divCount (Set.Ici 1) (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1))
        ≤ ∑ j ∈ Finset.range N, ((M + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (M : ℝ) + 2 - ((M + N + 2 : ℕ) : ℝ) / (2 : ℝ) ^ N :=
          c28_sum_range_linear_div_two_pow M N
      _ ≤ (M : ℝ) + 2 := by
          have hnn : (0 : ℝ) ≤ ((M + N + 2 : ℕ) : ℝ) / (2 : ℝ) ^ N := by positivity
          linarith
  have hsum : Summable (fun j : ℕ =>
      (c3_divCount (Set.Ici 1) (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) :=
    summable_of_sum_range_le (fun j => by positivity) hpart
  exact hsum.tsum_le_of_sum_range_le hpart

private lemma c29_erdos48_near_tail_exists_u (k P B R r₀ : ℕ)
    (hP : 1 ≤ P) (hPB : 2 * P ≤ 2 ^ B)
    (hcop : ∀ r < R, Nat.Coprime P (r₀ + k + 1 + r))
    (hc : r₀ + k + 1 + R ≤ 2 * P) :
    ∃ u ∈ Finset.Icc (1 : ℕ) P,
      (∑ r ∈ Finset.range R,
        (c3_divCount (Set.Ici 1) (P * u + r₀ + k + 1 + r) : ℝ) / (2 : ℝ) ^ (r + 1))
      ≤ 2 * (B : ℝ) + 6 := by
  have hne : (Finset.Icc (1 : ℕ) P).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hP⟩⟩
  have htot :
      (∑ u ∈ Finset.Icc (1 : ℕ) P, ∑ r ∈ Finset.range R,
        (c3_divCount (Set.Ici 1) (P * u + r₀ + k + 1 + r) : ℝ) / (2 : ℝ) ^ (r + 1))
      ≤ ∑ _u ∈ Finset.Icc (1 : ℕ) P, (2 * (B : ℝ) + 6) := by
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.range R,
        (∑ u ∈ Finset.Icc (1 : ℕ) P,
          (c3_divCount (Set.Ici 1) (P * u + r₀ + k + 1 + r) : ℝ) / (2 : ℝ) ^ (r + 1))
        ≤ ((P : ℝ) * (2 * (B : ℝ) + 6)) * ((1 : ℝ) / (2 : ℝ) ^ (r + 1)) := by
      intro r hr
      have hrR : r < R := Finset.mem_range.mp hr
      rw [← Finset.sum_div]
      have havg := c28_erdos48_coprime_div_avg P (r₀ + k + 1 + r) B hP (hcop r hrR) (by omega) hPB
      have heq : (∑ u ∈ Finset.Icc (1 : ℕ) P,
          (c3_divCount (Set.Ici 1) (P * u + r₀ + k + 1 + r) : ℝ)) =
          ∑ u ∈ Finset.Icc (1 : ℕ) P,
          (c3_divCount (Set.Ici 1) (P * u + (r₀ + k + 1 + r)) : ℝ) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 2
        omega
      rw [heq, mul_one_div]
      exact div_le_div_of_nonneg_right havg (by positivity)
    calc
      (∑ r ∈ Finset.range R, ∑ u ∈ Finset.Icc (1 : ℕ) P,
          (c3_divCount (Set.Ici 1) (P * u + r₀ + k + 1 + r) : ℝ) / (2 : ℝ) ^ (r + 1))
        ≤ ∑ r ∈ Finset.range R, ((P : ℝ) * (2 * (B : ℝ) + 6)) * ((1 : ℝ) / (2 : ℝ) ^ (r + 1)) :=
          Finset.sum_le_sum hinner
      _ = ((P : ℝ) * (2 * (B : ℝ) + 6)) * ∑ r ∈ Finset.range R, (1 : ℝ) / (2 : ℝ) ^ (r + 1) := by
          rw [← Finset.mul_sum]
      _ ≤ ((P : ℝ) * (2 * (B : ℝ) + 6)) * 1 := by
          exact mul_le_mul_of_nonneg_left (c29_sum_inv_two_pow_succ_le_one R) (by positivity)
      _ = ∑ _u ∈ Finset.Icc (1 : ℕ) P, (2 * (B : ℝ) + 6) := by
          simp only [mul_one, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  exact Finset.exists_le_of_sum_le hne htot

private def c29_tri (j : ℕ) : ℕ := j * (j + 1) / 2

private lemma c29_tri_succ (j : ℕ) : c29_tri (j + 1) = c29_tri j + (j + 1) := by
  unfold c29_tri
  have h : (j + 1) * (j + 1 + 1) = j * (j + 1) + (j + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by decide)]

private lemma c29_tri_mono {a b : ℕ} (h : a ≤ b) : c29_tri a ≤ c29_tri b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [c29_tri_succ]; omega

private def c29_blockOf (k i : ℕ) : ℕ :=
  ((Finset.range k).filter (fun m => c29_tri (m + 1) ≤ i)).card

private lemma c29_blockOf_eq {k j i : ℕ} (hjk : j < k) (hlo : c29_tri j ≤ i) (hhi : i < c29_tri (j + 1)) :
    c29_blockOf k i = j := by
  unfold c29_blockOf
  have hset : (Finset.range k).filter (fun m => c29_tri (m + 1) ≤ i) = Finset.range j := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hm⟩
      by_contra hge
      have hle : c29_tri (j + 1) ≤ c29_tri (m + 1) := c29_tri_mono (by omega)
      omega
    · intro hmj
      exact ⟨by omega, le_trans (c29_tri_mono (by omega)) hlo⟩
  rw [hset, Finset.card_range]

private lemma c29_blockOf_spec (k i : ℕ) (hi : i < c29_tri k) :
    c29_blockOf k i < k ∧ c29_tri (c29_blockOf k i) ≤ i ∧ i < c29_tri (c29_blockOf k i + 1) := by
  have hex : ∃ j < k, c29_tri j ≤ i ∧ i < c29_tri (j + 1) := by
    induction k with
    | zero => simp [c29_tri] at hi
    | succ k ih =>
      by_cases hlt : i < c29_tri k
      · obtain ⟨j, hjk, hlo, hhi⟩ := ih hlt
        exact ⟨j, by omega, hlo, hhi⟩
      · exact ⟨k, Nat.lt_succ_self k, by omega, hi⟩
  obtain ⟨j, hjk, hlo, hhi⟩ := hex
  rw [c29_blockOf_eq hjk hlo hhi]
  exact ⟨hjk, hlo, hhi⟩

private lemma c29_mod_prime_sq_exact {q n : ℕ} (hq : Nat.Prime q) (hmod : n ≡ q [MOD q ^ 2]) :
    q ∣ n ∧ ¬ (q ^ 2 ∣ n) := by
  constructor
  · have h1 : n ≡ q [MOD q] := hmod.of_dvd (dvd_pow_self q (by decide))
    rw [Nat.ModEq, Nat.mod_self] at h1
    exact Nat.dvd_of_mod_eq_zero h1
  · intro hdvd
    have h0 : n % q ^ 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hq_lt : q < q ^ 2 := by nlinarith [hq.two_le]
    have hq_mod : q % q ^ 2 = q := Nat.mod_eq_of_lt hq_lt
    rw [Nat.ModEq, h0, hq_mod] at hmod
    have := hq.pos
    omega

private lemma c29_erdos48_coprime_tail (k r₀ R : ℕ) (p : ℕ → ℕ)
    (hp : ∀ i < c29_tri k, Nat.Prime (p i) ∧ 2 ^ (k + i) < p i ∧ p i ≤ 2 ^ (k + i + 1))
    (hr₀ : ∀ i < c29_tri k, r₀ ≡ p i - (c29_blockOf k i + 1) [MOD p i ^ 2])
    (hR : k + R < 2 ^ k) :
    let P := ∏ i ∈ Finset.range (c29_tri k), p i ^ 2
    ∀ r < R, Nat.Coprime P (r₀ + k + 1 + r) := by
  intro P r hr
  refine Nat.Coprime.prod_left fun i hi => ?_
  have hiN : i < c29_tri k := Finset.mem_range.mp hi
  refine Nat.Coprime.pow_left 2 ?_
  refine (hp i hiN).1.coprime_iff_not_dvd.mpr ?_
  intro hdvd_tot
  set j := c29_blockOf k i
  have hjk : j < k := (c29_blockOf_spec k i hiN).1
  have hj_lt_pi : j + 1 < p i := by
    calc
      j + 1 ≤ k := by omega
      _ < 2 ^ k := Nat.lt_two_pow_self
      _ ≤ 2 ^ (k + i) := Nat.pow_le_pow_right (by decide) (by omega)
      _ < p i := (hp i hiN).2.1
  have hmod : r₀ + 1 + j ≡ p i [MOD p i ^ 2] := by
    have h := (hr₀ i hiN).add_right (j + 1)
    have hsub : p i - (j + 1) + (j + 1) = p i := Nat.sub_add_cancel (le_of_lt hj_lt_pi)
    have hlhs : r₀ + (j + 1) = r₀ + 1 + j := by omega
    rw [hlhs, hsub] at h
    exact h
  have hdvd_base : p i ∣ r₀ + 1 + j := (c29_mod_prime_sq_exact (hp i hiN).1 hmod).1
  have hsplit : r₀ + k + 1 + r = (r₀ + 1 + j) + (k - j + r) := by omega
  rw [hsplit] at hdvd_tot
  have hdvd_diff : p i ∣ k - j + r := (Nat.dvd_add_right hdvd_base).mp hdvd_tot
  have hdiff_lt : k - j + r < p i := by
    calc
      k - j + r < k + R := by omega
      _ < 2 ^ k := hR
      _ ≤ 2 ^ (k + i) := Nat.pow_le_pow_right (by decide) (by omega)
      _ < p i := (hp i hiN).2.1
  exact Nat.not_dvd_of_pos_of_lt (by omega) hdiff_lt hdvd_diff

private lemma c30_two_mul_tri (k : ℕ) : 2 * c29_tri k = k * (k + 1) := by
  induction k with
  | zero =>
    have h0 : c29_tri 0 = 0 := by
      have h1 := c29_tri_succ 0
      simp only [c29_tri] at *
    omega
  | succ k ih =>
    rw [c29_tri_succ]
    nlinarith

private lemma c30_B_le_pow_four (k : ℕ) (hk : 30 ≤ k) :
    2 * c29_tri k * (k + c29_tri k + 1) + 2 ≤ k ^ 4 := by
  have htri : 2 * c29_tri k = k * (k + 1) := c30_two_mul_tri k
  have h1 : 2 * (2 * c29_tri k * (k + c29_tri k + 1) + 2) =
      k * (k + 1) * (2 * k + k * (k + 1) + 2) + 4 := by
    have hmul : 2 * (k + c29_tri k + 1) = 2 * k + k * (k + 1) + 2 := by omega
    calc
      2 * (2 * c29_tri k * (k + c29_tri k + 1) + 2)
          = 2 * c29_tri k * (2 * (k + c29_tri k + 1)) + 4 := by ring
      _ = k * (k + 1) * (2 * k + k * (k + 1) + 2) + 4 := by rw [htri, hmul]
  have h2 : k * (k + 1) * (2 * k + k * (k + 1) + 2) + 4 ≤ 2 * k ^ 4 := by
    have hk2 : 30 * k ≤ k ^ 2 := by nlinarith
    have hk3 : 30 * k ^ 2 ≤ k ^ 3 := by nlinarith
    have hk4 : 30 * k ^ 3 ≤ k ^ 4 := by nlinarith
    nlinarith
  omega

private lemma c30_divTail_pos_of_infinite (A : Set ℕ) (hAsub : A ⊆ Set.Ici 1)
    (hAinf : A.Infinite) (M : ℕ) : 0 < c2_divTail A M := by
  obtain ⟨a, haA, ha_not⟩ := hAinf.exists_notMem_finset (Finset.range (M + 1))
  have hMa : M < a := by
    by_contra hle
    exact ha_not (Finset.mem_range.mpr (by omega))
  have hapos : 1 ≤ a := hAsub haA
  have hk : 1 ≤ a - M := by omega
  have hdvd : a ∣ M + (a - M) := by
    have hadd : M + (a - M) = a := by omega
    rw [hadd]
  have hle := c23_divTail_ge_inv_two_pow_of_dvd A M (a - M) a hk haA hapos hdvd
  have hpos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (a - M) := by positivity
  linarith

private lemma c30_erdos48_scale_budget (k B q : ℕ) (hk : 30 ≤ k) (hqk : q ≤ k)
    (hB : B ≤ 2 * c29_tri k * (k + c29_tri k) + 2) :
    k + 2 * B < 2 ^ k ∧ q * (2 * B + 7) < 2 ^ k := by
  have hB4 : B ≤ k ^ 4 := by
    have h1 := c30_B_le_pow_four k hk
    have h2 : 2 * c29_tri k * (k + c29_tri k) ≤ 2 * c29_tri k * (k + c29_tri k + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega
  have hpow : 16 * k ^ 5 < 2 ^ k := c29_sixteen_mul_pow_five_lt_two_pow k hk
  have hk2 : k ≤ k ^ 4 := by
    have : k * 1 ≤ k * k ^ 3 := Nat.mul_le_mul_left k (Nat.one_le_pow 3 k (by omega))
    nlinarith
  have hk45 : k ^ 4 ≤ k ^ 5 := by
    have : k ^ 4 * 1 ≤ k ^ 4 * k := Nat.mul_le_mul_left (k ^ 4) (by omega)
    nlinarith
  have hqB : q * (2 * B + 7) ≤ k * (2 * k ^ 4 + 7) := by
    apply Nat.mul_le_mul hqk
    omega
  constructor
  · omega
  · have hstep : k * (2 * k ^ 4 + 7) ≤ 16 * k ^ 5 := by
      have hk14 : k * k ^ 4 = k ^ 5 := by ring
      have h1 : k ≤ k ^ 5 := le_trans hk2 hk45
      nlinarith
    omega

private lemma c30_erdos48_exact_primes_of_crt (k r₀ u N₀ : ℕ) (p : ℕ → ℕ)
    (hkN₀ : N₀ ≤ 2 ^ k)
    (hp : ∀ i < c29_tri k, Nat.Prime (p i) ∧ 2 ^ (k + i) < p i ∧ p i ≤ 2 ^ (k + i + 1))
    (hr₀ : ∀ i < c29_tri k, r₀ ≡ p i - (c29_blockOf k i + 1) [MOD p i ^ 2]) :
    let P := ∏ i ∈ Finset.range (c29_tri k), p i ^ 2
    ∀ j < k, ∃ S : Finset ℕ, S.card = j + 1 ∧
      ∀ q ∈ S, Nat.Prime q ∧ N₀ ≤ q ∧ q ∣ P * u + r₀ + 1 + j ∧ ¬ (q ^ 2 ∣ P * u + r₀ + 1 + j) := by
  intro P j hj
  let I := Finset.Ico (c29_tri j) (c29_tri (j + 1))
  refine ⟨I.image p, ?_, ?_⟩
  · have hinj : Set.InjOn p (I : Set ℕ) := by
      intro a ha b hb hab
      have ha' := Finset.mem_Ico.mp ha
      have hb' := Finset.mem_Ico.mp hb
      have htri : c29_tri (j + 1) ≤ c29_tri k := c29_tri_mono (by omega)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpa := (hp a (by omega)).2.2
        have hpb := (hp b (by omega)).2.1
        have hpow : 2 ^ (k + a + 1) ≤ 2 ^ (k + b) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have hpb := (hp b (by omega)).2.2
        have hpa := (hp a (by omega)).2.1
        have hpow : 2 ^ (k + b + 1) ≤ 2 ^ (k + a) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico, c29_tri_succ]
    omega
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
    have hi' := Finset.mem_Ico.mp hi
    have hik : i < c29_tri k := lt_of_lt_of_le hi'.2 (c29_tri_mono (by omega))
    obtain ⟨hprime, hlo, _⟩ := hp i hik
    have hpow : 2 ^ k ≤ 2 ^ (k + i) := Nat.pow_le_pow_right (by omega) (by omega)
    have hN₀ : N₀ ≤ p i := by omega
    have hblk : c29_blockOf k i = j := c29_blockOf_eq hj hi'.1 hi'.2
    have hmod_r : r₀ ≡ p i - (j + 1) [MOD p i ^ 2] := by
      simpa only [hblk] using hr₀ i hik
    have hdvdP : p i ^ 2 ∣ P := Finset.dvd_prod_of_mem (fun t => p t ^ 2) (Finset.mem_range.mpr hik)
    have hmod_Pu : P * u ≡ 0 [MOD p i ^ 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdvdP u)
    have hj_le : j + 1 ≤ p i := by
      have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
      omega
    have hmod_sum : P * u + r₀ + 1 + j ≡ p i [MOD p i ^ 2] := by
      have h1 : P * u + r₀ ≡ 0 + (p i - (j + 1)) [MOD p i ^ 2] := hmod_Pu.add hmod_r
      have h2 := h1.add_right (j + 1)
      have hL : P * u + r₀ + (j + 1) = P * u + r₀ + 1 + j := by omega
      have hR : 0 + (p i - (j + 1)) + (j + 1) = p i := by omega
      rwa [hL, hR] at h2
    exact ⟨hprime, hN₀, c29_mod_prime_sq_exact hprime hmod_sum⟩

private lemma c30_erdos48_far_tail_le_one (P B k u r₀ : ℕ) (hP : 1 ≤ P) (hPB : 2 * P ≤ 2 ^ B)
    (hu : u ≤ P) (hr₀ : r₀ < P) (hkR : k + 2 * B < P) :
    c2_divTail (Set.Ici 1) (P * u + r₀ + k + 2 * B) / (2 : ℝ) ^ (2 * B) ≤ 1 := by
  have h1 : c2_divTail (Set.Ici 1) (P * u + r₀ + k + 2 * B) ≤ ((P * u + r₀ + k + 2 * B : ℕ) : ℝ) + 2 :=
    c29_divTail_Ici_one_le _
  have hnat : P * u + r₀ + k + 2 * B + 2 ≤ 2 ^ (2 * B) := by
    have hPu : P * u ≤ P * P := Nat.mul_le_mul_left P hu
    have hsum : P * u + r₀ + k + 2 * B + 2 ≤ (2 * P) * (2 * P) := by nlinarith
    have hsq : (2 * P) * (2 * P) ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul hPB hPB
    have hpow : 2 ^ B * 2 ^ B = 2 ^ (2 * B) := by
      rw [← pow_add, two_mul]
    omega
  have hcast : ((P * u + r₀ + k + 2 * B : ℕ) : ℝ) + 2 ≤ (2 : ℝ) ^ (2 * B) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * B) := by positivity
  rw [div_le_one hpos]
  linarith

private lemma c30_erdos48_universal_witness (N₀ q : ℕ) (hq : 1 ≤ q) :
    ∃ k M : ℕ, 1 ≤ k ∧
      (∀ j < k, ∃ S : Finset ℕ, S.card = j + 1 ∧
        ∀ p ∈ S, Nat.Prime p ∧ N₀ ≤ p ∧ p ∣ M + 1 + j ∧ ¬ (p ^ 2 ∣ M + 1 + j)) ∧
      c2_divTail (Set.Ici 1) (M + k) / (2 : ℝ) ^ k < (1 : ℝ) / (q : ℝ) := by
  let k := max 30 (max N₀ q)
  have hk30 : 30 ≤ k := le_max_left _ _
  have hN₀k : N₀ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hqk : q ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  have hkN₀ : N₀ ≤ 2 ^ k := le_trans hN₀k (le_of_lt Nat.lt_two_pow_self)
  obtain ⟨p, hp⟩ := c29_exists_prime_chain k (c29_tri k)
  let P := ∏ i ∈ Finset.range (c29_tri k), p i ^ 2
  let B := Nat.log 2 (2 * P) + 1
  obtain ⟨hP1, hPB, _, hB_le⟩ := c29_prod_prime_chain_bounds k (c29_tri k) p hp
  obtain ⟨hkR, hqB⟩ := c30_erdos48_scale_budget k B q hk30 hqk hB_le
  have hp_inc : ∀ i j, i < j → j < c29_tri k → p i < p j := by
    intro i j hij hjk
    have hi := (hp i (lt_trans hij hjk)).2.2
    have hj := (hp j hjk).2.1
    have hpow : 2 ^ (k + i + 1) ≤ 2 ^ (k + j) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨r₀, hr₀_lt, hr₀_mod⟩ := c29_crt_prime_sq_system (c29_tri k) p
    (fun i => p i - (c29_blockOf k i + 1)) (fun i hi => (hp i hi).1) hp_inc
  have h2k_lt_P : 2 ^ k < P := by
    have h0 : 0 < c29_tri k := by
      have htri := c30_two_mul_tri k
      nlinarith
    have hp0 := (hp 0 h0).2.1
    have hdvd : p 0 ^ 2 ∣ P := Finset.dvd_prod_of_mem (fun t => p t ^ 2) (Finset.mem_range.mpr h0)
    have hle : p 0 ^ 2 ≤ P := Nat.le_of_dvd (by omega) hdvd
    have hsq : p 0 ≤ p 0 ^ 2 := by nlinarith
    simp only [Nat.add_zero] at hp0
    omega
  have hcop : ∀ r < 2 * B, P.Coprime (r₀ + k + 1 + r) :=
    c29_erdos48_coprime_tail k r₀ (2 * B) p hp hr₀_mod hkR
  have hc_le : r₀ + k + 1 + 2 * B ≤ 2 * P := by omega
  obtain ⟨u, hu_mem, hu_sum⟩ := c29_erdos48_near_tail_exists_u k P B (2 * B) r₀ hP1 hPB hcop hc_le
  have hu_le : u ≤ P := (Finset.mem_Icc.mp hu_mem).2
  refine ⟨k, P * u + r₀, by omega, c30_erdos48_exact_primes_of_crt k r₀ u N₀ p hkN₀ hp hr₀_mod, ?_⟩
  have hsplit := c28_divTail_split_head_tail (Set.Ici 1) (P * u + r₀ + k) (2 * B)
  have hfar := c30_erdos48_far_tail_le_one P B k u r₀ hP1 hPB hu_le hr₀_lt (by omega)
  have htail_le : c2_divTail (Set.Ici 1) (P * u + r₀ + k) ≤ 2 * (B : ℝ) + 7 := by
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_lt_div_iff₀ h2k_pos hq_pos, one_mul]
  have hqB_real : (q : ℝ) * (2 * (B : ℝ) + 7) < (2 : ℝ) ^ k := by exact_mod_cast hqB
  nlinarith

private lemma c31_half_le_divTail_Ici_one (N : ℕ) : (1 : ℝ) / 2 ≤ c2_divTail (Set.Ici 1) N := by
  rw [c28_divTail_split_head_tail (Set.Ici 1) N 1]
  simp only [Finset.sum_range_one, add_zero, zero_add, pow_one]
  have hcnt : 1 ≤ c3_divCount (Set.Ici 1) (N + 1) :=
    c3_divCount_pos_of_mem (Set.Ici 1) (show N + 1 ∈ Set.Ici 1 by simp) (by omega)
  have hcntR : (1 : ℝ) ≤ (c3_divCount (Set.Ici 1) (N + 1) : ℝ) := by exact_mod_cast hcnt
  have htail : 0 ≤ c2_divTail (Set.Ici 1) (N + 1) / (2 : ℝ) :=
    div_nonneg (c28_divTail_Ici_one_pos (N + 1)).le (by positivity)
  linarith

private lemma c31_divCount_eq_card_filter_divisors (A : Set ℕ) [DecidablePred (· ∈ A)]
    {n : ℕ} (hn : 0 < n) :
    c3_divCount A n = ((Nat.divisors n).filter (· ∈ A)).card := by
  simp only [c3_divCount]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hdA, hdvd⟩
    exact ⟨⟨hdvd, hn.ne'⟩, hdA⟩
  · rintro ⟨⟨hdvd, _⟩, hdA⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
    exact ⟨⟨hdpos, Nat.le_of_dvd hn hdvd⟩, hdA, hdvd⟩

private lemma c31_divCount_mul_prime_eq_two_mul (A : Set ℕ) {p m' : ℕ}
    (hp : Nat.Prime p) (hm' : 0 < m') (hndvd : ¬ p ∣ m')
    (hinv : ∀ a, ¬ p ∣ a → (a ∈ A ↔ p * a ∈ A)) :
    c3_divCount A (p * m') = 2 * c3_divCount A m' := by
  classical
  rw [c31_divCount_eq_card_filter_divisors A (Nat.mul_pos hp.pos hm'),
      c31_divCount_eq_card_filter_divisors A hm']
  let S₀ : Finset ℕ := (Nat.divisors m').filter (· ∈ A)
  let S₁ : Finset ℕ := S₀.image (p * ·)
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    rcases Finset.mem_image.mp hx₁ with ⟨a, _, rfl⟩
    exact hndvd (dvd_trans (dvd_mul_right p a) (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx₀).1))
  have hcard₁ : S₁.card = S₀.card :=
    Finset.card_image_of_injective S₀ (mul_right_injective₀ hp.ne_zero)
  have heq : (Nat.divisors (p * m')).filter (· ∈ A) = S₀ ∪ S₁ := by
    ext d
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Nat.mem_divisors, ne_eq, mul_eq_zero, not_or]
    constructor
    · rintro ⟨⟨hdvd, _, _⟩, hdA⟩
      by_cases hpd : p ∣ d
      · right
        rcases hpd with ⟨a, rfl⟩
        refine ⟨a, ⟨⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd, hm'.ne'⟩, ?_⟩, rfl⟩
        have hpa : ¬ p ∣ a := fun h => hndvd (dvd_trans h ((Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd))
        exact (hinv a hpa).mpr hdA
      · left
        have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hpd
        exact ⟨⟨hcop.symm.dvd_of_dvd_mul_left hdvd, hm'.ne'⟩, hdA⟩
    · rintro (⟨⟨hdvd, _⟩, hdA⟩ | ⟨a, ⟨⟨hdvd, _⟩, haA⟩, rfl⟩)
      · exact ⟨⟨dvd_mul_of_dvd_right hdvd p, hp.ne_zero, hm'.ne'⟩, hdA⟩
      · have hpa : ¬ p ∣ a := fun h => hndvd (dvd_trans h hdvd)
        exact ⟨⟨Nat.mul_dvd_mul_left p hdvd, hp.ne_zero, hm'.ne'⟩, (hinv a hpa).mp haA⟩
  rw [heq, Finset.card_union_of_disjoint hdisj, hcard₁]
  change S₀.card + S₀.card = 2 * S₀.card
  omega

private lemma c31_divCount_mul_prime_parity_flip (A : Set ℕ) {p m' : ℕ}
    (hp : Nat.Prime p) (hm' : 0 < m') (hndvd : ¬ p ∣ m')
    (hflip : ∀ a, ¬ p ∣ a → (a ∈ A ↔ p * a ∉ A)) :
    c3_divCount A (p * m') = (Nat.divisors m').card := by
  classical
  rw [c31_divCount_eq_card_filter_divisors A (Nat.mul_pos hp.pos hm')]
  let S_in : Finset ℕ := (Nat.divisors m').filter (· ∈ A)
  let S_out : Finset ℕ := (Nat.divisors m').filter (· ∉ A)
  let S₁ : Finset ℕ := S_out.image (p * ·)
  have hdisj : Disjoint S_in S₁ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    rcases Finset.mem_image.mp hx₁ with ⟨a, _, rfl⟩
    exact hndvd (dvd_trans (dvd_mul_right p a) (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx₀).1))
  have hcard₁ : S₁.card = S_out.card :=
    Finset.card_image_of_injective S_out (mul_right_injective₀ hp.ne_zero)
  have heq : (Nat.divisors (p * m')).filter (· ∈ A) = S_in ∪ S₁ := by
    ext d
    simp only [S_in, S_out, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Nat.mem_divisors, ne_eq, mul_eq_zero, not_or]
    constructor
    · rintro ⟨⟨hdvd, _, _⟩, hdA⟩
      by_cases hpd : p ∣ d
      · right
        rcases hpd with ⟨a, rfl⟩
        refine ⟨a, ⟨⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd, hm'.ne'⟩, ?_⟩, rfl⟩
        have hpa : ¬ p ∣ a := fun h => hndvd (dvd_trans h ((Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd))
        intro haA
        exact (hflip a hpa).mp haA hdA
      · left
        have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hpd
        exact ⟨⟨hcop.symm.dvd_of_dvd_mul_left hdvd, hm'.ne'⟩, hdA⟩
    · rintro (⟨⟨hdvd, _⟩, hdA⟩ | ⟨a, ⟨⟨hdvd, _⟩, haNotA⟩, rfl⟩)
      · exact ⟨⟨dvd_mul_of_dvd_right hdvd p, hp.ne_zero, hm'.ne'⟩, hdA⟩
      · have hpa : ¬ p ∣ a := fun h => hndvd (dvd_trans h hdvd)
        have hpaA : p * a ∈ A := by
          by_contra hnot
          exact haNotA ((hflip a hpa).mpr hnot)
        exact ⟨⟨Nat.mul_dvd_mul_left p hdvd, hp.ne_zero, hm'.ne'⟩, hpaA⟩
  rw [heq, Finset.card_union_of_disjoint hdisj, hcard₁]
  exact Finset.card_filter_add_card_filter_not (· ∈ A)

private lemma c31_two_pow_dvd_divCount_of_exact_primes_parity_flip (A : Set ℕ) (N₀ m : ℕ)
    (hm : 0 < m) (S : Finset ℕ) (hne : S.Nonempty)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ N₀ ≤ p ∧ p ∣ m ∧ ¬ p ^ 2 ∣ m)
    (hflip : ∀ p, Nat.Prime p → N₀ ≤ p → ∀ a, ¬ p ∣ a → (a ∈ A ↔ p * a ∉ A)) :
    2 ^ (S.card - 1) ∣ c3_divCount A m := by
  classical
  rcases hne with ⟨p, hpS⟩
  rcases hS p hpS with ⟨hp, hpN₀, hpm, hp2m⟩
  rcases hpm with ⟨m', rfl⟩
  have hm' : 0 < m' := Nat.pos_of_mul_pos_left hm
  have hndvd : ¬ p ∣ m' := by
    intro hpm'
    apply hp2m
    rcases hpm' with ⟨k, rfl⟩
    exact ⟨k, by ring⟩
  rw [c31_divCount_mul_prime_parity_flip A hp hm' hndvd (hflip p hp hpN₀)]
  have hS' : ∀ q ∈ S.erase p, Nat.Prime q ∧ q ∣ m' ∧ ¬ q ^ 2 ∣ m' := by
    intro q hqS'
    have hqp : q ≠ p := (Finset.mem_erase.mp hqS').1
    rcases hS q (Finset.mem_erase.mp hqS').2 with ⟨hq, _, hqm, hq2m⟩
    have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hqp
    refine ⟨hq, hcop.dvd_of_dvd_mul_left hqm, ?_⟩
    intro hq2m'
    exact hq2m (dvd_mul_of_dvd_right hq2m' p)
  have hcard : (S.erase p).card = S.card - 1 := Finset.card_erase_of_mem hpS
  rw [← hcard]
  exact c28_two_pow_dvd_card_divisors_of_exact_primes m' (S.erase p) hm' hS'

private theorem c31_irrational_of_cofinite_prime_parity_flip (A : Set ℕ)
    (hAsub : A ⊆ Set.Ici 1) (hAinf : A.Infinite) (N₀ : ℕ)
    (hflip : ∀ p, Nat.Prime p → N₀ ≤ p → ∀ a, ¬ p ∣ a → (a ∈ A ↔ p * a ∉ A)) :
    Irrational (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  apply c28_irrational_of_small_fract_divTail A
  intro q hq
  rcases c30_erdos48_universal_witness N₀ (4 * q) (by omega) with ⟨k, M, hk1, hprimes, htail⟩
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hk_eq : k = 1 := by omega
    subst hk_eq
    have hhalf := c31_half_le_divTail_Ici_one (M + 1)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h4q : (1 : ℝ) / ((4 * q : ℕ) : ℝ) ≤ 1 / 4 := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    simp only [pow_one] at htail
    linarith
  let M' : ℕ := M + 1
  let k' : ℕ := k - 1
  have hMk : M' + k' = M + k := by omega
  have hdvd : ∀ j < k', 2 ^ (j + 1) ∣ c3_divCount A (M' + 1 + j) := by
    intro j hj
    rcases hprimes (j + 1) (by omega) with ⟨S, hScard, hS⟩
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hsub : S.card - 1 = j + 1 := by omega
    have hidx : M' + 1 + j = M + 1 + (j + 1) := by omega
    have hres := c31_two_pow_dvd_divCount_of_exact_primes_parity_flip A N₀ (M + 1 + (j + 1)) (by omega) S hne hS hflip
    rw [hsub] at hres
    rwa [hidx]
  rcases c29_block_head_eq_nat A M' k' hdvd with ⟨N, hhead⟩
  have hpos : 0 < c2_divTail A (M' + k') / (2 : ℝ) ^ k' :=
    div_pos (c30_divTail_pos_of_infinite A hAsub hAinf (M' + k')) (by positivity)
  have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ k' := by
    have hkk : k = k' + 1 := by omega
    rw [hkk, pow_succ']
  have hlt_q : c2_divTail A (M' + k') / (2 : ℝ) ^ k' < (1 : ℝ) / (q : ℝ) := by
    have hmono : c2_divTail A (M' + k') / (2 : ℝ) ^ k' ≤ c2_divTail (Set.Ici 1) (M + k) / (2 : ℝ) ^ k' := by
      rw [hMk]
      exact div_le_div_of_nonneg_right (c20_divTail_mono hAsub (M + k)) (by positivity)
    have h2 : c2_divTail (Set.Ici 1) (M + k) / (2 : ℝ) ^ k' = 2 * (c2_divTail (Set.Ici 1) (M + k) / (2 : ℝ) ^ k) := by
      rw [hpow]
      ring
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hlt2 : 2 * (1 / ((4 * q : ℕ) : ℝ)) < 1 / (q : ℝ) := by
      push_cast
      rw [show 2 * (1 / (4 * (q : ℝ))) = 1 / (2 * (q : ℝ)) by ring]
      exact div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
    linarith
  have hinv_le : (1 : ℝ) / (q : ℝ) ≤ 1 := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact div_le_one_of_le₀ hq1 (by positivity)
  have hfract : Int.fract (c2_divTail A M') = c2_divTail A (M' + k') / (2 : ℝ) ^ k' :=
    c28_fract_divTail_of_head_int A M' k' N hhead hpos.le (lt_of_lt_of_le hlt_q hinv_le)
  exact ⟨M', hfract ▸ hpos, hfract ▸ hlt_q⟩

private lemma c32_lambertTerm_eq (n : ℕ) :
    c1_lambertTerm n = (1 : ℝ) / ((2 : ℝ) ^ n - 1) := by
  have h := c1_tsum_subtype_eq_indicator ({n} : Set ℕ)
  have hL : (∑' (x : ({n} : Set ℕ)), (1 : ℝ) / ((2 : ℝ) ^ (x : ℕ) - 1)) =
      (1 : ℝ) / ((2 : ℝ) ^ n - 1) := by
    rw [tsum_eq_single (⟨n, Set.mem_singleton n⟩ : ({n} : Set ℕ))]
    intro ⟨m, hm⟩ hne
    exfalso
    exact hne (Subtype.ext (Set.mem_singleton_iff.mp hm))
  have hR : (∑' m : ℕ, ({n} : Set ℕ).indicator c1_lambertTerm m) = c1_lambertTerm n := by
    rw [tsum_eq_single n]
    · simp only [Set.indicator_of_mem (Set.mem_singleton n)]
    · intro m hm
      exact Set.indicator_of_notMem (by simpa only [Set.mem_singleton_iff] using hm) _
  linarith

private lemma c32_tsum_indicator_finite_rat (S : Set ℕ) (hS : S.Finite) :
    ∃ q : ℚ, (∑' n : ℕ, S.indicator c1_lambertTerm n) = (q : ℝ) := by
  classical
  refine ⟨∑ n ∈ hS.toFinset, (1 : ℚ) / ((2 : ℚ) ^ n - 1), ?_⟩
  rw [tsum_eq_sum (s := hS.toFinset)]
  · push_cast
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnS : n ∈ S := hS.mem_toFinset.mp hn
    rw [Set.indicator_of_mem hnS, c32_lambertTerm_eq]
  · intro n hn
    exact Set.indicator_of_notMem (fun h => hn (hS.mem_toFinset.mpr h)) _

private theorem c32_irrational_of_symmDiff_finite (A B : Set ℕ) (hfin : (symmDiff A B).Finite) :
    Irrational (∑' (n : A), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) ↔
    Irrational (∑' (n : B), (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  rw [c1_tsum_subtype_eq_indicator A, c1_tsum_subtype_eq_indicator B]
  have hAB : (A \ B).Finite := hfin.subset (fun _ hx => Or.inl hx)
  have hBA : (B \ A).Finite := hfin.subset (fun _ hx => Or.inr hx)
  obtain ⟨q₁, hq₁⟩ := c32_tsum_indicator_finite_rat (A \ B) hAB
  obtain ⟨q₂, hq₂⟩ := c32_tsum_indicator_finite_rat (B \ A) hBA
  have hpt : ∀ n : ℕ,
      A.indicator c1_lambertTerm n + (B \ A).indicator c1_lambertTerm n =
      B.indicator c1_lambertTerm n + (A \ B).indicator c1_lambertTerm n := by
    intro n
    by_cases hA : n ∈ A <;> by_cases hB : n ∈ B <;>
      simp only [Set.indicator, Set.mem_sdiff, hA, hB, and_true, and_false, not_true_eq_false,
        not_false_eq_true, ↓reduceIte, add_zero, zero_add]
  have hsum :
      (∑' n : ℕ, A.indicator c1_lambertTerm n) + (∑' n : ℕ, (B \ A).indicator c1_lambertTerm n) =
      (∑' n : ℕ, B.indicator c1_lambertTerm n) + (∑' n : ℕ, (A \ B).indicator c1_lambertTerm n) := by
    rw [← (c1_summable_lambert_indicator A).tsum_add (c1_summable_lambert_indicator (B \ A)),
      ← (c1_summable_lambert_indicator B).tsum_add (c1_summable_lambert_indicator (A \ B))]
    exact tsum_congr hpt
  rw [hq₁, hq₂] at hsum
  constructor
  · intro hA ⟨q, hq⟩
    exact hA ⟨q + q₁ - q₂, by push_cast; linarith⟩
  · intro hB ⟨q, hq⟩
    exact hB ⟨q + q₂ - q₁, by push_cast; linarith⟩

private lemma c32_periodic_add_mul_iff (D : ℕ) (A : Set ℕ)
    (hper : ∀ a, 1 ≤ a → (a ∈ A ↔ a + D ∈ A)) (a : ℕ) (ha : 1 ≤ a) (t : ℕ) :
    a ∈ A ↔ a + t * D ∈ A := by
  induction t with
  | zero => simp only [zero_mul, add_zero]
  | succ t ih =>
    have h1 : 1 ≤ a + t * D := by omega
    have h2 : a + (t + 1) * D = (a + t * D) + D := by ring
    rw [h2, ← hper (a + t * D) h1, ih]

private lemma c32_periodic_mul_prime_iff (D : ℕ) (A : Set ℕ)
    (hper : ∀ a, 1 ≤ a → (a ∈ A ↔ a + D ∈ A)) (p : ℕ) (hp : 1 ≤ p)
    (hmod : p ≡ 1 [MOD D]) (a : ℕ) (ha : 1 ≤ a) :
    a ∈ A ↔ p * a ∈ A := by
  have hdvd : D ∣ p - 1 := by
    have h1 : 1 ≡ p [MOD D] := hmod.symm
    exact (Nat.modEq_iff_dvd' hp).mp h1
  obtain ⟨c, hc⟩ := hdvd
  have hpa : p * a = a + (c * a) * D := by
    have hp1 : p = 1 + D * c := by omega
    rw [hp1]
    ring
  rw [hpa]
  exact c32_periodic_add_mul_iff D A hper a ha (c * a)

private lemma c32_two_pow_dvd_divCount_of_Q_exact_primes (Q A : Set ℕ) (m : ℕ) (hm : 0 < m)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ p ∈ Q ∧ p ∣ m ∧ ¬ p ^ 2 ∣ m)
    (hinv : ∀ p ∈ Q, Nat.Prime p → ∀ a, ¬ p ∣ a → (a ∈ A ↔ p * a ∈ A)) :
    2 ^ S.card ∣ c3_divCount A m := by
  induction S using Finset.induction_on generalizing m with
  | empty => simp only [Finset.card_empty, pow_zero, one_dvd]
  | insert p S hpS ih =>
    obtain ⟨hp, hpQ, hpm, hp2m⟩ := hS p (Finset.mem_insert_self p S)
    obtain ⟨m', hm'⟩ := hpm
    have hm'_pos : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with rfl | hpos
      · simp only [mul_zero] at hm'; omega
      · exact hpos
    have hndvd : ¬ p ∣ m' := by
      intro ⟨t, ht⟩
      exact hp2m ⟨t, by rw [hm', ht]; ring⟩
    have hS' : ∀ q ∈ S, Nat.Prime q ∧ q ∈ Q ∧ q ∣ m' ∧ ¬ q ^ 2 ∣ m' := by
      intro q hqS
      obtain ⟨hq, hqQ, hqm, hq2m⟩ := hS q (Finset.mem_insert_of_mem hqS)
      have hqp : q ≠ p := fun h => hpS (h ▸ hqS)
      have hqm' : q ∣ m' := by
        rw [hm'] at hqm
        exact (hq.dvd_mul.mp hqm).resolve_left
          (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
      exact ⟨hq, hqQ, hqm', fun h => hq2m (by rw [hm']; exact dvd_mul_of_dvd_right h p)⟩
    rw [Finset.card_insert_of_notMem hpS, pow_succ', hm',
      c31_divCount_mul_prime_eq_two_mul A hp hm'_pos hndvd (hinv p hpQ hp)]
    exact mul_dvd_mul_left 2 (ih m' hm'_pos hS')

private lemma c32_divTail_pos_of_infinite (A : Set ℕ) (hAsub : A ⊆ Set.Ici 1) (hAinf : A.Infinite) (M : ℕ) :
    0 < c2_divTail A M := by
  obtain ⟨a, haA, hMa⟩ := hAinf.exists_gt M
  have hapos : 1 ≤ a := hAsub haA
  have hk : 1 ≤ a - M := by omega
  have hdvd : a ∣ M + (a - M) := by
    have : M + (a - M) = a := by omega
    rw [this]
  have hge := c23_divTail_ge_inv_two_pow_of_dvd A M (a - M) a hk haA hapos hdvd
  have hpos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (a - M) := by positivity
  linarith

private lemma c32_window_head_exact_primes (Q : Set ℕ) (k r₀ u : ℕ) (p : ℕ → ℕ)
    (hp : ∀ i < c29_tri k, Nat.Prime (p i) ∧ p i ∈ Q ∧ k < p i)
    (hinc : ∀ i j, i < j → j < c29_tri k → p i < p j)
    (hr₀ : ∀ i < c29_tri k, r₀ ≡ p i - (c29_blockOf k i + 1) [MOD p i ^ 2]) :
    let P := ∏ i ∈ Finset.range (c29_tri k), p i ^ 2
    ∀ j < k, ∃ S : Finset ℕ, S.card = j + 1 ∧
      ∀ q ∈ S, Nat.Prime q ∧ q ∈ Q ∧ q ∣ P * u + r₀ + 1 + j ∧ ¬ q ^ 2 ∣ P * u + r₀ + 1 + j := by
  intro P j hjk
  refine ⟨(Finset.Ico (c29_tri j) (c29_tri (j + 1))).image p, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · rw [Nat.card_Ico, c29_tri_succ]
      omega
    · intro a ha b hb hab
      have haT : a < c29_tri k := lt_of_lt_of_le (Finset.mem_Ico.mp ha).2 (c29_tri_mono hjk)
      have hbT : b < c29_tri k := lt_of_lt_of_le (Finset.mem_Ico.mp hb).2 (c29_tri_mono hjk)
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact False.elim (ne_of_lt (hinc a b hlt hbT) hab)
      · rfl
      · exact False.elim (ne_of_gt (hinc b a hgt haT) hab)
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
    have hiT : i < c29_tri k := lt_of_lt_of_le hhi (c29_tri_mono hjk)
    obtain ⟨hpi, hpiQ, hpk⟩ := hp i hiT
    have hblk : c29_blockOf k i = j := c29_blockOf_eq hjk hlo hhi
    have hmod₀ : r₀ ≡ p i - (j + 1) [MOD p i ^ 2] := by
      have h := hr₀ i hiT; rwa [hblk] at h
    have hdvdP : p i ^ 2 ∣ P := Finset.dvd_prod_of_mem (fun t => p t ^ 2) (Finset.mem_range.mpr hiT)
    have hPu : P * u ≡ 0 [MOD p i ^ 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdvdP u)
    have hmod1 : P * u + r₀ + 1 + j ≡ p i [MOD p i ^ 2] := by
      have hsub : p i - (j + 1) + (j + 1) = p i := by omega
      have hsum : P * u + r₀ + (j + 1) ≡ 0 + (p i - (j + 1)) + (j + 1) [MOD p i ^ 2] :=
        (hPu.add hmod₀).add_right (j + 1)
      simpa only [zero_add, hsub, add_assoc, add_comm (1 : ℕ) j] using hsum
    obtain ⟨hd1, hd2⟩ := c29_mod_prime_sq_exact hpi hmod1
    exact ⟨hpi, hpiQ, hd1, hd2⟩

private lemma c32_window_coprime_tail (k r₀ R : ℕ) (p : ℕ → ℕ)
    (hp : ∀ i < c29_tri k, Nat.Prime (p i) ∧ k + R < p i)
    (hr₀ : ∀ i < c29_tri k, r₀ ≡ p i - (c29_blockOf k i + 1) [MOD p i ^ 2]) :
    let P := ∏ i ∈ Finset.range (c29_tri k), p i ^ 2
    ∀ r < R, Nat.Coprime P (r₀ + k + 1 + r) := by
  intro P r hr
  refine Nat.Coprime.prod_left fun i hi => ?_
  have hiT : i < c29_tri k := Finset.mem_range.mp hi
  obtain ⟨hpi, hpkR⟩ := hp i hiT
  refine (Nat.Prime.coprime_iff_not_dvd hpi).mpr ?_ |>.pow_left 2
  intro hdvd
  have hblk : c29_blockOf k i < k := (c29_blockOf_spec k i hiT).1
  have hmod₀ : r₀ ≡ p i - (c29_blockOf k i + 1) [MOD p i ^ 2] := hr₀ i hiT
  have hsub : p i - (c29_blockOf k i + 1) + (c29_blockOf k i + 1) = p i := by omega
  have hmod1 : r₀ + (c29_blockOf k i + 1) ≡ p i [MOD p i ^ 2] := by
    have h := hmod₀.add_right (c29_blockOf k i + 1)
    rwa [hsub] at h
  have hdvd1 : p i ∣ r₀ + (c29_blockOf k i + 1) := (c29_mod_prime_sq_exact hpi hmod1).1
  have hsplit : r₀ + k + 1 + r = (r₀ + (c29_blockOf k i + 1)) + (k - c29_blockOf k i + r) := by omega
  rw [hsplit] at hdvd
  have hdvd2 : p i ∣ k - c29_blockOf k i + r := (Nat.dvd_add_right hdvd1).mp hdvd
  have hpos : 0 < k - c29_blockOf k i + r := by omega
  have hlt : k - c29_blockOf k i + r < p i := by omega
  exact not_le_of_gt hlt (Nat.le_of_dvd hpos hdvd2)

private lemma c32_window_scale_budget (k q : ℕ) (hk : 36 ≤ k) (hq : 1 ≤ q) (hqk : q ≤ k) :
    (2 * ((k ^ 2 * (k + 1) + 2 : ℕ) : ℝ) + 7) / (2 : ℝ) ^ k < (1 : ℝ) / (q : ℝ) := by
  have h16 : 16 * k ^ 5 < 2 ^ k := c29_sixteen_mul_pow_five_lt_two_pow k (by omega)
  have hnat : q * (2 * (k ^ 2 * (k + 1) + 2) + 7) < 2 ^ k := by
    have hk1 : 1 ≤ k := by omega
    have h2 : k ^ 2 ≤ k ^ 3 := by nlinarith
    have h3 : k ^ 3 ≤ k ^ 4 := by nlinarith
    have h4 : k ^ 4 ≤ k ^ 5 := by nlinarith
    have hpoly : 2 * (k ^ 2 * (k + 1) + 2) + 7 ≤ 15 * k ^ 4 := by nlinarith
    have hqmul : q * (2 * (k ^ 2 * (k + 1) + 2) + 7) ≤ k * (15 * k ^ 4) :=
      Nat.mul_le_mul hqk hpoly
    have hk5 : k * (15 * k ^ 4) = 15 * k ^ 5 := by ring
    omega
  have hreal : (q : ℝ) * (2 * ((k ^ 2 * (k + 1) + 2 : ℕ) : ℝ) + 7) < (2 : ℝ) ^ k := by
    exact_mod_cast hnat
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_lt_div_iff₀ h2pos hqpos]
  linarith

private lemma c32_window_far_tail_nat_bound (P r₀ u k B : ℕ) (hP : 1 ≤ P) (hPB : 2 * P ≤ 2 ^ B)
    (hr₀ : r₀ < P) (hu : u ≤ P) (hkR : k + 2 * B < P) :
    P * u + r₀ + k + 2 * B + 2 ≤ 2 ^ (2 * B) := by
  have hPu : P * u ≤ P * P := Nat.mul_le_mul_left P hu
  have hPsq : P ≤ P * P := by simpa only [mul_one] using Nat.mul_le_mul_left P hP
  have h1 : P * u + r₀ + k + 2 * B + 2 ≤ (2 * P) ^ 2 := by
    have h4 : (2 * P) ^ 2 = 4 * (P * P) := by ring
    omega
  have h2 : (2 * P) ^ 2 ≤ (2 ^ B) ^ 2 := Nat.pow_le_pow_left hPB 2
  have h3 : (2 ^ B) ^ 2 = 2 ^ (2 * B) := by rw [← pow_mul, mul_comm]
  omega

private lemma c32_head_sum_eq_nat (A : Set ℕ) (M k : ℕ)
    (hdvd : ∀ j < k, 2 ^ (j + 1) ∣ c3_divCount A (M + 1 + j)) :
    ∃ N : ℕ, (∑ j ∈ Finset.range k, (c3_divCount A (M + 1 + j) : ℝ) / (2 : ℝ) ^ (j + 1)) =
      (N : ℝ) := by
  refine ⟨∑ j ∈ Finset.range k, c3_divCount A (M + 1 + j) / 2 ^ (j + 1), ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := Finset.mem_range.mp hj
  obtain ⟨c, hc⟩ := hdvd j hjk
  have hpow : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
  have hdiv : c3_divCount A (M + 1 + j) / 2 ^ (j + 1) = c := by
    rw [hc, Nat.mul_div_cancel_left c (by positivity)]
  rw [hdiv, hc]
  push_cast
  field_simp [hpow]

private lemma c33_crt_range_sq (k : ℕ) (p : ℕ → ℕ)
    (hp : ∀ i < c29_tri k, Nat.Prime (p i))
    (hinc : ∀ i j, i < j → j < c29_tri k → p i < p j) :
    let P := ∏ i ∈ Finset.range (c29_tri k), p i ^ 2
    ∃ r₀ < P, ∀ i < c29_tri k, r₀ ≡ p i - (c29_blockOf k i + 1) [MOD p i ^ 2] :=
  c29_crt_prime_sq_system (c29_tri k) p (fun i => p i - (c29_blockOf k i + 1)) hp hinc

private lemma c34_harmonic_pow_two_le (B : ℕ) :
    (∑ a ∈ Finset.Icc (1 : ℕ) (2 ^ B), (1 : ℝ) / (a : ℝ)) ≤ (B : ℝ) + 1 := by
  induction B with
  | zero =>
    simp
  | succ B ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (B + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ B) ∪ Finset.Ioc (2 ^ B : ℕ) (2 ^ (B + 1)) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have hpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
      have hle : 2 ^ B ≤ 2 ^ (B + 1) := by
        rw [pow_succ]; omega
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ B)) (Finset.Ioc (2 ^ B : ℕ) (2 ^ (B + 1))) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at ha1 ha2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail :
        (∑ a ∈ Finset.Ioc (2 ^ B : ℕ) (2 ^ (B + 1)), (1 : ℝ) / (a : ℝ)) ≤ 1 := by
      have hle_each : ∀ a ∈ Finset.Ioc (2 ^ B : ℕ) (2 ^ (B + 1)),
          (1 : ℝ) / (a : ℝ) ≤ (1 : ℝ) / ((2 ^ B : ℕ) : ℝ) := by
        intro a ha
        simp only [Finset.mem_Ioc] at ha
        apply one_div_le_one_div_of_le
        · positivity
        · exact_mod_cast (le_of_lt ha.1)
      have hsum :
          (∑ a ∈ Finset.Ioc (2 ^ B : ℕ) (2 ^ (B + 1)), (1 : ℝ) / (a : ℝ)) ≤
            ∑ _a ∈ Finset.Ioc (2 ^ B : ℕ) (2 ^ (B + 1)), (1 : ℝ) / ((2 ^ B : ℕ) : ℝ) :=
        Finset.sum_le_sum hle_each
      have hconst :
          (∑ _a ∈ Finset.Ioc (2 ^ B : ℕ) (2 ^ (B + 1)), (1 : ℝ) / ((2 ^ B : ℕ) : ℝ)) = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.Ioc (2 ^ B : ℕ) (2 ^ (B + 1))).card = 2 ^ B := by
          rw [Nat.card_Ioc, pow_succ]
          omega
        rw [hcard]
        have hne : ((2 ^ B : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      linarith
    push_cast
    linarith

private lemma c34_sum_divisors_ap_le (P c B : ℕ) (hP : 1 ≤ P) (hPB : 2 * P ≤ 2 ^ B)
    (hc : c ≤ 2 * P) (hcop : Nat.Coprime P c) :
    (∑ u ∈ Finset.Icc (1 : ℕ) P, ((Nat.divisors (P * u + c)).card : ℝ)) ≤
      (P : ℝ) * (2 * (B : ℝ) + 6) := by
  have hstep1 :
      (∑ u ∈ Finset.Icc (1 : ℕ) P, (Nat.divisors (P * u + c)).card) ≤
        2 * ∑ a ∈ Finset.Icc (1 : ℕ) (2 * P),
          ((Finset.Icc (1 : ℕ) P).filter (fun u => a ∣ P * u + c)).card := by
    calc
      (∑ u ∈ Finset.Icc (1 : ℕ) P, (Nat.divisors (P * u + c)).card)
          ≤ ∑ u ∈ Finset.Icc (1 : ℕ) P,
              2 * ((Finset.Icc (1 : ℕ) (2 * P)).filter (fun a => a ∣ P * u + c)).card := by
        apply Finset.sum_le_sum
        intro u hu
        simp only [Finset.mem_Icc] at hu
        apply c28_divisors_hyperbola_card_le (P * u + c) (2 * P)
        · nlinarith
        · nlinarith
      _ = 2 * ∑ u ∈ Finset.Icc (1 : ℕ) P,
            ((Finset.Icc (1 : ℕ) (2 * P)).filter (fun a => a ∣ P * u + c)).card := by
        rw [Finset.mul_sum]
      _ = 2 * ∑ a ∈ Finset.Icc (1 : ℕ) (2 * P),
            ((Finset.Icc (1 : ℕ) P).filter (fun u => a ∣ P * u + c)).card := by
        congr 1
        simp only [Finset.card_filter]
        exact Finset.sum_comm
  have hstep1_real :
      (∑ u ∈ Finset.Icc (1 : ℕ) P, ((Nat.divisors (P * u + c)).card : ℝ)) ≤
        2 * ∑ a ∈ Finset.Icc (1 : ℕ) (2 * P),
          (((Finset.Icc (1 : ℕ) P).filter (fun u => a ∣ P * u + c)).card : ℝ) := by
    exact_mod_cast hstep1
  have hstep2 :
      (∑ a ∈ Finset.Icc (1 : ℕ) (2 * P),
        (((Finset.Icc (1 : ℕ) P).filter (fun u => a ∣ P * u + c)).card : ℝ)) ≤
        (P : ℝ) * ((B : ℝ) + 1) + (2 * P : ℝ) := by
    have hle_each : ∀ a ∈ Finset.Icc (1 : ℕ) (2 * P),
        (((Finset.Icc (1 : ℕ) P).filter (fun u => a ∣ P * u + c)).card : ℝ) ≤
          (P : ℝ) / (a : ℝ) + 1 := by
      intro a ha
      simp only [Finset.mem_Icc] at ha
      have hnat : ((Finset.Icc (1 : ℕ) P).filter (fun u => a ∣ P * u + c)).card ≤ P / a + 1 := by
        have h := c28_card_ap_dvd_le P c a hcop
        split_ifs at h
        · exact h
        · exact le_trans h (Nat.zero_le _)
      have hcast : (((Finset.Icc (1 : ℕ) P).filter (fun u => a ∣ P * u + c)).card : ℝ) ≤
          ((P / a : ℕ) : ℝ) + 1 := by
        exact_mod_cast hnat
      have hdiv : ((P / a : ℕ) : ℝ) ≤ (P : ℝ) / (a : ℝ) := Nat.cast_div_le
      linarith
    have hsub : Finset.Icc (1 : ℕ) (2 * P) ⊆ Finset.Icc (1 : ℕ) (2 ^ B) := by
      intro a ha
      simp only [Finset.mem_Icc] at ha ⊢
      omega
    have hharm :
        (∑ a ∈ Finset.Icc (1 : ℕ) (2 * P), (P : ℝ) / (a : ℝ)) ≤ (P : ℝ) * ((B : ℝ) + 1) := by
      calc
        (∑ a ∈ Finset.Icc (1 : ℕ) (2 * P), (P : ℝ) / (a : ℝ))
            = (P : ℝ) * ∑ a ∈ Finset.Icc (1 : ℕ) (2 * P), (1 : ℝ) / (a : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ ≤ (P : ℝ) * ∑ a ∈ Finset.Icc (1 : ℕ) (2 ^ B), (1 : ℝ) / (a : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro a _ _
          positivity
        _ ≤ (P : ℝ) * ((B : ℝ) + 1) := by
          exact mul_le_mul_of_nonneg_left (c34_harmonic_pow_two_le B) (by positivity)
    calc
      (∑ a ∈ Finset.Icc (1 : ℕ) (2 * P),
          (((Finset.Icc (1 : ℕ) P).filter (fun u => a ∣ P * u + c)).card : ℝ))
          ≤ ∑ a ∈ Finset.Icc (1 : ℕ) (2 * P), ((P : ℝ) / (a : ℝ) + 1) :=
        Finset.sum_le_sum hle_each
      _ = (∑ a ∈ Finset.Icc (1 : ℕ) (2 * P), (P : ℝ) / (a : ℝ)) +
            ((Finset.Icc (1 : ℕ) (2 * P)).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (∑ a ∈ Finset.Icc (1 : ℕ) (2 * P), (P : ℝ) / (a : ℝ)) + (2 * P : ℝ) := by
        have hcard : (Finset.Icc (1 : ℕ) (2 * P)).card = 2 * P := by
          rw [Nat.card_Icc]; omega
        rw [hcard]
        push_cast
        ring
      _ ≤ (P : ℝ) * ((B : ℝ) + 1) + (2 * P : ℝ) := by linarith
  linarith

private lemma c34_window_exists_u_near_tail (P r₀ k B : ℕ) (hP : 1 ≤ P) (hPB : 2 * P ≤ 2 ^ B)
    (hr₀ : r₀ < P) (hkR : k + 2 * B < P)
    (hcop : ∀ r < 2 * B, Nat.Coprime P (r₀ + k + 1 + r)) :
    ∃ u ∈ Finset.Icc (1 : ℕ) P,
      (∑ r ∈ Finset.range (2 * B),
        (c3_divCount (Set.Ici 1) (P * u + r₀ + k + 1 + r) : ℝ) / (2 : ℝ) ^ (r + 1)) ≤
        2 * (B : ℝ) + 6 := by
  have hsum_le :
      (∑ u ∈ Finset.Icc (1 : ℕ) P,
        ∑ r ∈ Finset.range (2 * B),
          (c3_divCount (Set.Ici 1) (P * u + r₀ + k + 1 + r) : ℝ) / (2 : ℝ) ^ (r + 1)) ≤
        (P : ℝ) * (2 * (B : ℝ) + 6) := by
    rw [Finset.sum_comm]
    have hterm : ∀ r ∈ Finset.range (2 * B),
        (∑ u ∈ Finset.Icc (1 : ℕ) P,
          (c3_divCount (Set.Ici 1) (P * u + r₀ + k + 1 + r) : ℝ) / (2 : ℝ) ^ (r + 1)) ≤
          ((1 : ℝ) / (2 : ℝ) ^ (r + 1)) * ((P : ℝ) * (2 * (B : ℝ) + 6)) := by
      intro r hr
      simp only [Finset.mem_range] at hr
      have hrew :
          (∑ u ∈ Finset.Icc (1 : ℕ) P,
            (c3_divCount (Set.Ici 1) (P * u + r₀ + k + 1 + r) : ℝ) / (2 : ℝ) ^ (r + 1)) =
          ((1 : ℝ) / (2 : ℝ) ^ (r + 1)) *
            ∑ u ∈ Finset.Icc (1 : ℕ) P,
              ((Nat.divisors (P * u + (r₀ + k + 1 + r))).card : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        have hpos : 0 < P * u + (r₀ + k + 1 + r) := by omega
        have heq : P * u + r₀ + k + 1 + r = P * u + (r₀ + k + 1 + r) := by omega
        rw [heq, c28_divCount_Ici_one_eq_card_divisors _ hpos]
        ring
      rw [hrew]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact c34_sum_divisors_ap_le P (r₀ + k + 1 + r) B hP hPB (by omega) (hcop r hr)
    calc
      (∑ r ∈ Finset.range (2 * B), ∑ u ∈ Finset.Icc (1 : ℕ) P,
          (c3_divCount (Set.Ici 1) (P * u + r₀ + k + 1 + r) : ℝ) / (2 : ℝ) ^ (r + 1))
          ≤ ∑ r ∈ Finset.range (2 * B),
              ((1 : ℝ) / (2 : ℝ) ^ (r + 1)) * ((P : ℝ) * (2 * (B : ℝ) + 6)) :=
        Finset.sum_le_sum hterm
      _ = (∑ r ∈ Finset.range (2 * B), (1 : ℝ) / (2 : ℝ) ^ (r + 1)) *
            ((P : ℝ) * (2 * (B : ℝ) + 6)) := by
        rw [Finset.sum_mul]
      _ ≤ 1 * ((P : ℝ) * (2 * (B : ℝ) + 6)) := by
        apply mul_le_mul_of_nonneg_right (c29_sum_inv_two_pow_succ_le_one (2 * B))
        positivity
      _ = (P : ℝ) * (2 * (B : ℝ) + 6) := one_mul _
  by_contra h
  push Not at h
  have hne : (Finset.Icc (1 : ℕ) P).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hP⟩⟩
  have hlt :
      (∑ _u ∈ Finset.Icc (1 : ℕ) P, (2 * (B : ℝ) + 6)) <
        ∑ u ∈ Finset.Icc (1 : ℕ) P,
          ∑ r ∈ Finset.range (2 * B),
            (c3_divCount (Set.Ici 1) (P * u + r₀ + k + 1 + r) : ℝ) / (2 : ℝ) ^ (r + 1) :=
    Finset.sum_lt_sum_of_nonempty hne h
  have hconst : (∑ _u ∈ Finset.Icc (1 : ℕ) P, (2 * (B : ℝ) + 6)) = (P : ℝ) * (2 * (B : ℝ) + 6) := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have hcard : P + 1 - 1 = P := by omega
    rw [hcard]
  linarith

private lemma c34_window_tail_le (P r₀ u k B : ℕ) (hP : 1 ≤ P) (hPB : 2 * P ≤ 2 ^ B)
    (hr₀ : r₀ < P) (hu : u ≤ P) (hkR : k + 2 * B < P)
    (hnear : (∑ r ∈ Finset.range (2 * B),
      (c3_divCount (Set.Ici 1) (P * u + r₀ + k + 1 + r) : ℝ) / (2 : ℝ) ^ (r + 1)) ≤
        2 * (B : ℝ) + 6) :
    c2_divTail (Set.Ici 1) (P * u + r₀ + k) ≤ 2 * (B : ℝ) + 7 := by
  rw [c28_divTail_split_head_tail (Set.Ici 1) (P * u + r₀ + k) (2 * B)]
  have hfar_le : c2_divTail (Set.Ici 1) (P * u + r₀ + k + 2 * B) ≤ (2 : ℝ) ^ (2 * B) := by
    have h1 := c29_divTail_Ici_one_le (P * u + r₀ + k + 2 * B)
    have hnat := c32_window_far_tail_nat_bound P r₀ u k B hP hPB hr₀ hu hkR
    have hcast : (((P * u + r₀ + k + 2 * B) + 2 : ℕ) : ℝ) ≤ ((2 ^ (2 * B) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have h2 : ((P * u + r₀ + k + 2 * B : ℕ) : ℝ) + 2 ≤ (2 : ℝ) ^ (2 * B) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow] using hcast
    linarith
  have hfar_div :
      c2_divTail (Set.Ici 1) (P * u + r₀ + k + 2 * B) / (2 : ℝ) ^ (2 * B) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hfar_le
  linarith

private noncomputable def c35_cycloVal (D u : ℕ) : ℕ :=
  ((Polynomial.cyclotomic D ℤ).eval ((4 * D * u : ℕ) : ℤ)).natAbs

private lemma c35_cyclotomic_eval_coprime_four_mul (D u : ℕ) (hD : 2 ≤ D) :
    Nat.Coprime (c35_cycloVal D u) (4 * D) := by
  have h0 : (Polynomial.cyclotomic D ℤ).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.cyclotomic_coeff_zero ℤ (by omega)]
  have hdvd : ((4 * D * u : ℕ) : ℤ) - 0 ∣
      (Polynomial.cyclotomic D ℤ).eval ((4 * D * u : ℕ) : ℤ) - (Polynomial.cyclotomic D ℤ).eval 0 :=
    Polynomial.sub_dvd_eval_sub ((4 * D * u : ℕ) : ℤ) 0 (Polynomial.cyclotomic D ℤ)
  rw [sub_zero, h0] at hdvd
  have h4D : ((4 * D : ℕ) : ℤ) ∣ (Polynomial.cyclotomic D ℤ).eval ((4 * D * u : ℕ) : ℤ) - 1 :=
    dvd_trans (by exact_mod_cast dvd_mul_right (4 * D) u) hdvd
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (c35_cycloVal D u) (4 * D)
  have hg1 : (g : ℤ) ∣ (Polynomial.cyclotomic D ℤ).eval ((4 * D * u : ℕ) : ℤ) := by
    have : g ∣ ((Polynomial.cyclotomic D ℤ).eval ((4 * D * u : ℕ) : ℤ)).natAbs :=
      Nat.gcd_dvd_left _ _
    exact Int.natCast_dvd.mpr this
  have hg2 : (g : ℤ) ∣ ((4 * D : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hg3 : (g : ℤ) ∣ (Polynomial.cyclotomic D ℤ).eval ((4 * D * u : ℕ) : ℤ) - 1 :=
    dvd_trans hg2 h4D
  have hg_one : (g : ℤ) ∣ 1 := by
    have hsub := dvd_sub hg1 hg3
    ring_nf at hsub
    exact hsub
  have : g ∣ 1 := Int.natCast_dvd_natCast.mp hg_one
  exact Nat.eq_one_of_dvd_one this

private lemma c35_cycloVal_dvd_pow_sub_one (D u : ℕ) (hD : 2 ≤ D) :
    ((c35_cycloVal D u : ℕ) : ℤ) ∣ (((4 * D * u : ℕ) : ℤ) ^ D - 1) := by
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < D) ℤ
  have hpoly_dvd : Polynomial.cyclotomic D ℤ ∣ Polynomial.X ^ D - 1 := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self D (by omega))
  rcases hpoly_dvd with ⟨q, hq⟩
  have heval : (((4 * D * u : ℕ) : ℤ) ^ D - 1) =
      (Polynomial.cyclotomic D ℤ).eval ((4 * D * u : ℕ) : ℤ) * q.eval ((4 * D * u : ℕ) : ℤ) := by
    have := congr_arg (Polynomial.eval ((4 * D * u : ℕ) : ℤ)) hq
    simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_mul] using this
  have habs : ((c35_cycloVal D u : ℕ) : ℤ) ∣ (Polynomial.cyclotomic D ℤ).eval ((4 * D * u : ℕ) : ℤ) :=
    Int.natCast_dvd.mpr (dvd_refl _)
  rw [heval]
  exact dvd_mul_of_dvd_left habs _

private lemma c36_prime_mod_one_of_dvd_cycloVal (D u p : ℕ) (hD : 2 ≤ D)
    (hp : p.Prime) (hdvd : p ∣ c35_cycloVal D u) :
    p ≡ 1 [MOD D] := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime (c35_cycloVal D u) (4 * D) :=
    c35_cyclotomic_eval_coprime_four_mul D u hD
  have hndvd4D : ¬ p ∣ 4 * D := fun h => by
    have h1 : p ∣ Nat.gcd (c35_cycloVal D u) (4 * D) := Nat.dvd_gcd hdvd h
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hndvdD : ¬ p ∣ D := fun h => hndvd4D (dvd_mul_of_dvd_right h 4)
  have : NeZero (D : ZMod p) := ⟨by
    intro h0
    exact hndvdD ((ZMod.natCast_eq_zero_iff D p).mp h0)⟩
  have hzdvd : (p : ℤ) ∣ (Polynomial.cyclotomic D ℤ).eval ((4 * D * u : ℕ) : ℤ) := by
    rw [← Int.dvd_natAbs]
    exact_mod_cast hdvd
  have hmap : Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.cyclotomic D ℤ) =
      Polynomial.cyclotomic D (ZMod p) :=
    Polynomial.map_cyclotomic D (Int.castRingHom (ZMod p))
  have hroot : (Polynomial.cyclotomic D (ZMod p)).IsRoot ((4 * D * u : ℕ) : ZMod p) := by
    rw [Polynomial.IsRoot, ← hmap]
    have h1 := Polynomial.eval_map_apply (Int.castRingHom (ZMod p))
      ((4 * D * u : ℕ) : ℤ) (p := Polynomial.cyclotomic D ℤ)
    have hzero : (((Polynomial.cyclotomic D ℤ).eval ((4 * D * u : ℕ) : ℤ) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hzdvd
    simpa only [eq_intCast, Int.cast_natCast] using h1.trans hzero
  have hprim : IsPrimitiveRoot ((4 * D * u : ℕ) : ZMod p) D :=
    (Polynomial.isRoot_cyclotomic_iff (n := D) (μ := ((4 * D * u : ℕ) : ZMod p))).mp hroot
  have hne : ((4 * D * u : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hpow := hprim.pow_eq_one
    rw [h0, zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  have hfermat : ((4 * D * u : ℕ) : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one hne
  have hdvd_sub : D ∣ p - 1 := by
    rw [hprim.eq_orderOf]
    exact orderOf_dvd_of_pow_eq_one hfermat
  rcases hdvd_sub with ⟨k, hk⟩
  have hp1 : 1 ≤ p := hp.one_le
  rw [Nat.ModEq]
  have hp_eq : p = 1 + D * k := by omega
  rw [hp_eq, Nat.add_mul_mod_self_left]

private lemma c36_dvd_cycloVal_of_modEq (D M u v : ℕ) (huv : u ≡ v [MOD M])
    (hdvd : M ∣ c35_cycloVal D u) :
    M ∣ c35_cycloVal D v := by
  have hsub : (M : ℤ) ∣ ((4 * D * u : ℕ) : ℤ) - ((4 * D * v : ℕ) : ℤ) := by
    have h1 : (M : ℤ) ∣ (u : ℤ) - (v : ℤ) := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr huv.symm)
    rcases h1 with ⟨k, hk⟩
    refine ⟨(4 * D : ℕ) * k, ?_⟩
    push_cast
    linear_combination (4 : ℤ) * (D : ℤ) * hk
  have heval_dvd : (M : ℤ) ∣
      (Polynomial.cyclotomic D ℤ).eval ((4 * D * u : ℕ) : ℤ) -
        (Polynomial.cyclotomic D ℤ).eval ((4 * D * v : ℕ) : ℤ) :=
    dvd_trans hsub (Polynomial.sub_dvd_eval_sub _ _ (Polynomial.cyclotomic D ℤ))
  have hu_dvd : (M : ℤ) ∣ (Polynomial.cyclotomic D ℤ).eval ((4 * D * u : ℕ) : ℤ) := by
    rw [← Int.dvd_natAbs]
    exact_mod_cast hdvd
  have hv_dvd : (M : ℤ) ∣ (Polynomial.cyclotomic D ℤ).eval ((4 * D * v : ℕ) : ℤ) := by
    have := dvd_sub hu_dvd heval_dvd
    simpa only [sub_sub_cancel] using this
  have : (M : ℤ) ∣ (c35_cycloVal D v : ℤ) := by
    unfold c35_cycloVal
    exact Int.dvd_natAbs.mpr hv_dvd
  exact_mod_cast this

private lemma c36_sub_one_mul_padicVal_factorial_le (p n : ℕ) (hp : p.Prime) :
    (p - 1) * padicValNat p n.factorial ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  set k : ℕ := Nat.log p n + 1
  have hvp : padicValNat p n.factorial = ∑ i ∈ Finset.Ico 1 (k + 1), n / p ^ i :=
    padicValNat_factorial (Nat.lt_succ_of_le (Nat.le_succ _))
  have hgeom : (p - 1) * (∑ j ∈ Finset.range k, p ^ j) + 1 = p ^ k := by
    clear hvp
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hp1 : 1 ≤ p := hp.one_le
      have hstep : p ^ m + (p - 1) * p ^ m = p ^ (m + 1) := by
        rw [pow_succ']
        have : 1 + (p - 1) = p := by omega
        calc p ^ m + (p - 1) * p ^ m = (1 + (p - 1)) * p ^ m := by ring
          _ = p * p ^ m := by rw [this]
      omega
  have hsum_le : (∑ i ∈ Finset.Ico 1 (k + 1), n / p ^ i) * p ^ k ≤
      n * ∑ j ∈ Finset.range k, p ^ j := by
    rw [Finset.sum_mul, Finset.mul_sum]
    have hstep1 : ∑ i ∈ Finset.Ico 1 (k + 1), (n / p ^ i) * p ^ k ≤
        ∑ i ∈ Finset.Ico 1 (k + 1), n * p ^ (k - i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [Finset.mem_Ico] at hi
      have hpow : p ^ k = p ^ i * p ^ (k - i) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self n (p ^ i))
    have hstep2 : ∑ i ∈ Finset.Ico 1 (k + 1), n * p ^ (k - i) ≤
        ∑ j ∈ Finset.range k, n * p ^ j := by
      have hinj : Set.InjOn (fun i => k - i) (Finset.Ico 1 (k + 1)) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
        dsimp only at hab
        omega
      have hsub : (Finset.Ico 1 (k + 1)).image (fun i => k - i) ⊆ Finset.range k := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        simp only [Finset.mem_Ico] at hi
        simp only [Finset.mem_range]
        omega
      rw [← Finset.sum_image (f := fun j => n * p ^ j) hinj]
      exact Finset.sum_le_sum_of_subset hsub
    exact hstep1.trans hstep2
  have hmul : ((p - 1) * padicValNat p n.factorial) * p ^ k ≤ n * p ^ k := by
    rw [hvp, mul_assoc]
    calc (p - 1) * ((∑ i ∈ Finset.Ico 1 (k + 1), n / p ^ i) * p ^ k)
        ≤ (p - 1) * (n * ∑ j ∈ Finset.range k, p ^ j) := Nat.mul_le_mul_left _ hsum_le
      _ = n * ((p - 1) * ∑ j ∈ Finset.range k, p ^ j) := by ring
      _ ≤ n * p ^ k := Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos k)

private lemma c36_exists_mul_pow_lt_two_pow (C d K : ℕ) :
    ∃ k ≥ K, C * k ^ d < 2 ^ k := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 1 / ((C : ℝ) + 1) := by positivity
  have hev := (Metric.tendsto_atTop.mp hlim) (1 / ((C : ℝ) + 1)) hpos
  rcases hev with ⟨N, hN⟩
  refine ⟨max K N, le_max_left _ _, ?_⟩
  set k : ℕ := max K N
  have hk := hN k (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hC1 : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have hmul : ((C : ℝ) + 1) * (k : ℝ) ^ d < (2 : ℝ) ^ k := by
    rw [div_lt_div_iff₀ h2k hC1] at hk
    linarith
  have hreal : ((C * k ^ d : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    push_cast
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) ^ d := by positivity
    nlinarith
  exact_mod_cast hreal

private lemma c36_cycloVal_bounds (D u : ℕ) (hD : 2 ≤ D) (hu : 1 ≤ u) :
    (4 * u) ^ Nat.totient D ≤ c35_cycloVal D u ∧ c35_cycloVal D u ≤ (8 * D * u) ^ D := by
  have hDpos : 0 < D := by omega
  have hD0 : D ≠ 0 := by omega
  set x : ℕ := 4 * D * u
  have hmap : Polynomial.map (Int.castRingHom ℂ) (Polynomial.cyclotomic D ℤ) =
      Polynomial.cyclotomic D ℂ :=
    Polynomial.map_cyclotomic D (Int.castRingHom ℂ)
  have heval : (((Polynomial.cyclotomic D ℤ).eval (x : ℤ) : ℤ) : ℂ) =
      (Polynomial.cyclotomic D ℂ).eval (x : ℂ) := by
    have h1 := Polynomial.eval_map_apply (Int.castRingHom ℂ) (x : ℤ)
      (p := Polynomial.cyclotomic D ℤ)
    rw [hmap] at h1
    simpa only [eq_intCast, Int.cast_natCast] using h1.symm
  have hprim_exp : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / D)) D :=
    Complex.isPrimitiveRoot_exp D hD0
  have hcycl : Polynomial.cyclotomic D ℂ =
      ∏ μ ∈ primitiveRoots D ℂ, (Polynomial.X - Polynomial.C μ) :=
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim_exp
  have hcard : (primitiveRoots D ℂ).card = Nat.totient D :=
    hprim_exp.card_primitiveRoots
  have hnorm_eq : (c35_cycloVal D u : ℝ) =
      ‖(((Polynomial.cyclotomic D ℤ).eval (x : ℤ) : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    set z : ℤ := (Polynomial.cyclotomic D ℤ).eval (x : ℤ)
    have h1 : (c35_cycloVal D u : ℤ) = |z| := by
      unfold c35_cycloVal
      exact Int.natCast_natAbs _
    have h2 : ((c35_cycloVal D u : ℤ) : ℝ) = |(z : ℝ)| := by
      rw [h1, Int.cast_abs]
    simpa only [Int.cast_natCast] using h2
  have hnorm_prod : (c35_cycloVal D u : ℝ) = ∏ μ ∈ primitiveRoots D ℂ, ‖(x : ℂ) - μ‖ := by
    rw [hnorm_eq, heval, hcycl, Polynomial.eval_prod, norm_prod]
    refine Finset.prod_congr rfl fun μ _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hmu_norm : ∀ μ ∈ primitiveRoots D ℂ, ‖μ‖ = 1 := by
    intro μ hμ
    have hpμ : IsPrimitiveRoot μ D := (mem_primitiveRoots hDpos).mp hμ
    have hpow : ‖μ‖ ^ D = 1 := by rw [← norm_pow, hpμ.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg μ) hD0).mp hpow
  have hx_ge : (4 * u : ℝ) + 1 ≤ (x : ℝ) := by
    have : 4 * u + 1 ≤ 4 * D * u := by nlinarith
    exact_mod_cast this
  have hx_le : (x : ℝ) + 1 ≤ (8 * D * u : ℝ) := by
    have : 4 * D * u + 1 ≤ 8 * D * u := by nlinarith
    exact_mod_cast this
  have hprod_le : ∀ (s : Finset ℂ) (f g : ℂ → ℝ),
      (∀ μ ∈ s, 0 ≤ f μ) → (∀ μ ∈ s, f μ ≤ g μ) → ∏ μ ∈ s, f μ ≤ ∏ μ ∈ s, g μ := by
    intro s f g hf hfg
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, le_refl]
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
      have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a t))
      have hft : 0 ≤ ∏ μ ∈ t, f μ :=
        Finset.prod_nonneg fun μ hμ => hf μ (Finset.mem_insert_of_mem hμ)
      exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
        (ih (fun μ hμ => hf μ (Finset.mem_insert_of_mem hμ))
            (fun μ hμ => hfg μ (Finset.mem_insert_of_mem hμ))) hft hga
  constructor
  · have hlow : (((4 * u : ℕ) : ℝ)) ^ Nat.totient D ≤ (c35_cycloVal D u : ℝ) := by
      rw [hnorm_prod, ← hcard, ← Finset.prod_const]
      refine hprod_le _ _ _ (fun _ _ => by positivity) (fun μ hμ => ?_)
      have h1 : (x : ℝ) - 1 ≤ ‖(x : ℂ) - μ‖ := by
        have htri := norm_sub_norm_le (x : ℂ) μ
        rw [Complex.norm_natCast, hmu_norm μ hμ] at htri
        exact htri
      have h2 : ((4 * u : ℕ) : ℝ) = (4 * u : ℝ) := by push_cast; rfl
      linarith
    exact_mod_cast hlow
  · have hup : (c35_cycloVal D u : ℝ) ≤ (((8 * D * u : ℕ) : ℝ)) ^ D := by
      have hstep : (c35_cycloVal D u : ℝ) ≤ (((8 * D * u : ℕ) : ℝ)) ^ Nat.totient D := by
        rw [hnorm_prod, ← hcard, ← Finset.prod_const]
        refine hprod_le _ _ _ (fun _ _ => norm_nonneg _) (fun μ hμ => ?_)
        have htri := norm_sub_le (x : ℂ) μ
        rw [Complex.norm_natCast, hmu_norm μ hμ] at htri
        have h2 : ((8 * D * u : ℕ) : ℝ) = (8 * D * u : ℝ) := by push_cast; rfl
        linarith
      have hbase : (1 : ℝ) ≤ ((8 * D * u : ℕ) : ℝ) := by
        have : 1 ≤ 8 * D * u := by nlinarith
        exact_mod_cast this
      exact hstep.trans (pow_le_pow_right₀ hbase (Nat.totient_le D))
    exact_mod_cast hup

private lemma c36_lift_unique_cycloVal (D p e u₁ u₂ : ℕ) (hD : 2 ≤ D) (hp : p.Prime)
    (hndvd : ¬ p ∣ 4 * D) (he : 1 ≤ e)
    (h1 : p ^ (e + 1) ∣ c35_cycloVal D u₁)
    (h2 : p ^ (e + 1) ∣ c35_cycloVal D u₂)
    (hmod : u₁ % p ^ e = u₂ % p ^ e) :
    u₁ % p ^ (e + 1) = u₂ % p ^ (e + 1) := by
  have hpe_dvd_u : ((p ^ e : ℕ) : ℤ) ∣ (u₂ : ℤ) - (u₁ : ℤ) :=
    Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmod)
  rcases hpe_dvd_u with ⟨t, ht⟩
  push_cast at ht
  set a₁ : ℤ := ((4 * D * u₁ : ℕ) : ℤ)
  set a₂ : ℤ := ((4 * D * u₂ : ℕ) : ℤ)
  set q : ℤ := (p : ℤ) ^ e
  set c : ℤ := (4 * D : ℕ) * t
  have ha2 : a₂ = c * q + a₁ := by
    simp only [a₁, a₂, c, q]
    push_cast
    linear_combination (4 : ℤ) * (D : ℤ) * ht
  have hd1 : (p : ℤ) ^ (e + 1) ∣ a₁ ^ D - 1 := by
    have h1' : (p : ℤ) ^ (e + 1) ∣ (c35_cycloVal D u₁ : ℤ) := by exact_mod_cast h1
    exact dvd_trans h1' (c35_cycloVal_dvd_pow_sub_one D u₁ hD)
  have hd2 : (p : ℤ) ^ (e + 1) ∣ a₂ ^ D - 1 := by
    have h2' : (p : ℤ) ^ (e + 1) ∣ (c35_cycloVal D u₂ : ℤ) := by exact_mod_cast h2
    exact dvd_trans h2' (c35_cycloVal_dvd_pow_sub_one D u₂ hD)
  have hdiff : (p : ℤ) ^ (e + 1) ∣ a₂ ^ D - a₁ ^ D := by
    have := dvd_sub hd2 hd1
    simpa only [sub_sub_sub_cancel_right] using this
  have hsum : a₂ ^ D =
      a₁ ^ D + c * q * a₁ ^ (D - 1) * (D : ℤ) +
        ∑ i ∈ Finset.range (D - 1),
          (c * q) ^ (i + 2) * a₁ ^ (D - (i + 2)) * (D.choose (i + 2) : ℤ) := by
    rw [ha2, add_pow]
    have hsplit : D + 1 = (D - 1) + 2 := by omega
    rw [hsplit, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      mul_one, pow_one, Nat.choose_one_right]
    ring
  have htail : (p : ℤ) ^ (e + 1) ∣
      ∑ i ∈ Finset.range (D - 1),
        (c * q) ^ (i + 2) * a₁ ^ (D - (i + 2)) * (D.choose (i + 2) : ℤ) := by
    refine Finset.dvd_sum fun i _ => ?_
    have hq2 : (p : ℤ) ^ (e + 1) ∣ q ^ 2 := by
      simp only [q, ← pow_mul]
      exact pow_dvd_pow (p : ℤ) (by omega)
    have hcq : q ^ 2 ∣ (c * q) ^ (i + 2) := by
      rw [mul_pow, pow_add q i 2]
      exact dvd_mul_of_dvd_right (dvd_mul_left (q ^ 2) (q ^ i)) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hq2 hcq) _) _
  have hlin : (p : ℤ) ^ (e + 1) ∣ c * q * a₁ ^ (D - 1) * (D : ℤ) := by
    have hsub_eq : a₂ ^ D - a₁ ^ D =
        c * q * a₁ ^ (D - 1) * (D : ℤ) +
          ∑ i ∈ Finset.range (D - 1),
            (c * q) ^ (i + 2) * a₁ ^ (D - (i + 2)) * (D.choose (i + 2) : ℤ) := by
      linarith [hsum]
    rw [hsub_eq] at hdiff
    have := dvd_sub hdiff htail
    simpa only [add_sub_cancel_right] using this
  have hp_dvd : (p : ℤ) ∣ ((4 * D : ℕ) : ℤ) * (D : ℤ) * a₁ ^ (D - 1) * t := by
    have hrew : (p : ℤ) ^ (e + 1) = q * (p : ℤ) := by simp only [q, pow_succ]
    have hrew2 : c * q * a₁ ^ (D - 1) * (D : ℤ) =
        q * (((4 * D : ℕ) : ℤ) * (D : ℤ) * a₁ ^ (D - 1) * t) := by
      simp only [c]; ring
    rw [hrew, hrew2] at hlin
    have hq0 : q ≠ 0 := pow_ne_zero e (Int.natCast_ne_zero.mpr hp.ne_zero)
    exact (mul_dvd_mul_iff_left hq0).mp hlin
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hndvd4D_int : ¬ (p : ℤ) ∣ ((4 * D : ℕ) : ℤ) := by
    intro h; exact hndvd (by exact_mod_cast h)
  have hndvdD_int : ¬ (p : ℤ) ∣ (D : ℤ) := fun h =>
    hndvd4D_int (by push_cast; exact dvd_mul_of_dvd_right h 4)
  have hndvd_a1 : ¬ (p : ℤ) ∣ a₁ := by
    intro ha
    have hpa1D : (p : ℤ) ∣ a₁ ^ D := dvd_pow ha (by omega)
    have hpd1 : (p : ℤ) ∣ a₁ ^ D - 1 := dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hd1
    have hp1 : (p : ℤ) ∣ (1 : ℤ) := by
      have := dvd_sub hpa1D hpd1
      simpa only [sub_sub_cancel] using this
    exact hp_int.not_dvd_one hp1
  have hpt : (p : ℤ) ∣ t := by
    rcases hp_int.dvd_or_dvd hp_dvd with hL | ht'
    · rcases hp_int.dvd_or_dvd hL with hL2 | ha_pow
      · rcases hp_int.dvd_or_dvd hL2 with h4D | hD'
        · exact absurd h4D hndvd4D_int
        · exact absurd hD' hndvdD_int
      · exact absurd (hp_int.dvd_of_dvd_pow ha_pow) hndvd_a1
    · exact ht'
  have hpe1_dvd : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (u₂ : ℤ) - (u₁ : ℤ) := by
    rcases hpt with ⟨s, rfl⟩
    refine ⟨s, ?_⟩
    rw [ht]
    push_cast
    rw [pow_succ]
    ring
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hpe1_dvd)

private lemma c36_card_mod_pow_dvd_cycloVal_le (D p e : ℕ) (hD : 2 ≤ D) (hp : p.Prime)
    (hndvd : ¬ p ∣ 4 * D) (he : 1 ≤ e) :
    ((Finset.range (p ^ e)).filter (fun u => p ^ e ∣ c35_cycloVal D u)).card ≤
      Nat.totient D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  clear he
  induction k with
  | zero =>
    simp only [zero_add, pow_one]
    have : Fact p.Prime := ⟨hp⟩
    have h4D_ne : ((4 * D : ℕ) : ZMod p) ≠ 0 := by
      intro h0; exact hndvd ((ZMod.natCast_eq_zero_iff (4 * D) p).mp h0)
    have hmap : Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.cyclotomic D ℤ) =
        Polynomial.cyclotomic D (ZMod p) :=
      Polynomial.map_cyclotomic D (Int.castRingHom (ZMod p))
    let f : ℕ → ZMod p := fun u => ((4 * D * u : ℕ) : ZMod p)
    have hmaps : ∀ u ∈ (Finset.range p).filter (fun u => p ∣ c35_cycloVal D u),
        f u ∈ (Polynomial.cyclotomic D (ZMod p)).roots.toFinset := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.cyclotomic_ne_zero D (ZMod p))]
      rw [Polynomial.IsRoot, ← hmap]
      have hzdvd : (p : ℤ) ∣ (Polynomial.cyclotomic D ℤ).eval ((4 * D * u : ℕ) : ℤ) := by
        rw [← Int.dvd_natAbs]
        exact_mod_cast hu.2
      have h1 := Polynomial.eval_map_apply (Int.castRingHom (ZMod p))
        ((4 * D * u : ℕ) : ℤ) (p := Polynomial.cyclotomic D ℤ)
      have hzero : (((Polynomial.cyclotomic D ℤ).eval ((4 * D * u : ℕ) : ℤ) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hzdvd
      simpa only [f, eq_intCast, Int.cast_natCast] using h1.trans hzero
    have hinj : Set.InjOn f ((Finset.range p).filter (fun u => p ∣ c35_cycloVal D u)) := by
      intro u₁ hu₁ u₂ hu₂ hfeq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
      have hmul : ((4 * D : ℕ) : ZMod p) * (u₁ : ZMod p) =
          ((4 * D : ℕ) : ZMod p) * (u₂ : ZMod p) := by
        simpa only [f, Nat.cast_mul] using hfeq
      have hu_eq : (u₁ : ZMod p) = (u₂ : ZMod p) := mul_left_cancel₀ h4D_ne hmul
      have hmod : u₁ ≡ u₂ [MOD p] := (ZMod.natCast_eq_natCast_iff u₁ u₂ p).mp hu_eq
      rw [Nat.ModEq, Nat.mod_eq_of_lt hu₁.1, Nat.mod_eq_of_lt hu₂.1] at hmod
      exact hmod
    calc ((Finset.range p).filter (fun u => p ∣ c35_cycloVal D u)).card
        ≤ (Polynomial.cyclotomic D (ZMod p)).roots.toFinset.card :=
          Finset.card_le_card_of_injOn f hmaps hinj
      _ ≤ (Polynomial.cyclotomic D (ZMod p)).roots.card := Multiset.toFinset_card_le _
      _ ≤ (Polynomial.cyclotomic D (ZMod p)).natDegree := Polynomial.card_roots' _
      _ = Nat.totient D := Polynomial.natDegree_cyclotomic D (ZMod p)
  | succ m ih =>
    let g : ℕ → ℕ := fun u => u % p ^ (m + 1)
    have hmaps : ∀ u ∈ (Finset.range (p ^ (m + 1 + 1))).filter
        (fun u => p ^ (m + 1 + 1) ∣ c35_cycloVal D u),
        g u ∈ (Finset.range (p ^ (m + 1))).filter (fun u => p ^ (m + 1) ∣ c35_cycloVal D u) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
      refine ⟨Nat.mod_lt u (pow_pos hp.pos _), ?_⟩
      have hd1 : p ^ (m + 1) ∣ c35_cycloVal D u :=
        dvd_trans (pow_dvd_pow p (Nat.le_succ _)) hu.2
      exact c36_dvd_cycloVal_of_modEq D (p ^ (m + 1)) u (g u) (Nat.mod_modEq u _).symm hd1
    have hinj : Set.InjOn g ((Finset.range (p ^ (m + 1 + 1))).filter
        (fun u => p ^ (m + 1 + 1) ∣ c35_cycloVal D u)) := by
      intro u₁ hu₁ u₂ hu₂ hgeq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
      have hmod := c36_lift_unique_cycloVal D p (m + 1) u₁ u₂ hD hp hndvd (by omega)
        hu₁.2 hu₂.2 hgeq
      rw [Nat.mod_eq_of_lt hu₁.1, Nat.mod_eq_of_lt hu₂.1] at hmod
      exact hmod
    exact (Finset.card_le_card_of_injOn g hmaps hinj).trans ih

private lemma c36_padicVal_prod_cycloVal_le (D U₀ p : ℕ) (hD : 2 ≤ D) (hU₀ : 1 ≤ U₀)
    (hp : p.Prime) (hndvd : ¬ p ∣ 4 * D) :
    padicValNat p (∏ u ∈ Finset.Icc 1 U₀, c35_cycloVal D u) ≤
      Nat.totient D * (padicValNat p U₀.factorial + Nat.log p ((8 * D * U₀) ^ D)) := by
  have : Fact p.Prime := ⟨hp⟩
  set U : ℕ := (8 * D * U₀) ^ D
  set E : ℕ := Nat.log p U
  have ha_pos : ∀ u ∈ Finset.Icc 1 U₀, 1 ≤ c35_cycloVal D u ∧ c35_cycloVal D u ≤ U := by
    intro u hu
    simp only [Finset.mem_Icc] at hu
    have hb := c36_cycloVal_bounds D u hD hu.1
    refine ⟨?_, ?_⟩
    · have h1 : 1 ≤ (4 * u) ^ Nat.totient D := Nat.one_le_pow _ _ (by omega)
      exact h1.trans hb.1
    · exact hb.2.trans (Nat.pow_le_pow_left (by nlinarith) D)
  have hvp_prod : padicValNat p (∏ u ∈ Finset.Icc 1 U₀, c35_cycloVal D u) =
      ∑ u ∈ Finset.Icc 1 U₀, padicValNat p (c35_cycloVal D u) := by
    have hne : ∀ u ∈ Finset.Icc 1 U₀, c35_cycloVal D u ≠ 0 := fun u hu => by
      have := (ha_pos u hu).1; omega
    rw [← Nat.factorization_def _ hp, Nat.factorization_prod hne, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun u _ => Nat.factorization_def _ hp
  have hvp_eq_card : ∀ u ∈ Finset.Icc 1 U₀,
      padicValNat p (c35_cycloVal D u) =
        ∑ e ∈ Finset.Icc 1 E, if p ^ e ∣ c35_cycloVal D u then 1 else 0 := by
    intro u hu
    set v : ℕ := padicValNat p (c35_cycloVal D u)
    have ha_ne : c35_cycloVal D u ≠ 0 := by have := (ha_pos u hu).1; omega
    have hv_le : v ≤ E := by
      have hpv : p ^ v ≤ U :=
        (Nat.le_of_dvd (by omega) pow_padicValNat_dvd).trans (ha_pos u hu).2
      exact Nat.le_log_of_pow_le hp.one_lt hpv
    rw [← Finset.card_filter]
    have hfilt : (Finset.Icc 1 E).filter (fun e => p ^ e ∣ c35_cycloVal D u) = Finset.Icc 1 v := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_Icc, padicValNat_dvd_iff_le ha_ne]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  rw [hvp_prod, Finset.sum_congr rfl hvp_eq_card, Finset.sum_comm]
  have hlayer : ∀ e ∈ Finset.Icc 1 E,
      (∑ u ∈ Finset.Icc 1 U₀, if p ^ e ∣ c35_cycloVal D u then 1 else 0) ≤
        Nat.totient D * (U₀ / p ^ e + 1) := by
    intro e he
    simp only [Finset.mem_Icc] at he
    rw [← Finset.card_filter]
    set q : ℕ := p ^ e
    have hq_pos : 0 < q := pow_pos hp.pos e
    set R := (Finset.range q).filter (fun r => q ∣ c35_cycloVal D r)
    let f : ℕ → ℕ × ℕ := fun u => (u / q, u % q)
    have hmaps : ∀ u ∈ (Finset.Icc 1 U₀).filter (fun u => q ∣ c35_cycloVal D u),
        f u ∈ (Finset.range (U₀ / q + 1)) ×ˢ R := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_Icc] at hu
      simp only [f, Finset.mem_product, Finset.mem_range, R, Finset.mem_filter]
      refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hu.1.2), Nat.mod_lt u hq_pos, ?_⟩
      exact c36_dvd_cycloVal_of_modEq D q u (u % q) (Nat.mod_modEq u q).symm hu.2
    have hinj : Set.InjOn f ((Finset.Icc 1 U₀).filter (fun u => q ∣ c35_cycloVal D u)) := by
      intro u₁ _ u₂ _ hfeq
      have h1 : u₁ / q = u₂ / q := congrArg Prod.fst hfeq
      have h2 : u₁ % q = u₂ % q := congrArg Prod.snd hfeq
      calc u₁ = q * (u₁ / q) + u₁ % q := (Nat.div_add_mod u₁ q).symm
        _ = q * (u₂ / q) + u₂ % q := by rw [h1, h2]
        _ = u₂ := Nat.div_add_mod u₂ q
    calc ((Finset.Icc 1 U₀).filter (fun u => q ∣ c35_cycloVal D u)).card
        ≤ ((Finset.range (U₀ / q + 1)) ×ˢ R).card := Finset.card_le_card_of_injOn f hmaps hinj
      _ = (U₀ / q + 1) * R.card := by rw [Finset.card_product, Finset.card_range]
      _ ≤ (U₀ / q + 1) * Nat.totient D :=
          Nat.mul_le_mul_left _ (c36_card_mod_pow_dvd_cycloVal_le D p e hD hp hndvd he.1)
      _ = Nat.totient D * (U₀ / q + 1) := mul_comm _ _
  calc ∑ e ∈ Finset.Icc 1 E, ∑ u ∈ Finset.Icc 1 U₀, (if p ^ e ∣ c35_cycloVal D u then 1 else 0)
      ≤ ∑ e ∈ Finset.Icc 1 E, Nat.totient D * (U₀ / p ^ e + 1) := Finset.sum_le_sum hlayer
    _ = Nat.totient D * ((∑ e ∈ Finset.Icc 1 E, U₀ / p ^ e) + E) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
          mul_one, Nat.add_sub_cancel]
    _ = Nat.totient D * (padicValNat p U₀.factorial + E) := by
        congr 2
        have hU₀_le : U₀ ≤ U := by
          have h1 : U₀ ≤ 8 * D * U₀ := by nlinarith
          have h2 : 8 * D * U₀ ≤ (8 * D * U₀) ^ D :=
            Nat.le_self_pow (by omega) _
          exact h1.trans h2
        have hlog : Nat.log p U₀ < E + 1 :=
          Nat.lt_succ_of_le (Nat.log_mono_right hU₀_le)
        rw [padicValNat_factorial hlog]
        rfl

private lemma c36_cycloVal_large_primes_card (D L U₀ : ℕ) (hD : 2 ≤ D) (hL : 1 ≤ L) (hU₀ : 1 ≤ U₀) :
    4 ^ U₀ ≤
      ((8 * D * U₀) ^ D) ^
        (L + ((∏ u ∈ Finset.Icc 1 U₀, c35_cycloVal D u).primeFactors.filter (fun p => L < p)).card *
          (U₀ / L + 1)) := by
  set M : ℕ := ∏ u ∈ Finset.Icc 1 U₀, c35_cycloVal D u
  set U : ℕ := (8 * D * U₀) ^ D
  set φ : ℕ := Nat.totient D
  set P_gt := M.primeFactors.filter (fun p => L < p)
  set P_le := M.primeFactors.filter (fun p => ¬ L < p)
  have hφ_pos : 0 < φ := Nat.totient_pos.mpr (by omega)
  have hU_ne : U ≠ 0 := pow_ne_zero D (by positivity)
  have ha_bounds : ∀ u ∈ Finset.Icc 1 U₀,
      (4 * u) ^ φ ≤ c35_cycloVal D u ∧ c35_cycloVal D u ≤ U := by
    intro u hu
    simp only [Finset.mem_Icc] at hu
    have hb := c36_cycloVal_bounds D u hD hu.1
    exact ⟨hb.1, hb.2.trans (Nat.pow_le_pow_left (by nlinarith) D)⟩
  have hM_ne : M ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
    have h1 := (ha_bounds u hu).1
    have h2 : 1 ≤ (4 * u) ^ φ := by
      simp only [Finset.mem_Icc] at hu
      exact Nat.one_le_pow _ _ (by omega)
    omega
  have hfact_prod_all : ∀ n : ℕ, (∏ u ∈ Finset.Icc 1 n, u) = n.factorial := by
    intro n
    induction n with
    | zero => simp only [Nat.factorial_zero]; rfl
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.factorial_succ]
  have hfact_prod : (∏ u ∈ Finset.Icc 1 U₀, u) = U₀.factorial := hfact_prod_all U₀
  have hM_lower : (4 ^ U₀ * U₀.factorial) ^ φ ≤ M := by
    have h1 : (∏ u ∈ Finset.Icc 1 U₀, (4 * u) ^ φ) ≤ M :=
      Finset.prod_le_prod fun u hu => (ha_bounds u hu).1
    rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, hfact_prod] at h1
    exact h1
  have hM_fact : M = (∏ p ∈ P_le, p ^ padicValNat p M) * (∏ p ∈ P_gt, p ^ padicValNat p M) := by
    have hf : (∏ p ∈ M.primeFactors, p ^ M.factorization p) = M := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hM_ne
    have heq : ∏ p ∈ M.primeFactors, p ^ M.factorization p =
        ∏ p ∈ M.primeFactors, p ^ padicValNat p M :=
      Finset.prod_congr rfl fun p hp => by
        rw [Nat.factorization_def M (Nat.prime_of_mem_primeFactors hp)]
    have hsplit := Finset.prod_filter_mul_prod_filter_not M.primeFactors (fun p => ¬ L < p)
      (fun p => p ^ padicValNat p M)
    have hgt : M.primeFactors.filter (fun p => ¬ ¬ L < p) = P_gt := by
      ext p; simp only [Finset.mem_filter, not_not, P_gt]
    rw [hgt] at hsplit
    exact hf.symm.trans (heq.trans hsplit.symm)
  have hprime_info : ∀ p ∈ M.primeFactors,
      p.Prime ∧ ¬ p ∣ 4 * D ∧ p ≤ U := by
    intro p hpM
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpM
    have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hpM
    rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨u, hu, hpu⟩
    have hcop := c35_cyclotomic_eval_coprime_four_mul D u hD
    have hndvd : ¬ p ∣ 4 * D := fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu h)
    have ha_pos : 0 < c35_cycloVal D u := by
      have h1 := (ha_bounds u hu).1
      simp only [Finset.mem_Icc] at hu
      exact lt_of_lt_of_le (pow_pos (by omega) _) h1
    exact ⟨hp, hndvd, (Nat.le_of_dvd ha_pos hpu).trans (ha_bounds u hu).2⟩
  have hpow_le : ∀ p ∈ M.primeFactors,
      p ^ padicValNat p M ≤ (p ^ padicValNat p U₀.factorial * U) ^ φ := by
    intro p hpM
    obtain ⟨hp, hndvd, _⟩ := hprime_info p hpM
    have hvp := c36_padicVal_prod_cycloVal_le D U₀ p hD hU₀ hp hndvd
    calc p ^ padicValNat p M
        ≤ p ^ (φ * (padicValNat p U₀.factorial + Nat.log p U)) :=
          Nat.pow_le_pow_right hp.pos hvp
      _ = (p ^ padicValNat p U₀.factorial * p ^ Nat.log p U) ^ φ := by
          rw [mul_comm, pow_mul, pow_add]
      _ ≤ (p ^ padicValNat p U₀.factorial * U) ^ φ :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_log_le_self p hU_ne)) φ
  have hPle_bound : (∏ p ∈ P_le, p ^ padicValNat p M) ≤ (U₀.factorial * U ^ L) ^ φ := by
    have h1 : (∏ p ∈ P_le, p ^ padicValNat p M) ≤
        (∏ p ∈ P_le, p ^ padicValNat p U₀.factorial * U) ^ φ := by
      rw [← Finset.prod_pow]
      exact Finset.prod_le_prod fun p hp => hpow_le p (Finset.mem_of_mem_filter p hp)
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have hle_fact : (∏ p ∈ P_le, p ^ padicValNat p U₀.factorial) ≤ U₀.factorial := by
      have hF_ne : U₀.factorial ≠ 0 := (Nat.factorial_pos U₀).ne'
      have hF_eq : (∏ p ∈ U₀.factorial.primeFactors, p ^ U₀.factorial.factorization p) =
          U₀.factorial := by
        simpa only [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self hF_ne
      have h1_eq : ∏ p ∈ P_le, p ^ padicValNat p U₀.factorial =
          ∏ p ∈ P_le, p ^ U₀.factorial.factorization p :=
        Finset.prod_congr rfl fun p hp => by
          rw [Nat.factorization_def U₀.factorial
            (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp))]
      rw [h1_eq]
      have hsplit1 := (Finset.prod_filter_mul_prod_filter_not P_le
        (fun p => p ∈ U₀.factorial.primeFactors)
        (fun p => p ^ U₀.factorial.factorization p)).symm
      have hB_one : ∏ p ∈ P_le.filter (fun p => ¬ p ∈ U₀.factorial.primeFactors),
          p ^ U₀.factorial.factorization p = 1 := by
        refine Finset.prod_eq_one fun p hp => ?_
        have hzero : U₀.factorial.factorization p = 0 := by
          by_contra hne
          have hmem : p ∈ U₀.factorial.factorization.support := Finsupp.mem_support_iff.mpr hne
          rw [Nat.support_factorization] at hmem
          exact (Finset.mem_filter.mp hp).2 hmem
        rw [hzero, pow_zero]
      rw [hsplit1, hB_one, mul_one]
      have hcomm_filt : P_le.filter (fun p => p ∈ U₀.factorial.primeFactors) =
          U₀.factorial.primeFactors.filter (fun p => p ∈ P_le) := by
        ext p; simp only [Finset.mem_filter, and_comm]
      rw [hcomm_filt]
      have hrest_pos : 1 ≤ ∏ p ∈ U₀.factorial.primeFactors.filter (fun p => ¬ p ∈ P_le),
          p ^ U₀.factorial.factorization p :=
        Finset.one_le_prod fun p hp =>
          Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)).one_le
      calc ∏ p ∈ U₀.factorial.primeFactors.filter (fun p => p ∈ P_le),
              p ^ U₀.factorial.factorization p
          = (∏ p ∈ U₀.factorial.primeFactors.filter (fun p => p ∈ P_le),
              p ^ U₀.factorial.factorization p) * 1 := (mul_one _).symm
        _ ≤ (∏ p ∈ U₀.factorial.primeFactors.filter (fun p => p ∈ P_le),
              p ^ U₀.factorial.factorization p) *
            (∏ p ∈ U₀.factorial.primeFactors.filter (fun p => ¬ p ∈ P_le),
              p ^ U₀.factorial.factorization p) := Nat.mul_le_mul_left _ hrest_pos
        _ = ∏ p ∈ U₀.factorial.primeFactors, p ^ U₀.factorial.factorization p :=
            Finset.prod_filter_mul_prod_filter_not U₀.factorial.primeFactors
              (fun p => p ∈ P_le) (fun p => p ^ U₀.factorial.factorization p)
        _ = U₀.factorial := hF_eq
    have hcard_le : P_le.card ≤ L := by
      have hsub : P_le ⊆ Finset.Icc 1 L := by
        intro p hp
        simp only [P_le, Finset.mem_filter] at hp
        have hp' := Nat.prime_of_mem_primeFactors hp.1
        simp only [Finset.mem_Icc]
        exact ⟨hp'.one_le, Nat.le_of_not_lt hp.2⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hU_pow : U ^ P_le.card ≤ U ^ L := Nat.pow_le_pow_right (by omega) hcard_le
    exact h1.trans (Nat.pow_le_pow_left (Nat.mul_le_mul hle_fact hU_pow) φ)
  have hPgt_bound : (∏ p ∈ P_gt, p ^ padicValNat p M) ≤ (U ^ (P_gt.card * (U₀ / L + 1))) ^ φ := by
    have h1 : (∏ p ∈ P_gt, p ^ padicValNat p M) ≤ (∏ p ∈ P_gt, U ^ (U₀ / L + 1)) ^ φ := by
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod fun p hp => ?_
      have hpM := Finset.mem_of_mem_filter p hp
      obtain ⟨hp', _, hpU⟩ := hprime_info p hpM
      have hLp : L < p := (Finset.mem_filter.mp hp).2
      have hvp_le : padicValNat p U₀.factorial ≤ U₀ / L := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have hsub := c36_sub_one_mul_padicVal_factorial_le p U₀ hp'
        calc padicValNat p U₀.factorial * L
            ≤ padicValNat p U₀.factorial * (p - 1) := Nat.mul_le_mul_left _ (by omega)
          _ = (p - 1) * padicValNat p U₀.factorial := mul_comm _ _
          _ ≤ U₀ := hsub
      refine (hpow_le p hpM).trans (Nat.pow_le_pow_left ?_ φ)
      calc p ^ padicValNat p U₀.factorial * U
          ≤ U ^ padicValNat p U₀.factorial * U := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpU _)
        _ ≤ U ^ (U₀ / L) * U := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hvp_le)
        _ = U ^ (U₀ / L + 1) := by rw [pow_succ]
    have hrhs : (∏ _p ∈ P_gt, U ^ (U₀ / L + 1)) ^ φ = (U ^ (P_gt.card * (U₀ / L + 1))) ^ φ := by
      simp only [Finset.prod_const, ← pow_mul]
      congr 1
      ring
    exact h1.trans_eq hrhs
  have hcomb : (4 ^ U₀ * U₀.factorial) ^ φ ≤
      (U₀.factorial * U ^ (L + P_gt.card * (U₀ / L + 1))) ^ φ := by
    calc (4 ^ U₀ * U₀.factorial) ^ φ
        ≤ M := hM_lower
      _ = (∏ p ∈ P_le, p ^ padicValNat p M) * (∏ p ∈ P_gt, p ^ padicValNat p M) := hM_fact
      _ ≤ (U₀.factorial * U ^ L) ^ φ * (U ^ (P_gt.card * (U₀ / L + 1))) ^ φ :=
          Nat.mul_le_mul hPle_bound hPgt_bound
      _ = (U₀.factorial * U ^ (L + P_gt.card * (U₀ / L + 1))) ^ φ := by
          rw [← mul_pow, mul_assoc, ← pow_add]
  have hcancel_phi : 4 ^ U₀ * U₀.factorial ≤ U₀.factorial * U ^ (L + P_gt.card * (U₀ / L + 1)) := by
    by_contra hlt
    exact not_lt_of_ge hcomb (Nat.pow_lt_pow_left (Nat.lt_of_not_ge hlt) (by omega))
  rw [mul_comm (4 ^ U₀)] at hcancel_phi
  exact Nat.le_of_mul_le_mul_left hcancel_phi (Nat.factorial_pos U₀)

private lemma c36_polyPrimeWindow_mod_one (D : ℕ) (hD : 2 ≤ D) (K : ℕ) :
    ∃ k ≥ K, ∃ S : Finset ℕ, S.card = c29_tri k ∧
      ∀ p ∈ S, p.Prime ∧ p ≡ 1 [MOD D] ∧ k ^ 4 < p ∧ p < 2 ^ k := by
  rcases c36_exists_mul_pow_lt_two_pow ((8 * D) ^ D) (12 * D) (max K 5) with ⟨k, hk, hU_lt⟩
  have hkK : K ≤ k := (le_max_left K 5).trans hk
  have hk5 : 5 ≤ k := (le_max_right K 5).trans hk
  set L : ℕ := k ^ 4
  set U₀ : ℕ := L ^ 3
  set U : ℕ := (8 * D * U₀) ^ D
  have hL_pos : 1 ≤ L := Nat.one_le_pow 4 k (by omega)
  have hU₀_pos : 1 ≤ U₀ := Nat.one_le_pow 3 L (by omega)
  have hU_eq : U = (8 * D) ^ D * k ^ (12 * D) := by
    simp only [U, U₀, L, mul_pow, ← pow_mul]
  have hU_lt2 : U < 2 ^ k := by rw [hU_eq]; exact hU_lt
  set M : ℕ := ∏ u ∈ Finset.Icc 1 U₀, c35_cycloVal D u
  set P_gt := M.primeFactors.filter (fun p => L < p)
  have hcard_ineq := c36_cycloVal_large_primes_card D L U₀ hD hL_pos hU₀_pos
  have hpow2 : 2 ^ (2 * U₀) ≤ 2 ^ (k * (L + P_gt.card * (U₀ / L + 1))) := by
    calc 2 ^ (2 * U₀)
        = 4 ^ U₀ := by rw [pow_mul]; norm_num
      _ ≤ U ^ (L + P_gt.card * (U₀ / L + 1)) := hcard_ineq
      _ ≤ (2 ^ k) ^ (L + P_gt.card * (U₀ / L + 1)) := Nat.pow_le_pow_left hU_lt2.le _
      _ = 2 ^ (k * (L + P_gt.card * (U₀ / L + 1))) := by rw [← pow_mul]
  have hexp : 2 * U₀ ≤ k * (L + P_gt.card * (U₀ / L + 1)) :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow2
  have hdiv : U₀ / L = L ^ 2 := by
    have : U₀ = L ^ 2 * L := by simp only [U₀]; ring
    rw [this, Nat.mul_div_cancel _ (by omega)]
  rw [hdiv] at hexp
  have htri_le : c29_tri k ≤ P_gt.card := by
    have htri_ub : c29_tri k ≤ k ^ 2 := by
      unfold c29_tri
      have : k * (k + 1) ≤ 2 * k ^ 2 := by nlinarith
      omega
    have hk2_le : k ^ 2 ≤ P_gt.card := by
      by_contra hlt
      have hlt' : P_gt.card < k ^ 2 := Nat.lt_of_not_ge hlt
      have h1 : L + P_gt.card * (L ^ 2 + 1) ≤ L + k ^ 2 * (L ^ 2 + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hlt'.le) L
      have h2 : 2 * L ^ 3 ≤ k * (L + k ^ 2 * (L ^ 2 + 1)) :=
        hexp.trans (Nat.mul_le_mul_left k h1)
      have hL2 : L ^ 2 = k ^ 8 := by simp only [L, ← pow_mul]
      have hL3 : L ^ 3 = k ^ 12 := by simp only [L, ← pow_mul]
      have hk11 : k * (k ^ 4 + k ^ 2 * (k ^ 8 + 1)) < 2 * k ^ 12 := by
        have hstep1 : k * (k ^ 4 + k ^ 2 * (k ^ 8 + 1)) = k ^ 11 + k ^ 5 + k ^ 3 := by ring
        rw [hstep1]
        have ha : k ^ 5 ≤ k ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
        have hb : k ^ 3 ≤ k ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
        have hc : 5 * k ^ 11 ≤ k ^ 12 := by
          have : k ^ 12 = k * k ^ 11 := by ring
          rw [this]
          exact Nat.mul_le_mul_right _ hk5
        have hd : 0 < k ^ 11 := pow_pos (by omega) 11
        omega
      rw [hL2, hL3] at h2
      have : L = k ^ 4 := rfl
      rw [this] at h2
      omega
    exact htri_ub.trans hk2_le
  rcases Finset.exists_subset_card_eq htri_le with ⟨S, hSsub, hScard⟩
  refine ⟨k, hkK, S, hScard, fun p hpS => ?_⟩
  have hpP := hSsub hpS
  simp only [P_gt, Finset.mem_filter] at hpP
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpP.1
  have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hpP.1
  rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨u, hu, hpu⟩
  simp only [Finset.mem_Icc] at hu
  have hmod : p ≡ 1 [MOD D] := c36_prime_mod_one_of_dvd_cycloVal D u p hD hp hpu
  have ha_bounds := c36_cycloVal_bounds D u hD hu.1
  have ha_pos : 0 < c35_cycloVal D u :=
    lt_of_lt_of_le (pow_pos (by omega) _) ha_bounds.1
  have hp_le_U : p ≤ U :=
    (Nat.le_of_dvd ha_pos hpu).trans (ha_bounds.2.trans (Nat.pow_le_pow_left (by nlinarith) D))
  exact ⟨hp, hmod, hpP.2, hp_le_U.trans_lt hU_lt2⟩

private lemma c36_polyPrimeWindow_universal_witness (Q : Set ℕ)
    (hQ : ∀ K, ∃ k ≥ K, ∃ S : Finset ℕ, S.card = c29_tri k ∧
      ∀ p ∈ S, p.Prime ∧ p ∈ Q ∧ k ^ 4 < p ∧ p < 2 ^ k)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ k M, 36 ≤ k ∧
      (∀ j < k, ∃ S : Finset ℕ, S.card = j + 1 ∧
        ∀ p ∈ S, Nat.Prime p ∧ p ∈ Q ∧ p ∣ M + 1 + j ∧ ¬ p ^ 2 ∣ M + 1 + j) ∧
      c2_divTail (Set.Ici 1) (M + k) / (2 : ℝ) ^ k < (1 : ℝ) / (q : ℝ) := by
  rcases hQ (max 36 q) with ⟨k, hk, S, hScard, hS⟩
  have hk36 : 36 ≤ k := (le_max_left 36 q).trans hk
  have hqk : q ≤ k := (le_max_right 36 q).trans hk
  let emb := S.orderEmbOfFin hScard
  let p : ℕ → ℕ := fun i => if h : i < c29_tri k then emb ⟨i, h⟩ else 0
  have hp_mem : ∀ i < c29_tri k, p i ∈ S := fun i hi => by
    simp only [p, hi, ↓reduceDIte]
    exact Finset.orderEmbOfFin_mem S hScard ⟨i, hi⟩
  have hp_prop : ∀ i < c29_tri k,
      Nat.Prime (p i) ∧ p i ∈ Q ∧ k ^ 4 < p i ∧ p i < 2 ^ k := fun i hi =>
    hS (p i) (hp_mem i hi)
  have hinc : ∀ i j, i < j → j < c29_tri k → p i < p j := fun i j hij hj => by
    have hi : i < c29_tri k := hij.trans hj
    simp only [p, hi, hj, ↓reduceDIte]
    exact emb.strictMono hij
  set B : ℕ := k ^ 2 * (k + 1) + 2
  set P : ℕ := ∏ i ∈ Finset.range (c29_tri k), p i ^ 2
  have htri_pos : 0 < c29_tri k := by
    unfold c29_tri
    have : 2 ≤ k * (k + 1) := by nlinarith
    omega
  have hP1 : 1 ≤ P := Finset.one_le_prod fun i hi => by
    have hp' := (hp_prop i (Finset.mem_range.mp hi)).1
    exact Nat.one_le_pow 2 _ hp'.one_le
  have hPB : 2 * P ≤ 2 ^ B := by
    have hP_le : P ≤ ∏ _i ∈ Finset.range (c29_tri k), (2 ^ k) ^ 2 :=
      Finset.prod_le_prod fun i hi =>
        Nat.pow_le_pow_left (hp_prop i (Finset.mem_range.mp hi)).2.2.2.le 2
    rw [Finset.prod_const, Finset.card_range, ← pow_mul, ← pow_mul] at hP_le
    have hexp : k * (2 * c29_tri k) + 1 ≤ B := by
      have h2t : 2 * c29_tri k ≤ k * (k + 1) := by unfold c29_tri; omega
      have hmul : k * (2 * c29_tri k) ≤ k * (k * (k + 1)) := Nat.mul_le_mul_left k h2t
      have hrew2 : k * (k * (k + 1)) = k ^ 2 * (k + 1) := by ring
      omega
    calc 2 * P ≤ 2 * 2 ^ (k * (2 * c29_tri k)) := Nat.mul_le_mul_left 2 hP_le
      _ = 2 ^ (k * (2 * c29_tri k) + 1) := by rw [pow_succ']
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hexp
  have hkB_lt_k4 : k + 2 * B < k ^ 4 := by
    have h1 : k + 2 * B = 2 * k ^ 3 + 2 * k ^ 2 + k + 4 := by simp only [B]; ring
    rw [h1]
    have h2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 36 * k ^ 3 ≤ k ^ 4 := by
      have : k ^ 4 = k * k ^ 3 := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ hk36
    have h4 : k ≤ k ^ 3 := Nat.le_self_pow (by omega) k
    have h5 : 4 ≤ k ^ 3 := by nlinarith
    omega
  have hkR : k + 2 * B < P := by
    have hp0 := (hp_prop 0 htri_pos).2.2.1
    have hp0_sq : p 0 ≤ p 0 ^ 2 := Nat.le_self_pow (by norm_num) (p 0)
    have hleP : p 0 ^ 2 ≤ P :=
      Nat.le_of_dvd (by omega)
        (Finset.dvd_prod_of_mem (fun i => p i ^ 2) (Finset.mem_range.mpr htri_pos))
    exact hkB_lt_k4.trans (hp0.trans_le (hp0_sq.trans hleP))
  rcases c33_crt_range_sq k p (fun i hi => (hp_prop i hi).1) hinc with ⟨r₀, hr₀_lt, hr₀_mod⟩
  have hcop : ∀ r < 2 * B, Nat.Coprime P (r₀ + k + 1 + r) :=
    c32_window_coprime_tail k r₀ (2 * B) p
      (fun i hi => ⟨(hp_prop i hi).1, hkB_lt_k4.trans (hp_prop i hi).2.2.1⟩) hr₀_mod
  rcases c34_window_exists_u_near_tail P r₀ k B hP1 hPB hr₀_lt hkR hcop with ⟨u, hu, hnear⟩
  have hu_le : u ≤ P := (Finset.mem_Icc.mp hu).2
  have htail := c34_window_tail_le P r₀ u k B hP1 hPB hr₀_lt hu_le hkR hnear
  have hhead := c32_window_head_exact_primes Q k r₀ u p
    (fun i hi => ⟨(hp_prop i hi).1, (hp_prop i hi).2.1,
      (by omega : k < k + 2 * B).trans (hkB_lt_k4.trans (hp_prop i hi).2.2.1)⟩) hinc hr₀_mod
  refine ⟨k, P * u + r₀, hk36, hhead, ?_⟩
  have hdiv : c2_divTail (Set.Ici 1) (P * u + r₀ + k) / (2 : ℝ) ^ k ≤
      (2 * (B : ℝ) + 7) / (2 : ℝ) ^ k :=
    div_le_div_of_nonneg_right htail (by positivity)
  exact hdiv.trans_lt (c32_window_scale_budget k q hk36 hq hqk)

private theorem c36_irrational_of_polyPrimeWindow_invariant (Q A : Set ℕ)
    (hQ : ∀ K, ∃ k ≥ K, ∃ S : Finset ℕ, S.card = c29_tri k ∧
      ∀ p ∈ S, p.Prime ∧ p ∈ Q ∧ k ^ 4 < p ∧ p < 2 ^ k)
    (hAsub : A ⊆ Set.Ici 1) (hAinf : A.Infinite)
    (hinv : ∀ p ∈ Q, Nat.Prime p → ∀ a, ¬ p ∣ a → (a ∈ A ↔ p * a ∈ A)) :
    Irrational (∑' n : A, (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  refine c28_irrational_of_small_fract_divTail A fun q hq => ?_
  rcases c36_polyPrimeWindow_universal_witness Q hQ q hq with ⟨k, M, _, hhead, htail⟩
  have hdvd : ∀ j < k, 2 ^ (j + 1) ∣ c3_divCount A (M + 1 + j) := by
    intro j hj
    rcases hhead j hj with ⟨S, hScard, hS⟩
    have h2 := c32_two_pow_dvd_divCount_of_Q_exact_primes Q A (M + 1 + j) (by omega) S hS hinv
    rwa [hScard] at h2
  rcases c32_head_sum_eq_nat A M k hdvd with ⟨N, hN⟩
  have hsplit := c28_divTail_split_head_tail A M k
  rw [hN] at hsplit
  have htail_pos : 0 < c2_divTail A (M + k) / (2 : ℝ) ^ k :=
    div_pos (c32_divTail_pos_of_infinite A hAsub hAinf (M + k)) (by positivity)
  have htail_le : c2_divTail A (M + k) / (2 : ℝ) ^ k ≤
      c2_divTail (Set.Ici 1) (M + k) / (2 : ℝ) ^ k :=
    div_le_div_of_nonneg_right (c20_divTail_mono hAsub (M + k)) (by positivity)
  have htail_lt_q : c2_divTail A (M + k) / (2 : ℝ) ^ k < (1 : ℝ) / (q : ℝ) :=
    htail_le.trans_lt htail
  have hinv_le_one : (1 : ℝ) / (q : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hq
  have hfract : Int.fract (c2_divTail A M) = c2_divTail A (M + k) / (2 : ℝ) ^ k := by
    rw [hsplit, add_comm, Int.fract_add_natCast,
      Int.fract_eq_self.mpr ⟨htail_pos.le, htail_lt_q.trans_le hinv_le_one⟩]
  exact ⟨M, hfract.symm ▸ htail_pos, hfract.symm ▸ htail_lt_q⟩

private theorem c36_irrational_of_Q_mod_one_invariant (D : ℕ) (hD : 1 ≤ D) (A : Set ℕ)
    (hAsub : A ⊆ Set.Ici 1) (hAinf : A.Infinite)
    (hinv : ∀ p, p.Prime → p ≡ 1 [MOD D] → ∀ a, ¬ p ∣ a → (a ∈ A ↔ p * a ∈ A)) :
    Irrational (∑' n : A, (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  refine c36_irrational_of_polyPrimeWindow_invariant
    {p | p.Prime ∧ p ≡ 1 [MOD 2 * D]} A ?_ hAsub hAinf ?_
  · intro K
    rcases c36_polyPrimeWindow_mod_one (2 * D) (by omega) K with ⟨k, hk, S, hScard, hS⟩
    exact ⟨k, hk, S, hScard, fun p hp =>
      let ⟨hp1, hp2, hp3, hp4⟩ := hS p hp
      ⟨hp1, ⟨hp1, hp2⟩, hp3, hp4⟩⟩
  · intro p hpQ hp a hpa
    exact hinv p hp (hpQ.2.of_dvd (dvd_mul_left D 2)) a hpa

private theorem c36_irrational_of_periodic (D : ℕ) (hD : 1 ≤ D) (A : Set ℕ)
    (hAsub : A ⊆ Set.Ici 1) (hAinf : A.Infinite)
    (hper : ∀ a, 1 ≤ a → (a ∈ A ↔ a + D ∈ A)) :
    Irrational (∑' n : A, (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  refine c36_irrational_of_Q_mod_one_invariant D hD A hAsub hAinf fun p hp hpmod a hpa => ?_
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    exact hpa (ha0 ▸ dvd_zero p)
  exact c32_periodic_mul_prime_iff D A hper p hp.one_le hpmod a ha1

private theorem c36_irrational_of_eventually_periodic (D N₀ : ℕ) (hD : 1 ≤ D) (A : Set ℕ)
    (hAsub : A ⊆ Set.Ici 1) (hAinf : A.Infinite)
    (hper : ∀ a, N₀ ≤ a → (a ∈ A ↔ a + D ∈ A)) :
    Irrational (∑' n : A, (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  let B : Set ℕ := {n | 1 ≤ n ∧ n + N₀ * D ∈ A}
  have hBsub : B ⊆ Set.Ici 1 := fun _ hn => hn.1
  have hshift : ∀ k a, N₀ ≤ a → (a ∈ A ↔ a + k * D ∈ A) := by
    intro k
    induction k with
    | zero => intro a _; simp only [zero_mul, add_zero]
    | succ m ih =>
      intro a ha
      have hstep : a + m * D + D = a + (m + 1) * D := by ring
      rw [ih a ha, hper (a + m * D) (by omega), hstep]
  have hBper : ∀ a, 1 ≤ a → (a ∈ B ↔ a + D ∈ B) := by
    intro a ha
    have hge : N₀ ≤ a + N₀ * D := by nlinarith
    have hrew : a + N₀ * D + D = a + D + N₀ * D := by ring
    change (1 ≤ a ∧ a + N₀ * D ∈ A) ↔ (1 ≤ a + D ∧ a + D + N₀ * D ∈ A)
    constructor
    · intro ⟨_, hA⟩
      exact ⟨by omega, hrew ▸ (hper _ hge).mp hA⟩
    · intro ⟨_, hA⟩
      exact ⟨ha, (hper _ hge).mpr (hrew.symm ▸ hA)⟩
  have hsymm_sub : symmDiff A B ⊆ Set.Iio N₀ := by
    intro n hn
    simp only [Set.mem_Iio]
    by_contra hge
    have hge' : N₀ ≤ n := Nat.le_of_not_lt hge
    have hiff : n ∈ A ↔ n ∈ B := by
      constructor
      · intro hnA
        exact ⟨hAsub hnA, (hshift N₀ n hge').mp hnA⟩
      · intro hnB
        exact (hshift N₀ n hge').mpr hnB.2
    rcases hn with ⟨hA, hB⟩ | ⟨hB, hA⟩
    · exact hB (hiff.mp hA)
    · exact hA (hiff.mpr hB)
  have hfin : (symmDiff A B).Finite := (Set.finite_Iio N₀).subset hsymm_sub
  have hBinf : B.Infinite := by
    intro hBfin
    have hA_sub_union : A ⊆ B ∪ symmDiff A B := by
      intro n hnA
      by_cases hnB : n ∈ B
      · exact Or.inl hnB
      · exact Or.inr (Or.inl ⟨hnA, hnB⟩)
    exact hAinf ((hBfin.union hfin).subset hA_sub_union)
  exact (c32_irrational_of_symmDiff_finite A B hfin).mpr
    (c36_irrational_of_periodic D hD B hBsub hBinf hBper)

private theorem c36_irrational_of_squarefree_ap (D r : ℕ) (hD : 1 ≤ D)
    (hinf : {n : ℕ | 1 ≤ n ∧ Squarefree n ∧ n ≡ r [MOD D]}.Infinite) :
    Irrational
      (∑' n : {n : ℕ | 1 ≤ n ∧ Squarefree n ∧ n ≡ r [MOD D]},
        (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  let A : Set ℕ := {n : ℕ | 1 ≤ n ∧ Squarefree n ∧ n ≡ r [MOD D]}
  refine c36_irrational_of_Q_mod_one_invariant D hD A (fun _ hn => hn.1) hinf ?_
  intro p hp hpmod a hpa
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    exact hpa (ha0 ▸ dvd_zero p)
  have hcop : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr hpa
  have hsq : Squarefree (p * a) ↔ Squarefree a := by
    rw [Nat.squarefree_mul hcop]
    exact and_iff_right hp.squarefree
  have hmod_mul : p * a ≡ a [MOD D] := by
    simpa only [one_mul] using hpmod.mul_right a
  change (1 ≤ a ∧ Squarefree a ∧ a ≡ r [MOD D]) ↔
    (1 ≤ p * a ∧ Squarefree (p * a) ∧ p * a ≡ r [MOD D])
  rw [hsq]
  constructor
  · intro ⟨_, hsqa, hmoda⟩
    exact ⟨by nlinarith [hp.one_le], hsqa, hmod_mul.trans hmoda⟩
  · intro ⟨_, hsqa, hmodpa⟩
    exact ⟨ha1, hsqa, hmod_mul.symm.trans hmodpa⟩

private noncomputable def c39_divTail_base_b (b : ℕ) (A : Set ℕ) (M : ℕ) : ℝ :=
  ∑' m : ℕ, (c3_divCount A (M + m + 1) : ℝ) / (b : ℝ) ^ (m + 1)

private lemma c43_sum_range_linear_div_two_pow (c N : ℕ) :
    ∑ j ∈ Finset.range N, ((c : ℝ) + (j : ℝ)) / (2 : ℝ) ^ (j + 1) ≤ (c : ℝ) + 1 := by
  have h1 : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 : ℝ) / (2 : ℝ) ^ (j + 1) = 1 - 1 / (2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have h2 : ∀ n : ℕ, ∑ j ∈ Finset.range n, (j : ℝ) / (2 : ℝ) ^ (j + 1) = 1 - ((n : ℝ) + 1) / (2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
  have hsplit : ∑ j ∈ Finset.range N, ((c : ℝ) + (j : ℝ)) / (2 : ℝ) ^ (j + 1) =
      (c : ℝ) * (∑ j ∈ Finset.range N, (1 : ℝ) / (2 : ℝ) ^ (j + 1)) +
        ∑ j ∈ Finset.range N, (j : ℝ) / (2 : ℝ) ^ (j + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsplit, h1 N, h2 N]
  have hpos1 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ N := by positivity
  have hpos2 : (0 : ℝ) ≤ ((N : ℝ) + 1) / (2 : ℝ) ^ N := by positivity
  nlinarith

private lemma c43_exists_prime_pow_dvd_of_smooth_not_dvd (P : Finset ℕ) (m M s : ℕ)
    (_hP : ∀ p ∈ P, Nat.Prime p) (hM : 1 ≤ M) (hQM : (∏ p ∈ P, p) ^ m ∣ M)
    (hs : s ∈ c25_smoothSet P) (hndvd : ¬ s ∣ M) :
    ∃ p ∈ P, p ^ m ∣ s ∧ p ^ m ∣ M := by
  have hs0 : s ≠ 0 := Nat.ne_of_gt hs.1
  have hM0 : M ≠ 0 := by omega
  have hnotle : ¬ s.factorization ≤ M.factorization := by
    intro hle
    exact hndvd ((Nat.factorization_le_iff_dvd hs0 hM0).mp hle)
  rw [Finsupp.le_def] at hnotle
  push Not at hnotle
  rcases hnotle with ⟨p, hp_lt⟩
  have hps_ne : s.factorization p ≠ 0 := by omega
  have hp_mem : p ∈ s.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr hps_ne
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd_s : p ∣ s := Nat.dvd_of_mem_primeFactors hp_mem
  have hpP : p ∈ P := hs.2 p hp_prime hp_dvd_s
  have hp_dvd_Q : p ∣ ∏ q ∈ P, q := Finset.dvd_prod_of_mem _ hpP
  have hpm_dvd_M : p ^ m ∣ M := dvd_trans (pow_dvd_pow_of_dvd hp_dvd_Q m) hQM
  have hm_le_M : m ≤ M.factorization p :=
    (hp_prime.pow_dvd_iff_le_factorization hM0).mp hpm_dvd_M
  have hpm_dvd_s : p ^ m ∣ s :=
    (hp_prime.pow_dvd_iff_le_factorization hs0).mpr (by omega)
  exact ⟨p, hpP, hpm_dvd_s, hpm_dvd_M⟩

private lemma c43_smooth_not_dvd_add_of_lt (P : Finset ℕ) (m M s k : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hM : 1 ≤ M) (hQM : (∏ p ∈ P, p) ^ m ∣ M)
    (hs : s ∈ c25_smoothSet P) (hndvd : ¬ s ∣ M) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ m) :
    ¬ s ∣ (M + k) := by
  rcases c43_exists_prime_pow_dvd_of_smooth_not_dvd P m M s hP hM hQM hs hndvd with
    ⟨p, hpP, hpms, hpmM⟩
  intro hdvd
  have hpm_add : p ^ m ∣ M + k := dvd_trans hpms hdvd
  have hpm_k : p ^ m ∣ k := (Nat.dvd_add_right hpmM).mp hpm_add
  have hle : p ^ m ≤ k := Nat.le_of_dvd (by omega) hpm_k
  have hp2 : 2 ≤ p := (hP p hpP).two_le
  have h2le : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp2 m
  omega

private lemma c43_smooth_mod_ge_two_pow (P : Finset ℕ) (m M s : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hM : 1 ≤ M) (hQM : (∏ p ∈ P, p) ^ m ∣ M)
    (hs : s ∈ c25_smoothSet P) (hndvd : ¬ s ∣ M) :
    2 ^ m ≤ M % s := by
  rcases c43_exists_prime_pow_dvd_of_smooth_not_dvd P m M s hP hM hQM hs hndvd with
    ⟨p, hpP, hpms, hpmM⟩
  have hpm_mod : p ^ m ∣ M % s := (Nat.dvd_mod_iff hpms).mpr hpmM
  have hmod_pos : 0 < M % s := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
  have hle : p ^ m ≤ M % s := Nat.le_of_dvd hmod_pos hpm_mod
  have hp2 : 2 ≤ p := (hP p hpP).two_le
  have h2le : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp2 m
  omega

private lemma c43_inv_pow_sub_one_eq_tsum (b n : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) :
    (1 : ℝ) / ((b : ℝ) ^ n - 1) = ∑' k : ℕ, (1 : ℝ) / (b : ℝ) ^ (n * (k + 1)) := by
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hbn : (1 : ℝ) < (b : ℝ) ^ n := one_lt_pow₀ hbR (by omega)
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  have hr_nonneg : (0 : ℝ) ≤ ((b : ℝ) ^ n)⁻¹ := by positivity
  have hr_lt : ((b : ℝ) ^ n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hbn
  have hsum : ∑' k : ℕ, (((b : ℝ) ^ n)⁻¹) ^ k = (1 - ((b : ℝ) ^ n)⁻¹)⁻¹ :=
    tsum_geometric_of_lt_one hr_nonneg hr_lt
  have heq : (fun k : ℕ => (1 : ℝ) / (b : ℝ) ^ (n * (k + 1))) =
      fun k : ℕ => ((b : ℝ) ^ n)⁻¹ * (((b : ℝ) ^ n)⁻¹) ^ k := by
    funext k
    rw [mul_add, mul_one, pow_add, pow_mul, one_div, mul_inv, inv_pow, mul_comm]
  rw [heq, tsum_mul_left, hsum]
  have hne : (b : ℝ) ^ n ≠ 0 := ne_of_gt hbn_pos
  have hne1 : (b : ℝ) ^ n - 1 ≠ 0 := by linarith
  field_simp [hne, hne1]

private lemma c43_fiber_card_divCount (A : Set ℕ) (hpos : ∀ n ∈ A, 1 ≤ n) (b m : ℕ) :
    (∑' p : {p : A × ℕ // (p.1 : ℕ) * (p.2 + 1) - 1 = m},
      (1 : ℝ) / (b : ℝ) ^ ((p.1.1 : ℕ) * (p.1.2 + 1))) =
      (c3_divCount A (m + 1) : ℝ) / (b : ℝ) ^ (m + 1) := by
  classical
  let D := {d ∈ Finset.Icc 1 (m + 1) | d ∈ A ∧ d ∣ m + 1}
  let e : D ≃ {p : A × ℕ // (p.1 : ℕ) * (p.2 + 1) - 1 = m} := {
    toFun := fun d => ⟨(⟨d.1, (Finset.mem_filter.mp d.2).2.1⟩, (m + 1) / d.1 - 1), by
      have hd := Finset.mem_filter.mp d.2
      have hqpos : 1 ≤ (m + 1) / d.1 :=
        Nat.div_pos (Finset.mem_Icc.mp hd.1).2 (Finset.mem_Icc.mp hd.1).1
      show d.1 * ((m + 1) / d.1 - 1 + 1) - 1 = m
      rw [Nat.sub_add_cancel hqpos, Nat.mul_div_cancel' hd.2.2]; omega⟩
    invFun := fun p => ⟨p.1.1.1, by
      have h1 : 1 ≤ (p.1.1 : ℕ) * (p.1.2 + 1) := Nat.mul_pos (hpos p.1.1.1 p.1.1.2) (Nat.succ_pos _)
      have hp : (p.1.1 : ℕ) * (p.1.2 + 1) = m + 1 := by have := p.2; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos p.1.1.1 p.1.1.2,
        Nat.le_of_dvd (Nat.succ_pos m) ⟨p.1.2 + 1, hp.symm⟩⟩, p.1.1.2, ⟨p.1.2 + 1, hp.symm⟩⟩⟩
    left_inv := fun _ => by ext; rfl
    right_inv := fun p => by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · have h1 : 1 ≤ (p.1.1 : ℕ) * (p.1.2 + 1) := Nat.mul_pos (hpos p.1.1.1 p.1.1.2) (Nat.succ_pos _)
        have hp : (p.1.1 : ℕ) * (p.1.2 + 1) = m + 1 := by have := p.2; omega
        have hdiv : (m + 1) / (p.1.1 : ℕ) = p.1.2 + 1 := by
          rw [← hp, Nat.mul_div_cancel_left _ (hpos p.1.1.1 p.1.1.2)]
        show (m + 1) / (p.1.1 : ℕ) - 1 = p.1.2; omega }
  rw [← Equiv.tsum_eq e, tsum_fintype]
  have hconst : ∀ d : D, (1 : ℝ) / (b : ℝ) ^ (((e d).1.1 : ℕ) * ((e d).1.2 + 1)) =
      (1 : ℝ) / (b : ℝ) ^ (m + 1) := by
    intro d
    have h1 : 1 ≤ ((e d).1.1 : ℕ) * ((e d).1.2 + 1) :=
      Nat.mul_pos (hpos (e d).1.1.1 (e d).1.1.2) (Nat.succ_pos _)
    have hp : ((e d).1.1 : ℕ) * ((e d).1.2 + 1) = m + 1 := by have := (e d).2; omega
    rw [hp]
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  unfold c3_divCount; ring

private lemma c43_nat_succ_le_two_mul_three_halves_pow (m : ℕ) :
    (m + 1 : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ j =>
      have hstep : ((j + 1 + 1 : ℕ) + 1 : ℝ) ≤ (3 / 2 : ℝ) * ((j + 1 : ℕ) + 1 : ℝ) := by
        push_cast; linarith
      calc ((j + 1 + 1 : ℕ) + 1 : ℝ)
          ≤ (3 / 2 : ℝ) * ((j + 1 : ℕ) + 1 : ℝ) := hstep
        _ ≤ (3 / 2 : ℝ) * (2 * (3 / 2 : ℝ) ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 2 * (3 / 2 : ℝ) ^ (j + 1 + 1) := by rw [pow_succ]; ring

private lemma c43_divCount_split_dvd (A : Set ℕ) (M k : ℕ) :
    c3_divCount A k = c3_divCount {n ∈ A | n ∣ M} k + c3_divCount {n ∈ A | ¬ n ∣ M} k := by
  classical
  let S0 := {d ∈ Finset.Icc 1 k | d ∈ A ∧ d ∣ k}
  let S1 := {d ∈ Finset.Icc 1 k | d ∈ ({n ∈ A | n ∣ M} : Set ℕ) ∧ d ∣ k}
  let S2 := {d ∈ Finset.Icc 1 k | d ∈ ({n ∈ A | ¬ n ∣ M} : Set ℕ) ∧ d ∣ k}
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    exact (Finset.mem_filter.mp h2).2.1.2 (Finset.mem_filter.mp h1).2.1.2
  have hunion : S0 = S1 ∪ S2 := by
    ext d
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Set.mem_ofPred_eq]
    tauto
  have h0 : c3_divCount A k = S0.card := by
    unfold c3_divCount; apply congrArg Finset.card; ext d; simp only [S0, Finset.mem_filter]
  have h1 : c3_divCount {n ∈ A | n ∣ M} k = S1.card := by
    unfold c3_divCount; apply congrArg Finset.card; ext d; simp only [S1, Finset.mem_filter]
  have h2 : c3_divCount {n ∈ A | ¬ n ∣ M} k = S2.card := by
    unfold c3_divCount; apply congrArg Finset.card; ext d; simp only [S2, Finset.mem_filter]
  rw [h0, h1, h2, hunion, Finset.card_union_of_disjoint hdisj]

private lemma c43_divCount_le (A : Set ℕ) (m : ℕ) : c3_divCount A m ≤ m := by
  classical
  unfold c3_divCount
  exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)

private lemma c43_divCount_add_eq_of_dvd (A : Set ℕ) (M k : ℕ) (hk : 1 ≤ k)
    (hA : ∀ n ∈ A, n ∣ M) :
    c3_divCount A (M + k) = c3_divCount A k := by
  unfold c3_divCount
  apply congrArg Finset.card
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd1, _⟩, hdA, hdk⟩
    have hdM : d ∣ M := hA d hdA
    have hdk' : d ∣ k := (Nat.dvd_add_right hdM).mp hdk
    exact ⟨⟨hd1, Nat.le_of_dvd (by omega) hdk'⟩, hdA, hdk'⟩
  · rintro ⟨⟨hd1, hdk_le⟩, hdA, hdk⟩
    have hdM : d ∣ M := hA d hdA
    exact ⟨⟨hd1, by omega⟩, hdA, dvd_add hdM hdk⟩

private lemma c43_summable_divCount_div_pow (A : Set ℕ) (b : ℕ) (hb : 2 ≤ b) :
    Summable (fun m : ℕ => (c3_divCount A (m + 1) : ℝ) / (b : ℝ) ^ (m + 1)) := by
  have hgeom : Summable (fun m : ℕ => (3 / 4 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hgeom
  have hle1 : (c3_divCount A (m + 1) : ℝ) ≤ (m + 1 : ℝ) := by
    exact_mod_cast c43_divCount_le A (m + 1)
  have hle2 : (m + 1 : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ m :=
    c43_nat_succ_le_two_mul_three_halves_pow m
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hpow : (2 : ℝ) ^ (m + 1) ≤ (b : ℝ) ^ (m + 1) :=
    pow_le_pow_left₀ (by norm_num) hb2 (m + 1)
  have hnum : (c3_divCount A (m + 1) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ m := le_trans hle1 hle2
  calc (c3_divCount A (m + 1) : ℝ) / (b : ℝ) ^ (m + 1)
      ≤ (2 * (3 / 2 : ℝ) ^ m) / (b : ℝ) ^ (m + 1) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (2 * (3 / 2 : ℝ) ^ m) / (2 : ℝ) ^ (m + 1) := by gcongr
    _ = (3 / 4 : ℝ) ^ m := by
        rw [pow_succ', mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), ← div_pow]
        norm_num

private lemma c44_summable_divCount_shift (A : Set ℕ) (b M : ℕ) (hb : 2 ≤ b) :
    Summable (fun k : ℕ => (c3_divCount A (M + k + 1) : ℝ) / (b : ℝ) ^ (k + 1)) := by
  have hbase := c43_summable_divCount_div_pow A b hb
  have hsh := (summable_nat_add_iff M).2 hbase
  have hmul := hsh.mul_left ((b : ℝ) ^ M)
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  refine hmul.congr (fun k => ?_)
  have heq : k + M + 1 = M + (k + 1) := by omega
  have heq2 : M + k + 1 = M + (k + 1) := by omega
  rw [heq, heq2, pow_add]
  field_simp [hb0]

private lemma c44_lambert_b_le_four_div_pow (S : Set ℕ) (b n₀ : ℕ) (hb : 2 ≤ b) (hn₀ : 1 ≤ n₀)
    (hS : ∀ n ∈ S, n₀ ≤ n) :
    (∑' n : S, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1)) ≤ 4 / (b : ℝ) ^ n₀ := by
  classical
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hgeo : Summable (fun k : ℕ => (2 : ℝ) / (b : ℝ) ^ (n₀ + k)) := by
    have h1 : Summable (fun k : ℕ => ((1 : ℝ) / (b : ℝ)) ^ k) :=
      summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one hb_pos]; linarith)
    refine (h1.mul_left ((2 : ℝ) / (b : ℝ) ^ n₀)).congr (fun k => ?_)
    rw [pow_add, one_div_pow]; ring
  have hval : (∑' k : ℕ, (2 : ℝ) / (b : ℝ) ^ (n₀ + k)) ≤ 4 / (b : ℝ) ^ n₀ := by
    have hsum : (∑' k : ℕ, (2 : ℝ) / (b : ℝ) ^ (n₀ + k)) =
        ((2 : ℝ) / (b : ℝ) ^ n₀) * (∑' k : ℕ, ((1 : ℝ) / (b : ℝ)) ^ k) := by
      rw [← tsum_mul_left]; congr 1; ext k; rw [pow_add, one_div_pow]; ring
    rw [hsum, tsum_geometric_of_lt_one (by positivity) (by rw [div_lt_one hb_pos]; linarith)]
    have hsub : (1 : ℝ) / 2 ≤ 1 - (1 : ℝ) / (b : ℝ) := by
      have : (1 : ℝ) / (b : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hb_real
      linarith
    have hinv : (1 - (1 : ℝ) / (b : ℝ))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hcoef : (0 : ℝ) ≤ (2 : ℝ) / (b : ℝ) ^ n₀ := by positivity
    calc
      ((2 : ℝ) / (b : ℝ) ^ n₀) * (1 - (1 : ℝ) / (b : ℝ))⁻¹
          ≤ ((2 : ℝ) / (b : ℝ) ^ n₀) * 2 := mul_le_mul_of_nonneg_left hinv hcoef
      _ = 4 / (b : ℝ) ^ n₀ := by ring
  let f : ℕ → ℝ := Set.indicator S (fun n => (1 : ℝ) / ((b : ℝ) ^ n - 1))
  have hle : ∀ k : ℕ, f (n₀ + k) ≤ (2 : ℝ) / (b : ℝ) ^ (n₀ + k) := by
    intro k
    dsimp only [f, Set.indicator]
    split_ifs with hmem
    · have hpow : (2 : ℝ) ≤ (b : ℝ) ^ (n₀ + k) := by
        calc (2 : ℝ) ≤ (b : ℝ) := hb_real
          _ = (b : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (b : ℝ) ^ (n₀ + k) := pow_le_pow_right₀ (by linarith) (by omega)
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    · positivity
  have hsum_f : Summable (fun k : ℕ => f (n₀ + k)) :=
    Summable.of_nonneg_of_le (fun k => by
      dsimp only [f, Set.indicator]; split_ifs
      · have : (1 : ℝ) < (b : ℝ) ^ (n₀ + k) := one_lt_pow₀ (by linarith) (by omega)
        exact div_nonneg zero_le_one (by linarith)
      · exact le_rfl) hle hgeo
  have hsum_f_all : Summable f := (summable_nat_add_iff n₀).1 (by simpa [Nat.add_comm] using hsum_f)
  have htsum_eq : (∑' n : S, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1)) = ∑' k : ℕ, f (n₀ + k) := by
    rw [tsum_subtype S (fun n => (1 : ℝ) / ((b : ℝ) ^ n - 1))]
    have hfin : ∑ m ∈ Finset.range n₀, f m = 0 := by
      refine Finset.sum_eq_zero (fun m hm => ?_)
      have hm' : m < n₀ := Finset.mem_range.1 hm
      dsimp only [f, Set.indicator]
      split_ifs with hmem
      · exact absurd (hS m hmem) (by omega)
      · rfl
    have hsplit := hsum_f_all.sum_add_tsum_nat_add n₀
    have hshift : (∑' k : ℕ, f (k + n₀)) = ∑' k : ℕ, f (n₀ + k) := by
      congr 1; ext k; rw [Nat.add_comm]
    change (∑' n : ℕ, f n) = ∑' k : ℕ, f (n₀ + k)
    rw [← hsplit, hfin, zero_add, hshift]
  rw [htsum_eq]
  exact (hsum_f.tsum_le_tsum hle hgeo).trans hval

private lemma c44_divCount_eq_zero_of_forall_not_dvd (A : Set ℕ) (m : ℕ)
    (h : ∀ n ∈ A, ¬ n ∣ m) : c3_divCount A m = 0 := by
  classical
  unfold c3_divCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d _hd hmem
  exact h d hmem.1 hmem.2

private lemma c44_divCount_pos_of_mem_dvd (A : Set ℕ) (d m : ℕ) (hdA : d ∈ A) (hd1 : 1 ≤ d)
    (hm : 1 ≤ m) (hdvd : d ∣ m) : 1 ≤ c3_divCount A m := by
  classical
  unfold c3_divCount
  refine Finset.card_pos.2 ⟨d, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hd1, Nat.le_of_dvd (by omega) hdvd⟩, hdA, hdvd⟩

private lemma c44_divTail_b_tail_le (A B : Set ℕ) (P : Finset ℕ) (b m M W : ℕ)
    (hb : 2 ≤ b) (hP : ∀ p ∈ P, Nat.Prime p) (hM : 1 ≤ M)
    (hQM : (∏ p ∈ P, p) ^ m ∣ M) (hsub : A ⊆ B ∪ c25_smoothSet P)
    (hB : ∀ n ∈ B, n ≤ M + W → n ∣ M) :
    c39_divTail_base_b b {n ∈ A | ¬ n ∣ M} M ≤
      ((M + min W (2 ^ m - 1) + 2 : ℕ) : ℝ) / (b : ℝ) ^ (min W (2 ^ m - 1)) := by
  classical
  let A_tail : Set ℕ := {n ∈ A | ¬ n ∣ M}
  let K : ℕ := min W (2 ^ m - 1)
  have hsum_dt := c44_summable_divCount_shift A_tail b M hb
  have hzero : ∀ k < K, c3_divCount A_tail (M + k + 1) = 0 := by
    intro k hk
    refine c44_divCount_eq_zero_of_forall_not_dvd A_tail (M + k + 1) (fun n hn => ?_)
    rcases hsub hn.1 with hnB | hnS
    · intro hdvd
      have hle : n ≤ M + k + 1 := Nat.le_of_dvd (by omega) hdvd
      have hkW : k < W := lt_of_lt_of_le hk (Nat.min_le_left _ _)
      exact hn.2 (hB n hnB (by omega))
    · have hk2 : k < 2 ^ m - 1 := lt_of_lt_of_le hk (Nat.min_le_right _ _)
      have heq : M + k + 1 = M + (k + 1) := by omega
      rw [heq]
      exact c43_smooth_not_dvd_add_of_lt P m M n (k + 1) hP hM hQM hnS hn.2 (by omega) (by omega)
  have hsplit := hsum_dt.sum_add_tsum_nat_add K
  have hfin_zero : ∑ k ∈ Finset.range K, (c3_divCount A_tail (M + k + 1) : ℝ) / (b : ℝ) ^ (k + 1) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    rw [hzero k (Finset.mem_range.1 hk), Nat.cast_zero, zero_div]
  have hdt_eq : c39_divTail_base_b b A_tail M =
      ∑' j : ℕ, (c3_divCount A_tail (M + (j + K) + 1) : ℝ) / (b : ℝ) ^ (j + K + 1) := by
    unfold c39_divTail_base_b
    rw [← hsplit, hfin_zero, zero_add]
  rw [hdt_eq]
  refine Real.tsum_le_of_sum_range_le (fun j => by positivity) (fun N => ?_)
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hstep : ∑ j ∈ Finset.range N, (c3_divCount A_tail (M + (j + K) + 1) : ℝ) / (b : ℝ) ^ (j + K + 1) ≤
      (1 / (b : ℝ) ^ K) * ∑ j ∈ Finset.range N, (((M + K + 1 : ℕ) : ℝ) + (j : ℝ)) / (2 : ℝ) ^ (j + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hcnt : (c3_divCount A_tail (M + (j + K) + 1) : ℝ) ≤ ((M + K + 1 : ℕ) : ℝ) + (j : ℝ) := by
      have hnat : c3_divCount A_tail (M + (j + K) + 1) ≤ (M + K + 1) + j := by
        have := c43_divCount_le A_tail (M + (j + K) + 1); omega
      exact_mod_cast hnat
    have hpow_ge : (2 : ℝ) ^ (j + 1) ≤ (b : ℝ) ^ (j + 1) :=
      pow_le_pow_left₀ (by norm_num) hb_real (j + 1)
    have hpow_split : (b : ℝ) ^ (j + K + 1) = (b : ℝ) ^ K * (b : ℝ) ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    have hring : (1 / (b : ℝ) ^ K) * ((((M + K + 1 : ℕ) : ℝ) + (j : ℝ)) / (2 : ℝ) ^ (j + 1)) =
        (((M + K + 1 : ℕ) : ℝ) + (j : ℝ)) / ((b : ℝ) ^ K * (2 : ℝ) ^ (j + 1)) := by ring
    rw [hpow_split, hring]
    exact div_le_div₀ (by positivity) hcnt (by positivity)
      (mul_le_mul_of_nonneg_left hpow_ge (by positivity))
  have hlin := c43_sum_range_linear_div_two_pow (M + K + 1) N
  have hmul_le : (1 / (b : ℝ) ^ K) * ∑ j ∈ Finset.range N, (((M + K + 1 : ℕ) : ℝ) + (j : ℝ)) / (2 : ℝ) ^ (j + 1) ≤
      (1 / (b : ℝ) ^ K) * (((M + K + 1 : ℕ) : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hlin (by positivity)
  have hcast : (1 / (b : ℝ) ^ K) * (((M + K + 1 : ℕ) : ℝ) + 1) = ((M + K + 2 : ℕ) : ℝ) / (b : ℝ) ^ K := by
    push_cast; ring
  exact (hstep.trans hmul_le).trans_eq hcast

private lemma c45_divTail_b_tail_gt_lambert (A B : Set ℕ) (P : Finset ℕ) (b m M : ℕ)
    (hb : 2 ≤ b) (hP : ∀ p ∈ P, Nat.Prime p) (hM : 3 ≤ M) (hm : 2 ≤ m)
    (hQM : (∏ p ∈ P, p) ^ m ∣ M) (hpos : ∀ n ∈ A, 1 ≤ n) (hA : A.Infinite)
    (hsub : A ⊆ B ∪ c25_smoothSet P) (hB : ∀ n ∈ B, n ≤ M → n ∣ M) :
    (∑' n : {n ∈ A | ¬ n ∣ M}, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1)) <
      c39_divTail_base_b b {n ∈ A | ¬ n ∣ M} M := by
  classical
  let A_tail : Set ℕ := {n ∈ A | ¬ n ∣ M}
  have hne : ∃ n, n ∈ A_tail := by
    obtain ⟨n, hnA, hnM⟩ := (hA.sdiff (Set.finite_Iic M)).nonempty
    exact ⟨n, hnA, fun hd => hnM (Nat.le_of_dvd (by omega) hd)⟩
  let n₀ : ℕ := Nat.find hne
  have hn₀_mem : n₀ ∈ A_tail := Nat.find_spec hne
  have hn₀_pos : 1 ≤ n₀ := hpos n₀ hn₀_mem.1
  have hn₀_min : ∀ n ∈ A_tail, n₀ ≤ n := fun n hn => Nat.find_min' hne hn
  have hL_le : (∑' n : A_tail, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1)) ≤ 4 / (b : ℝ) ^ n₀ :=
    c44_lambert_b_le_four_div_pow A_tail b n₀ hb hn₀_pos hn₀_min
  have hexk : ∃ k : ℕ, n₀ ∣ M + k + 1 ∧ k + 4 ≤ n₀ := by
    have hneM : n₀ ≠ M := fun heq => hn₀_mem.2 (heq ▸ dvd_rfl)
    rcases lt_or_gt_of_ne hneM with hlt | hgt
    · have hs : n₀ ∈ c25_smoothSet P := by
        rcases hsub hn₀_mem.1 with hBmem | hSmem
        · exact False.elim (hn₀_mem.2 (hB n₀ hBmem (by omega)))
        · exact hSmem
      have hmod_ge : 2 ^ m ≤ M % n₀ :=
        c43_smooth_mod_ge_two_pow P m M n₀ hP (by omega) hQM hs hn₀_mem.2
      have h4_le : 4 ≤ M % n₀ := le_trans (by
        have h22 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
        omega) hmod_ge
      have hmod_lt : M % n₀ < n₀ := Nat.mod_lt M (by omega)
      refine ⟨n₀ - M % n₀ - 1, ?_, by omega⟩
      refine ⟨M / n₀ + 1, ?_⟩
      have hdiv := Nat.div_add_mod M n₀
      have hmul : n₀ * (M / n₀ + 1) = n₀ * (M / n₀) + n₀ := by ring
      omega
    · refine ⟨n₀ - M - 1, ?_, by omega⟩
      have heq : M + (n₀ - M - 1) + 1 = n₀ := by omega
      rw [heq]
  rcases hexk with ⟨k, hdvd, hk_le⟩
  have hcnt : 1 ≤ c3_divCount A_tail (M + k + 1) :=
    c44_divCount_pos_of_mem_dvd A_tail n₀ (M + k + 1) hn₀_mem hn₀_pos (by omega) hdvd
  have hterm_le : (1 : ℝ) / (b : ℝ) ^ (k + 1) ≤ c39_divTail_base_b b A_tail M := by
    have h1 : (1 : ℝ) / (b : ℝ) ^ (k + 1) ≤
        (c3_divCount A_tail (M + k + 1) : ℝ) / (b : ℝ) ^ (k + 1) := by
      gcongr; exact_mod_cast hcnt
    have h2 := (c44_summable_divCount_shift A_tail b M hb).le_tsum k (fun j _ => by positivity)
    exact le_trans h1 h2
  have hgap : (4 : ℝ) / (b : ℝ) ^ n₀ < (1 : ℝ) / (b : ℝ) ^ (k + 1) := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    rw [div_lt_div_iff₀ (pow_pos hb_pos n₀) (pow_pos hb_pos (k + 1)), one_mul]
    have h4lt : (4 : ℝ) < (b : ℝ) ^ 3 := by
      have h8 : (8 : ℕ) ≤ b ^ 3 := by
        have : 2 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hb 3
        omega
      have h8r : (8 : ℝ) ≤ (b : ℝ) ^ 3 := by exact_mod_cast h8
      linarith
    have hpow_le : (b : ℝ) ^ (k + 4) ≤ (b : ℝ) ^ n₀ :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) hk_le
    calc
      (4 : ℝ) * (b : ℝ) ^ (k + 1) < (b : ℝ) ^ 3 * (b : ℝ) ^ (k + 1) := by gcongr
      _ = (b : ℝ) ^ (k + 4) := by rw [← pow_add]; congr 1; omega
      _ ≤ (b : ℝ) ^ n₀ := hpow_le
  exact lt_of_le_of_lt hL_le (lt_of_lt_of_le hgap hterm_le)

private lemma c45_lambert_b_eq_tsum_divCount (A : Set ℕ) (hpos : ∀ n ∈ A, 1 ≤ n)
    (b : ℕ) (hb : 2 ≤ b) :
    (∑' n : A, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1)) =
      ∑' m : ℕ, (c3_divCount A (m + 1) : ℝ) / (b : ℝ) ^ (m + 1) := by
  let f : A × ℕ → ℕ := fun p => (p.1 : ℕ) * (p.2 + 1) - 1
  let g : A × ℕ → ℝ := fun p => (1 : ℝ) / (b : ℝ) ^ ((p.1 : ℕ) * (p.2 + 1))
  have hfin : ∀ m : ℕ, Finite {p : A × ℕ // f p = m} := by
    intro m
    let emb : {p : A × ℕ // f p = m} → Fin (m + 2) × Fin (m + 1) := fun p =>
      have h1 : 1 ≤ (p.1.1 : ℕ) := hpos p.1.1.1 p.1.1.2
      have hmul : (p.1.1 : ℕ) * (p.1.2 + 1) = m + 1 := by
        have hge : 1 ≤ (p.1.1 : ℕ) * (p.1.2 + 1) := Nat.mul_pos h1 (Nat.succ_pos _)
        have hfm : (p.1.1 : ℕ) * (p.1.2 + 1) - 1 = m := p.2
        omega
      (⟨(p.1.1 : ℕ), by nlinarith⟩, ⟨p.1.2, by nlinarith⟩)
    refine Finite.of_injective emb (fun p q h => ?_)
    have h1 : (p.1.1 : ℕ) = (q.1.1 : ℕ) := by simpa [emb] using congrArg (fun x => x.1.1) h
    have h2 : p.1.2 = q.1.2 := by simpa [emb] using congrArg (fun x => x.2.1) h
    exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
  have hfib : ∀ m : ℕ,
      (∑' p : {p : A × ℕ // f p = m}, g p.1) =
        (c3_divCount A (m + 1) : ℝ) / (b : ℝ) ^ (m + 1) :=
    fun m => c43_fiber_card_divCount A hpos b m
  have hfib_sum : ∀ m : ℕ,
      Summable (fun p : {p : A × ℕ // f p = m} => g (Equiv.sigmaFiberEquiv f ⟨m, p⟩)) := by
    intro m
    have : Finite {p : A × ℕ // f p = m} := hfin m
    exact Summable.of_finite
  have hsigma : Summable (fun x : (m : ℕ) × {p : A × ℕ // f p = m} =>
      g (Equiv.sigmaFiberEquiv f x)) := by
    refine (summable_sigma_of_nonneg (fun _ => by dsimp only [g]; positivity)).mpr ⟨hfib_sum, ?_⟩
    simpa only [Equiv.sigmaFiberEquiv_apply, hfib] using c43_summable_divCount_div_pow A b hb
  have hg : Summable g := (Equiv.sigmaFiberEquiv f).summable_iff.mp hsigma
  have hg_row : ∀ n : A, Summable (fun k : ℕ => g (n, k)) :=
    fun n => hg.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
  calc
    (∑' n : A, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1))
      = ∑' n : A, ∑' k : ℕ, (1 : ℝ) / (b : ℝ) ^ ((n : ℕ) * (k + 1)) := by
          refine tsum_congr (fun n => c43_inv_pow_sub_one_eq_tsum b n.1 hb (hpos n.1 n.2))
    _ = ∑' p : A × ℕ, g p := (hg.tsum_prod' hg_row).symm
    _ = ∑' x : (m : ℕ) × {p : A × ℕ // f p = m}, g (Equiv.sigmaFiberEquiv f x) :=
          ((Equiv.sigmaFiberEquiv f).tsum_eq g).symm
    _ = ∑' m : ℕ, ∑' p : {p : A × ℕ // f p = m}, g p.1 := hsigma.tsum_sigma' hfib_sum
    _ = ∑' m : ℕ, (c3_divCount A (m + 1) : ℝ) / (b : ℝ) ^ (m + 1) := tsum_congr hfib

private lemma c45_divTail_b_sub_lambert_eq_tail (A : Set ℕ) (hpos : ∀ n ∈ A, 1 ≤ n)
    (b M : ℕ) (hb : 2 ≤ b) :
    c39_divTail_base_b b A M - (∑' n : A, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1)) =
      c39_divTail_base_b b {n ∈ A | ¬ n ∣ M} M -
        ∑' n : {n ∈ A | ¬ n ∣ M}, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1) := by
  let A_div : Set ℕ := {n ∈ A | n ∣ M}
  let A_tail : Set ℕ := {n ∈ A | ¬ n ∣ M}
  have hpos_tail : ∀ n ∈ A_tail, 1 ≤ n := fun n hn => hpos n hn.1
  have hL : (∑' n : A, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1)) =
      (∑' m : ℕ, (c3_divCount A_div (m + 1) : ℝ) / (b : ℝ) ^ (m + 1)) +
      (∑' n : A_tail, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1)) := by
    rw [c45_lambert_b_eq_tsum_divCount A hpos b hb,
        c45_lambert_b_eq_tsum_divCount A_tail hpos_tail b hb,
        ← (c43_summable_divCount_div_pow A_div b hb).tsum_add
            (c43_summable_divCount_div_pow A_tail b hb)]
    refine tsum_congr (fun m => ?_)
    have hs := c43_divCount_split_dvd A M (m + 1)
    rw [hs, Nat.cast_add, add_div]
  have hT : c39_divTail_base_b b A M =
      c39_divTail_base_b b A_div M + c39_divTail_base_b b A_tail M := by
    unfold c39_divTail_base_b
    rw [← (c44_summable_divCount_shift A_div b M hb).tsum_add
          (c44_summable_divCount_shift A_tail b M hb)]
    refine tsum_congr (fun k => ?_)
    have hs := c43_divCount_split_dvd A M (M + k + 1)
    rw [hs, Nat.cast_add, add_div]
  have hcancel : c39_divTail_base_b b A_div M =
      ∑' m : ℕ, (c3_divCount A_div (m + 1) : ℝ) / (b : ℝ) ^ (m + 1) := by
    unfold c39_divTail_base_b
    refine tsum_congr (fun k => ?_)
    have hadd : M + k + 1 = M + (k + 1) := by omega
    rw [hadd, c43_divCount_add_eq_of_dvd A_div M (k + 1) (Nat.succ_pos k) (fun _ hn => hn.2)]
  linarith

private def c45_HasSmoothDivisibleGaps (b : ℕ) (B : Set ℕ) (P : Finset ℕ) : Prop :=
  ∀ K : ℕ, ∃ M m W : ℕ, 3 ≤ M ∧ 2 ≤ m ∧ (∏ p ∈ P, p) ^ m ∣ M ∧
    (∀ n ∈ B, n ≤ M + W → n ∣ M) ∧
    K * (M + min W (2 ^ m - 1) + 2) < b ^ (min W (2 ^ m - 1))

private lemma c46_divTail_b_eq_pow_mul_lambert_sub_nat (A : Set ℕ) (hpos : ∀ n ∈ A, 1 ≤ n)
    (b M : ℕ) (hb : 2 ≤ b) :
    ∃ N : ℕ, c39_divTail_base_b b A M =
      (b : ℝ) ^ M * (∑' n : A, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1)) - (N : ℝ) := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hsum := c43_summable_divCount_div_pow A b hb
  have hsplit := hsum.sum_add_tsum_nat_add M
  refine ⟨∑ m ∈ Finset.range M, c3_divCount A (m + 1) * b ^ (M - 1 - m), ?_⟩
  rw [c45_lambert_b_eq_tsum_divCount A hpos b hb, ← hsplit, mul_add]
  have hfin : (b : ℝ) ^ M * ∑ m ∈ Finset.range M,
      (c3_divCount A (m + 1) : ℝ) / (b : ℝ) ^ (m + 1) =
      ((∑ m ∈ Finset.range M, c3_divCount A (m + 1) * b ^ (M - 1 - m) : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m + 1 ≤ M := Finset.mem_range.mp hm
    have hpow : (b : ℝ) ^ M = (b : ℝ) ^ (M - 1 - m) * (b : ℝ) ^ (m + 1) := by
      rw [← pow_add, show M - 1 - m + (m + 1) = M by omega]
    rw [hpow, mul_div_assoc', mul_comm ((b : ℝ) ^ (M - 1 - m)), mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero (m + 1) hb0)]
    push_cast; ring
  have htail : (b : ℝ) ^ M * ∑' k : ℕ,
      (c3_divCount A (k + M + 1) : ℝ) / (b : ℝ) ^ (k + M + 1) =
      c39_divTail_base_b b A M := by
    rw [← tsum_mul_left]
    change (∑' k : ℕ, (b : ℝ) ^ M *
      ((c3_divCount A (k + M + 1) : ℝ) / (b : ℝ) ^ (k + M + 1))) =
      ∑' k : ℕ, (c3_divCount A (M + k + 1) : ℝ) / (b : ℝ) ^ (k + 1)
    refine tsum_congr fun k => ?_
    have hidx : k + M + 1 = M + k + 1 := by omega
    have hpow : (b : ℝ) ^ (k + M + 1) = (b : ℝ) ^ M * (b : ℝ) ^ (k + 1) := by
      rw [← pow_add, show M + (k + 1) = k + M + 1 by omega]
    rw [hpow, hidx]
    field_simp
  linarith

private lemma c46_divTail_b_sub_lambert_int_of_rat (A : Set ℕ) (hpos : ∀ n ∈ A, 1 ≤ n)
    (b M : ℕ) (hb : 2 ≤ b) (r : ℚ)
    (hL : (∑' n : A, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1)) = (r : ℝ)) :
    ∃ z : ℤ, (r.den : ℝ) * (c39_divTail_base_b b A M - (r : ℝ)) = (z : ℝ) := by
  obtain ⟨N, hN⟩ := c46_divTail_b_eq_pow_mul_lambert_sub_nat A hpos b M hb
  rw [hL] at hN
  have hq : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
    rw [Rat.cast_def]
    have hden : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    field_simp
  refine ⟨(((b ^ M : ℕ) : ℤ) - 1) * r.num - (r.den : ℤ) * (N : ℤ), ?_⟩
  rw [hN]
  have hcalc : (r.den : ℝ) * ((b : ℝ) ^ M * (r : ℝ) - (N : ℝ) - (r : ℝ)) =
      ((b : ℝ) ^ M - 1) * ((r.den : ℝ) * (r : ℝ)) - (r.den : ℝ) * (N : ℝ) := by ring
  rw [hcalc, hq]
  push_cast; ring

private theorem c46_irrational_base_b_of_smooth_divisible_gaps
    (A B : Set ℕ) (P : Finset ℕ) (b : ℕ) (hb : 2 ≤ b)
    (hP : ∀ p ∈ P, Nat.Prime p) (hpos : ∀ n ∈ A, 1 ≤ n) (hAinf : A.Infinite)
    (hsub : A ⊆ B ∪ c25_smoothSet P) (hgaps : c45_HasSmoothDivisibleGaps b B P) :
    Irrational (∑' n : A, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1)) := by
  rintro ⟨r, hr⟩
  obtain ⟨M, m, W, hM3, hm2, hQM, hB, hK⟩ := hgaps r.den
  have hdiff_eq := c45_divTail_b_sub_lambert_eq_tail A hpos b M hb
  have hgt := c45_divTail_b_tail_gt_lambert A B P b m M hb hP hM3 hm2 hQM hpos hAinf hsub
    (fun n hn hle => hB n hn (by omega))
  have hle := c44_divTail_b_tail_le A B P b m M W hb hP (by omega) hQM hsub hB
  have hL_nonneg : 0 ≤ ∑' n : {n ∈ A | ¬ n ∣ M}, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1) := by
    refine tsum_nonneg fun n => div_nonneg zero_le_one ?_
    have hn1 : 1 ≤ (n : ℕ) := hpos n.1 n.2.1
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hpow : (2 : ℝ) ≤ (b : ℝ) ^ (n : ℕ) :=
      le_trans hb2 (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) hn1)
    linarith
  have hpos_diff : 0 < c39_divTail_base_b b A M - (r : ℝ) := by
    rw [hr, hdiff_eq]; linarith
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero r.den_nz)
  have hpow_pos : (0 : ℝ) < (b : ℝ) ^ min W (2 ^ m - 1) := by positivity
  have hK_real : (r.den : ℝ) * ((M + min W (2 ^ m - 1) + 2 : ℕ) : ℝ) <
      (b : ℝ) ^ min W (2 ^ m - 1) := by exact_mod_cast hK
  have hlt_one : (r.den : ℝ) * (c39_divTail_base_b b A M - (r : ℝ)) < 1 := by
    have h1 : c39_divTail_base_b b A M - (r : ℝ) ≤
        ((M + min W (2 ^ m - 1) + 2 : ℕ) : ℝ) / (b : ℝ) ^ min W (2 ^ m - 1) := by
      rw [hr, hdiff_eq]; linarith
    have h2 : (r.den : ℝ) * (c39_divTail_base_b b A M - (r : ℝ)) ≤
        (r.den : ℝ) * ((M + min W (2 ^ m - 1) + 2 : ℕ) : ℝ) / (b : ℝ) ^ min W (2 ^ m - 1) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 hden_pos.le
    have h3 : (r.den : ℝ) * ((M + min W (2 ^ m - 1) + 2 : ℕ) : ℝ) /
        (b : ℝ) ^ min W (2 ^ m - 1) < 1 := (div_lt_one hpow_pos).mpr hK_real
    linarith
  obtain ⟨z, hz⟩ := c46_divTail_b_sub_lambert_int_of_rat A hpos b M hb r hr.symm
  have hz_pos : (0 : ℤ) < z := by
    have hzr : (0 : ℝ) < (z : ℝ) := by rw [← hz]; exact mul_pos hden_pos hpos_diff
    exact_mod_cast hzr
  have hz_lt : z < (1 : ℤ) := by
    have hzr : (z : ℝ) < 1 := by rw [← hz]; exact hlt_one
    exact_mod_cast hzr
  omega

private lemma c48_sumTwoSq_mul_prime_iff (p n : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) :
    (∃ a b : ℕ, p * n = a ^ 2 + b ^ 2) ↔ (∃ a b : ℕ, n = a ^ 2 + b ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, d, hcd⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hcdZ : (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hcd
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  constructor
  · rintro ⟨a, b, hab⟩
    have habZ : (p : ℤ) * (n : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast hab
    have hstep : ∀ u v : ℤ, u ^ 2 + v ^ 2 = (p : ℤ) ^ 2 * (n : ℤ) → (p : ℤ) ∣ u →
        ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := by
      intro u v huv ⟨x, hx⟩
      have hv2 : (p : ℤ) ∣ v * v :=
        ⟨(p : ℤ) * (n : ℤ) - (p : ℤ) * x ^ 2, by rw [hx] at huv; linear_combination huv⟩
      obtain ⟨y, hy⟩ := (hpZ.dvd_or_dvd hv2).elim id id
      have hxy : (n : ℤ) = x ^ 2 + y ^ 2 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
        rw [hx, hy] at huv
        linear_combination -huv
      refine ⟨x.natAbs, y.natAbs, ?_⟩
      zify
      rw [sq_abs, sq_abs]
      exact hxy
    have hprod : ((a : ℤ) * c + (b : ℤ) * d) * ((a : ℤ) * c - (b : ℤ) * d) =
        (p : ℤ) * ((a : ℤ) ^ 2 - (n : ℤ) * (d : ℤ) ^ 2) := by
      linear_combination (a : ℤ) ^ 2 * hcdZ + (d : ℤ) ^ 2 * habZ
    rcases hpZ.dvd_or_dvd ⟨_, hprod⟩ with h1 | h2
    · exact hstep _ ((a : ℤ) * d - (b : ℤ) * c)
        (by linear_combination ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) * hcdZ - (p : ℤ) * habZ) h1
    · exact hstep _ ((a : ℤ) * d + (b : ℤ) * c)
        (by linear_combination ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) * hcdZ - (p : ℤ) * habZ) h2
  · rintro ⟨a, b, hab⟩
    have habZ : (n : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast hab
    refine ⟨((a : ℤ) * c + (b : ℤ) * d).natAbs, ((a : ℤ) * d - (b : ℤ) * c).natAbs, ?_⟩
    zify
    rw [sq_abs, sq_abs, ← hcdZ, habZ]
    ring

private theorem c48_irrational_sumTwoSq :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∃ a b : ℕ, n = a ^ 2 + b ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  refine c36_irrational_of_Q_mod_one_invariant 4 (by omega) _ (fun _ h => h.1) ?_ ?_
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k + 1) ^ 2) ?_ ?_
    · intro i j hij
      have h : i + 1 = j + 1 := by nlinarith
      omega
    · intro k
      exact ⟨Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k), k + 1, 0, by ring⟩
  · intro p hp hpmod a _
    have hp4 : p % 4 = 1 := hpmod
    by_cases ha : a = 0
    · subst ha
      constructor <;> rintro ⟨h, _⟩ <;> omega
    · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha
      have hpa1 : 1 ≤ p * a := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero ha)
      constructor
      · rintro ⟨_, h⟩
        exact ⟨hpa1, (c48_sumTwoSq_mul_prime_iff p a hp hp4).mpr h⟩
      · rintro ⟨_, h⟩
        exact ⟨ha1, (c48_sumTwoSq_mul_prime_iff p a hp hp4).mp h⟩

private lemma c48_exists_prime_modEq_one (D : ℕ) (hD : 1 ≤ D) :
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD D] := by
  by_cases hD1 : D = 1
  · subst hD1
    exact ⟨2, Nat.prime_two, by simp [Nat.ModEq]⟩
  · have hD2 : 2 ≤ D := by omega
    obtain ⟨k, hk, S, hScard, hS⟩ := c36_polyPrimeWindow_mod_one D hD2 1
    have hpos : 0 < S.card := by
      rw [hScard]
      unfold c29_tri
      have : 1 ≤ k := hk
      have : 2 ≤ k * (k + 1) := by nlinarith
      omega
    obtain ⟨p, hpS⟩ := Finset.card_pos.mp hpos
    exact ⟨p, (hS p hpS).1, (hS p hpS).2.1⟩

private lemma c48_divExpModSet_infinite (D k : ℕ) (Bad : Set ℕ) (hD : 1 ≤ D) (h1 : 1 % D ∉ Bad) :
    ({n : ℕ | 1 ≤ n ∧ ∀ q, q.Prime → q % D ∈ Bad → k ∣ n.factorization q}).Infinite := by
  obtain ⟨p, hp, hmod⟩ := c48_exists_prime_modEq_one D hD
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => p ^ m)
    (Nat.pow_right_injective hp.two_le) ?_
  intro m
  refine ⟨Nat.one_le_pow m p hp.pos, fun q _ hqBad => ?_⟩
  have hqp : q ≠ p := fun h => h1 (by rw [← (hmod : p % D = 1 % D), ← h]; exact hqBad)
  rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization,
    Finsupp.single_eq_of_ne hqp, smul_zero]
  exact dvd_zero k

private theorem c49_irrational_of_S_QD (D : ℕ) (hD : 1 ≤ D) :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∀ p, p.Prime → p ∣ n → p ≡ 1 [MOD D]},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  refine c36_irrational_of_Q_mod_one_invariant D hD
    {n : ℕ | 1 ≤ n ∧ ∀ p, p.Prime → p ∣ n → p ≡ 1 [MOD D]}
    (fun _ h => h.1) ?_ ?_
  · obtain ⟨p, hp, hp1⟩ := c48_exists_prime_modEq_one D hD
    refine Set.infinite_of_injective_forall_mem (Nat.pow_right_injective hp.two_le) (fun k => ?_)
    refine ⟨Nat.one_le_pow k p hp.pos, fun q hq hqd => ?_⟩
    have hqp : q ∣ p := hq.dvd_of_dvd_pow hqd
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    rw [heq]
    exact hp1
  · intro p hp hp1 a _hndvd
    constructor
    · rintro ⟨ha1, ha⟩
      refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero (by omega)), fun q hq hqd => ?_⟩
      rcases hq.dvd_mul.mp hqd with hqp | hqa
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp]
        exact hp1
      · exact ha q hq hqa
    · rintro ⟨hpa1, hpa⟩
      have ha1 : 1 ≤ a := by
        by_contra h
        have ha0 : a = 0 := by omega
        rw [ha0, mul_zero] at hpa1
        omega
      refine ⟨ha1, fun q hq hqa => hpa q hq (dvd_mul_of_dvd_right hqa p)⟩

private theorem c49_irrational_primeExpPred_mod (D : ℕ) (hD : 1 ≤ D)
    (P : ℕ → ℕ → Prop) (R : Set ℕ)
    (hP1 : ∀ p, p.Prime → p ≡ 1 [MOD D] → (P p 0 ↔ P p 1))
    (hinf : ({n : ℕ | 1 ≤ n ∧ n % D ∈ R ∧ ∀ q, q.Prime → P q (n.factorization q)}).Infinite) :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ n % D ∈ R ∧ ∀ q, q.Prime → P q (n.factorization q)},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  refine c36_irrational_of_Q_mod_one_invariant D hD
    {n : ℕ | 1 ≤ n ∧ n % D ∈ R ∧ ∀ q, q.Prime → P q (n.factorization q)}
    (fun _ h => h.1) hinf ?_
  intro p hp hmod a hndvd
  have hmod_mul : (p * a) % D = a % D := by
    have h1 : (p * a) % D = (1 * a) % D := hmod.mul_right a
    rw [one_mul] at h1
    exact h1
  have hfac_pa : a ≠ 0 → ∀ q, (p * a).factorization q =
      (if p = q then 1 else 0) + a.factorization q := by
    intro ha0 q
    rw [Nat.factorization_mul hp.ne_zero ha0, Finsupp.add_apply, hp.factorization,
      Finsupp.single_apply]
  have hfa_p : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
  constructor
  · rintro ⟨ha1, haR, haP⟩
    have ha0 : a ≠ 0 := by omega
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero ha0), ?_, ?_⟩
    · rw [hmod_mul]; exact haR
    · intro q hq
      rw [hfac_pa ha0 q]
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte, hfa_p, add_zero]
        have h0 : P p 0 := by
          have hcur := haP p hq
          rw [hfa_p] at hcur
          exact hcur
        exact (hP1 p hp hmod).mp h0
      · simp only [hpq, ↓reduceIte, zero_add]
        exact haP q hq
  · rintro ⟨hpa1, hpaR, hpaP⟩
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpa1
      omega
    refine ⟨Nat.one_le_iff_ne_zero.mpr ha0, ?_, ?_⟩
    · rw [← hmod_mul]; exact hpaR
    · intro q hq
      have hqpa := hpaP q hq
      rw [hfac_pa ha0 q] at hqpa
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte, hfa_p, add_zero] at hqpa
        rw [hfa_p]
        exact (hP1 p hp hmod).mpr hqpa
      · simp only [hpq, ↓reduceIte, zero_add] at hqpa
        exact hqpa

private theorem c49_irrational_divExpModSet (D k : ℕ) (Bad : Set ℕ)
    (hD : 1 ≤ D) (h1 : 1 % D ∉ Bad) :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∀ q, q.Prime → q % D ∈ Bad → k ∣ n.factorization q},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  have hset : {n : ℕ | 1 ≤ n ∧ ∀ q, q.Prime → q % D ∈ Bad → k ∣ n.factorization q} =
      {n : ℕ | 1 ≤ n ∧ n % D ∈ (Set.univ : Set ℕ) ∧
        ∀ q, q.Prime → (q % D ∈ Bad → k ∣ n.factorization q)} := by
    ext n
    constructor
    · rintro ⟨hn1, h⟩; exact ⟨hn1, Set.mem_univ _, h⟩
    · rintro ⟨hn1, _, h⟩; exact ⟨hn1, h⟩
  rw [hset]
  refine c49_irrational_primeExpPred_mod D hD (fun q e => q % D ∈ Bad → k ∣ e) Set.univ ?_ ?_
  · intro p _hp hmod
    have hpBad : p % D ∉ Bad := by
      change p % D = 1 % D at hmod
      rw [hmod]
      exact h1
    exact ⟨fun _ h => (hpBad h).elim, fun _ h => (hpBad h).elim⟩
  · rw [← hset]
    exact c48_divExpModSet_infinite D k Bad hD h1

private lemma c50_prime_eq_sq_add_four_sq (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ u v : ℕ, p = u ^ 2 + 4 * v ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  rcases Nat.even_or_odd x with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
    rcases Nat.even_or_odd y with ⟨v, hv⟩ | ⟨v, hv⟩
  · have : p = 4 * (u ^ 2 + v ^ 2) := by nlinarith
    omega
  · exact ⟨y, u, by nlinarith⟩
  · exact ⟨x, v, by nlinarith⟩
  · have : p = 4 * (u ^ 2 + u + v ^ 2 + v) + 2 := by nlinarith
    omega

private lemma c50_normForm_mul_prime_iff (k p u v n : ℕ) (hp : p.Prime)
    (hpu : p = u ^ 2 + k * v ^ 2) :
    (∃ x y : ℕ, n = x ^ 2 + k * y ^ 2) ↔ (∃ x y : ℕ, p * n = x ^ 2 + k * y ^ 2) := by
  constructor
  · rintro ⟨x, y, rfl⟩
    refine ⟨((u : ℤ) * x - (k : ℤ) * v * y).natAbs, u * y + v * x, ?_⟩
    rw [hpu]
    zify
    rw [sq_abs]
    ring
  · rintro ⟨a, b, hab⟩
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpu_z : (p : ℤ) = (u : ℤ) ^ 2 + (k : ℤ) * (v : ℤ) ^ 2 := by exact_mod_cast hpu
    have hab_z : (p : ℤ) * (n : ℤ) = (a : ℤ) ^ 2 + (k : ℤ) * (b : ℤ) ^ 2 := by exact_mod_cast hab
    have hprod : ((v : ℤ) * a - (u : ℤ) * b) * ((v : ℤ) * a + (u : ℤ) * b) =
        (p : ℤ) * ((v : ℤ) ^ 2 * n - (b : ℤ) ^ 2) := by
      have : (v : ℤ) ^ 2 * ((a : ℤ) ^ 2 + (k : ℤ) * (b : ℤ) ^ 2) -
          ((u : ℤ) ^ 2 + (k : ℤ) * (v : ℤ) ^ 2) * (b : ℤ) ^ 2 =
          ((v : ℤ) * a - (u : ℤ) * b) * ((v : ℤ) * a + (u : ℤ) * b) := by ring
      rw [← this, ← hab_z, ← hpu_z]
      ring
    have hdvd : (p : ℤ) ∣ (v : ℤ) * a - (u : ℤ) * b ∨ (p : ℤ) ∣ (v : ℤ) * a + (u : ℤ) * b :=
      hpz.dvd_or_dvd ⟨(v : ℤ) ^ 2 * n - (b : ℤ) ^ 2, hprod⟩
    have hex : ∃ b' : ℤ, b' ^ 2 = (b : ℤ) ^ 2 ∧ (p : ℤ) ∣ (v : ℤ) * a - (u : ℤ) * b' := by
      rcases hdvd with h | h
      · exact ⟨(b : ℤ), rfl, h⟩
      · exact ⟨-(b : ℤ), by ring, by simpa only [mul_neg, sub_neg_eq_add] using h⟩
    rcases hex with ⟨b', hb'sq, hdvd1⟩
    have hid : ((u : ℤ) * a + (k : ℤ) * v * b') ^ 2 + (k : ℤ) * ((v : ℤ) * a - (u : ℤ) * b') ^ 2 =
        (p : ℤ) ^ 2 * (n : ℤ) := by
      have h1 : (p : ℤ) * (n : ℤ) = (a : ℤ) ^ 2 + (k : ℤ) * b' ^ 2 := by rw [hb'sq]; exact hab_z
      have h2 : ((u : ℤ) ^ 2 + (k : ℤ) * (v : ℤ) ^ 2) * ((a : ℤ) ^ 2 + (k : ℤ) * b' ^ 2) =
          ((u : ℤ) * a + (k : ℤ) * v * b') ^ 2 + (k : ℤ) * ((v : ℤ) * a - (u : ℤ) * b') ^ 2 := by ring
      rw [← h2, ← hpu_z, ← h1]
      ring
    rcases hdvd1 with ⟨B, hB⟩
    have hdvd2sq : (p : ℤ) ∣ ((u : ℤ) * a + (k : ℤ) * v * b') ^ 2 := by
      refine ⟨(p : ℤ) * n - (k : ℤ) * (p : ℤ) * B ^ 2, ?_⟩
      rw [hB] at hid
      linear_combination hid
    have hdvd2 : (p : ℤ) ∣ (u : ℤ) * a + (k : ℤ) * v * b' := hpz.dvd_of_dvd_pow hdvd2sq
    rcases hdvd2 with ⟨A, hA⟩
    refine ⟨A.natAbs, B.natAbs, ?_⟩
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hmul : (p : ℤ) ^ 2 * (n : ℤ) = (p : ℤ) ^ 2 * (A ^ 2 + (k : ℤ) * B ^ 2) := by
      rw [← hid, hA, hB]
      ring
    have hn_z : (n : ℤ) = A ^ 2 + (k : ℤ) * B ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hp0) hmul
    zify
    rw [sq_abs, sq_abs]
    exact hn_z

private lemma c50_exists_sq_add_three_dvd (p : ℕ) (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ c : ℤ, (p : ℤ) ∣ c ^ 2 + 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  set ω : (ZMod p)ˣ := g ^ ((p - 1) / 3)
  have h3 : 3 ∣ p - 1 := by omega
  have hord_w : orderOf ω = 3 := by
    rw [orderOf_pow, hord_g, Nat.gcd_eq_right (Nat.div_dvd_of_dvd h3),
      Nat.div_div_self h3 (by omega)]
  have hw3 : (ω : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hord_w, pow_orderOf_eq_one, Units.val_one]
  have hw1 : (ω : ZMod p) ≠ 1 := by
    intro h1
    have hu : ω = 1 := Units.ext (by rw [h1, Units.val_one])
    rw [hu, orderOf_one] at hord_w
    omega
  have hpoly : (ω : ZMod p) ^ 2 + (ω : ZMod p) + 1 = 0 := by
    have hfac : ((ω : ZMod p) - 1) * ((ω : ZMod p) ^ 2 + (ω : ZMod p) + 1) = 0 := by
      linear_combination hw3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw1)
  set z : ZMod p := 2 * (ω : ZMod p) + 1
  have hz_sq : z ^ 2 + 3 = 0 := by simp only [z]; linear_combination 4 * hpoly
  refine ⟨(z.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact hz_sq

private lemma c50_thue_norm_exists (k p : ℕ) (hk : 1 ≤ k) (hp : p.Prime) (c : ℤ)
    (hc : (p : ℤ) ∣ c ^ 2 + (k : ℤ)) :
    ∃ a b : ℕ, 0 < a ^ 2 + k * b ^ 2 ∧ a ^ 2 + k * b ^ 2 < (k + 1) * p ∧ p ∣ a ^ 2 + k * b ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set s := p.sqrt
  have hss : s ^ 2 < p := by
    rw [sq]
    refine lt_of_le_of_ne (Nat.sqrt_le p) (fun h => ?_)
    rcases hp.eq_one_or_self_of_dvd s ⟨s, h.symm⟩ with h1 | hs
    · exact hp.ne_one (by rw [← h, h1, mul_one])
    · nlinarith [hp.two_le]
  have hlt : Fintype.card (ZMod p) < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
    rw [ZMod.card p, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  let f : Fin (s + 1) × Fin (s + 1) → ZMod p :=
    fun xy => ((xy.1 : ℕ) : ZMod p) + (c : ZMod p) * ((xy.2 : ℕ) : ZMod p)
  obtain ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  set a' : ℤ := (x₁ : ℕ) - (x₂ : ℕ) with ha'_def
  set b' : ℤ := (y₁ : ℕ) - (y₂ : ℕ) with hb'_def
  have hdiv : (p : ℤ) ∣ a' + c * b' := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hsub : f (x₁, y₁) - f (x₂, y₂) = 0 := sub_eq_zero.mpr hfeq
    have hcast : ((a' + c * b' : ℤ) : ZMod p) = f (x₁, y₁) - f (x₂, y₂) := by
      simp only [f, ha'_def, hb'_def, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      ring
    rw [hcast, hsub]
  have hdvd_z : (p : ℤ) ∣ a' ^ 2 + (k : ℤ) * b' ^ 2 := by
    have hid : a' ^ 2 + (k : ℤ) * b' ^ 2 = (a' + c * b') * (a' - c * b') + (c ^ 2 + (k : ℤ)) * b' ^ 2 := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left hdiv _) (dvd_mul_of_dvd_left hc _)
  refine ⟨a'.natAbs, b'.natAbs, ?_, ?_, ?_⟩
  · have hnz : a' ≠ 0 ∨ b' ≠ 0 := by
      by_cases hx : (x₁ : ℕ) = (x₂ : ℕ)
      · right
        intro hb0
        have hy : (y₁ : ℕ) = (y₂ : ℕ) := by omega
        exact hne (Prod.ext (Fin.ext hx) (Fin.ext hy))
      · left; omega
    rcases hnz with ha | hb
    · have : 0 < a'.natAbs := Int.natAbs_pos.mpr ha
      nlinarith
    · have : 0 < b'.natAbs := Int.natAbs_pos.mpr hb
      nlinarith
  · have ha_le : a'.natAbs ≤ s := by
      have hx1 : (x₁ : ℕ) ≤ s := Nat.lt_succ_iff.mp x₁.isLt
      have hx2 : (x₂ : ℕ) ≤ s := Nat.lt_succ_iff.mp x₂.isLt
      rw [ha'_def]; omega
    have hb_le : b'.natAbs ≤ s := by
      have hy1 : (y₁ : ℕ) ≤ s := Nat.lt_succ_iff.mp y₁.isLt
      have hy2 : (y₂ : ℕ) ≤ s := Nat.lt_succ_iff.mp y₂.isLt
      rw [hb'_def]; omega
    have ha2 : a'.natAbs ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left ha_le 2
    have hb2 : b'.natAbs ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hb_le 2
    nlinarith
  · rw [← Int.natCast_dvd_natCast]
    push_cast
    rw [sq_abs, sq_abs]
    exact hdvd_z

private lemma c50_prime_eq_sq_add_three_sq (p : ℕ) (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ u v : ℕ, p = u ^ 2 + 3 * v ^ 2 := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  obtain ⟨c, hc⟩ := c50_exists_sq_add_three_dvd p hp hp3
  obtain ⟨a, b, hpos, hlt, m, hm⟩ := c50_thue_norm_exists 3 p (by omega) hp c hc
  have hm_pos : 1 ≤ m := by nlinarith [hp.pos]
  have hm_le : m ≤ 3 := by nlinarith [hp.pos]
  interval_cases m
  · exact ⟨a, b, by linarith⟩
  · exfalso
    have hmod : (a ^ 2 + 3 * b ^ 2) % 4 ≠ 2 := by
      have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
      have hb4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      have hsqa : a ^ 2 % 4 = (a % 4) ^ 2 % 4 := by rw [sq, sq, Nat.mul_mod]
      have hsqb : b ^ 2 % 4 = (b % 4) ^ 2 % 4 := by rw [sq, sq, Nat.mul_mod]
      rcases ha4 with ha | ha | ha | ha <;> rcases hb4 with hb | hb | hb | hb <;>
        rw [Nat.add_mod, Nat.mul_mod, hsqa, hsqb, ha, hb] <;> decide
    have h2p : (p * 2) % 4 = 2 := by omega
    rw [hm] at hmod
    exact hmod h2p
  · have ha3 : 3 ∣ a := by
      have : 3 ∣ a ^ 2 := ⟨p - b ^ 2, by omega⟩
      exact Nat.prime_three.dvd_of_dvd_pow this
    rcases ha3 with ⟨a', rfl⟩
    exact ⟨b, a', by nlinarith⟩

private lemma c51_exists_sq_add_two_dvd (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 1) :
    ∃ c : ℤ, (p : ℤ) ∣ c ^ 2 + 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  set k : ℕ := (p - 1) / 8
  have hk8 : 8 * k = p - 1 := by omega
  have hkpos : 1 ≤ k := by have := hp.two_le; omega
  set ζ : (ZMod p)ˣ := g ^ k
  have hζ8 : ζ ^ 8 = 1 := by
    rw [show ζ ^ 8 = g ^ (k * 8) by rw [← pow_mul], mul_comm, hk8, ← hord, pow_orderOf_eq_one]
  have hζ4 : ζ ^ 4 ≠ 1 := by
    intro h
    have hpow : g ^ (k * 4) = 1 := by simpa only [ζ, ← pow_mul] using h
    have hle : orderOf g ≤ k * 4 := orderOf_le_of_pow_eq_one (by omega) hpow
    omega
  set z : ZMod p := (ζ : ZMod p)
  have hz8 : z ^ 8 = 1 := by
    rw [show z ^ 8 = ((ζ ^ 8 : (ZMod p)ˣ) : ZMod p) by simp only [z, Units.val_pow_eq_pow_val],
      hζ8, Units.val_one]
  have hz4_ne : z ^ 4 ≠ 1 := by
    intro h
    apply hζ4
    ext
    simpa only [z, Units.val_pow_eq_pow_val, Units.val_one] using h
  have hmul0 : (z ^ 4 - 1) * (z ^ 4 + 1) = 0 := by
    have h1 : (z ^ 4 - 1) * (z ^ 4 + 1) = z ^ 8 - 1 := by ring
    rw [h1, hz8, sub_self]
  have hz4_add : z ^ 4 + 1 = 0 := by
    rcases mul_eq_zero.mp hmul0 with h | h
    · exact absurd (sub_eq_zero.mp h) hz4_ne
    · exact h
  set w : ZMod p := z ^ 3 + z
  have hw : w ^ 2 + 2 = 0 := by
    have h1 : w ^ 2 + 2 = (z ^ 2 + 2) * (z ^ 4 + 1) := by dsimp only [w]; ring
    rw [h1, hz4_add, mul_zero]
  refine ⟨(w.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact hw

private lemma c51_prime_eq_sq_add_two_sq (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 1) :
    ∃ u v : ℕ, p = u ^ 2 + 2 * v ^ 2 := by
  obtain ⟨c, hc⟩ := c51_exists_sq_add_two_dvd p hp hp8
  obtain ⟨a, b, hpos, hlt, hdvd⟩ := c50_thue_norm_exists 2 p (by omega) hp c hc
  obtain ⟨m, hm⟩ := hdvd
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    subst h0
    simp only [mul_zero] at hm
    omega
  have hm_lt : m < 3 := by nlinarith [hp.pos]
  have hm12 : m = 1 ∨ m = 2 := by omega
  rcases hm12 with rfl | rfl
  · exact ⟨a, b, by linarith⟩
  · have h2a2 : 2 ∣ a ^ 2 := by omega
    obtain ⟨a', rfl⟩ := Nat.prime_two.dvd_of_dvd_pow h2a2
    exact ⟨b, a', by nlinarith⟩

private theorem c51_irrational_normForm_of_mod_one_rep (k D : ℕ) (hD : 1 ≤ D)
    (hrep : ∀ p, p.Prime → p ≡ 1 [MOD D] → ∃ u v : ℕ, p = u ^ 2 + k * v ^ 2) :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∃ x y : ℕ, n = x ^ 2 + k * y ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  refine c36_irrational_of_Q_mod_one_invariant D hD _ (fun _ hn => hn.1) ?_ ?_
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m + 1) ^ 2) ?_ ?_
    · intro m₁ m₂ h
      have h1 : m₁ + 1 = m₂ + 1 := Nat.pow_left_injective (show 2 ≠ 0 by omega) h
      omega
    · intro m
      exact ⟨Nat.one_le_pow 2 (m + 1) (by omega), m + 1, 0, by ring⟩
  · intro p hp hpD a _
    obtain ⟨u, v, hpu⟩ := hrep p hp hpD
    have hmul := c50_normForm_mul_prime_iff k p u v a hp hpu
    constructor
    · rintro ⟨ha1, hrep_a⟩
      exact ⟨Nat.mul_pos hp.pos ha1, hmul.mp hrep_a⟩
    · rintro ⟨hpa1, hrep_pa⟩
      have ha1 : 1 ≤ a := by
        by_contra ha0
        have h0 : a = 0 := by omega
        subst h0
        simp only [mul_zero] at hpa1
        omega
      exact ⟨ha1, hmul.mpr hrep_pa⟩

private theorem c51_irrational_x2_add_2y2 :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∃ x y : ℕ, n = x ^ 2 + 2 * y ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  refine c51_irrational_normForm_of_mod_one_rep 2 8 (by omega) fun p hp hp8 => ?_
  exact c51_prime_eq_sq_add_two_sq p hp (by rw [Nat.ModEq] at hp8; omega)

private theorem c51_irrational_x2_add_3y2 :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∃ x y : ℕ, n = x ^ 2 + 3 * y ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  refine c51_irrational_normForm_of_mod_one_rep 3 3 (by omega) fun p hp hp3 => ?_
  exact c50_prime_eq_sq_add_three_sq p hp (by rw [Nat.ModEq] at hp3; omega)

private theorem c51_irrational_x2_add_4y2 :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∃ x y : ℕ, n = x ^ 2 + 4 * y ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  refine c51_irrational_normForm_of_mod_one_rep 4 4 (by omega) fun p hp hp4 => ?_
  exact c50_prime_eq_sq_add_four_sq p hp (by rw [Nat.ModEq] at hp4; omega)

private theorem c51_irrational_symmDiff_finite_normForm (k D : ℕ) (hD : 1 ≤ D)
    (hrep : ∀ p, p.Prime → p ≡ 1 [MOD D] → ∃ u v : ℕ, p = u ^ 2 + k * v ^ 2)
    (A : Set ℕ)
    (hfin : (symmDiff A {n : ℕ | 1 ≤ n ∧ ∃ x y : ℕ, n = x ^ 2 + k * y ^ 2}).Finite) :
    Irrational (∑' n : A, (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) :=
  (c32_irrational_of_symmDiff_finite A _ hfin).mpr
    (c51_irrational_normForm_of_mod_one_rep k D hD hrep)

private theorem c51_irrational_normForm_mod_ap (k D₀ D r : ℕ) (hD : 1 ≤ D) (hdvd : D₀ ∣ D)
    (hrep : ∀ p, p.Prime → p ≡ 1 [MOD D₀] → ∃ u v : ℕ, p = u ^ 2 + k * v ^ 2)
    (hinf : {n : ℕ | 1 ≤ n ∧ n ≡ r [MOD D] ∧ ∃ x y : ℕ, n = x ^ 2 + k * y ^ 2}.Infinite) :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ n ≡ r [MOD D] ∧ ∃ x y : ℕ, n = x ^ 2 + k * y ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  refine c36_irrational_of_Q_mod_one_invariant D hD _ (fun _ hn => hn.1) hinf ?_
  intro p hp hpD a _
  obtain ⟨u, v, hpu⟩ := hrep p hp (hpD.of_dvd hdvd)
  have hmul := c50_normForm_mul_prime_iff k p u v a hp hpu
  have hpa_mod : p * a ≡ a [MOD D] := by
    simpa only [one_mul] using hpD.mul_right a
  constructor
  · rintro ⟨ha1, har, hrep_a⟩
    exact ⟨Nat.mul_pos hp.pos ha1, hpa_mod.trans har, hmul.mp hrep_a⟩
  · rintro ⟨hpa1, hpar, hrep_pa⟩
    have ha1 : 1 ≤ a := by
      by_contra ha0
      have h0 : a = 0 := by omega
      subst h0
      simp only [mul_zero] at hpa1
      omega
    exact ⟨ha1, hpa_mod.symm.trans hpar, hmul.mpr hrep_pa⟩


/-- **Theorem 1.2(a) (Master `Q_D`-multiplicative invariance criterion, base 2):**
If `D ≥ 1`, `A ⊆ ℕ_{≥ 1}` is infinite, and `a ∈ A ↔ p * a ∈ A` for every prime `p ≡ 1 [MOD D]`
and every `a` not divisible by `p`, then `∑_{n ∈ A} 1 / (2^n - 1)` is irrational. -/
theorem irrational_of_prime_mod_one_invariant (D : ℕ) (hD : 1 ≤ D) (A : Set ℕ)
    (hAsub : A ⊆ Set.Ici 1) (hAinf : A.Infinite)
    (hinv : ∀ p, p.Prime → p ≡ 1 [MOD D] → ∀ a, ¬ p ∣ a → (a ∈ A ↔ p * a ∈ A)) :
    Irrational (∑' n : A, (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) :=
  c36_irrational_of_Q_mod_one_invariant D hD A hAsub hAinf hinv

/-- **Theorem 1.2(b) (Eventually periodic supports, base 2):**
If `D ≥ 1`, `N₀ : ℕ`, and `A ⊆ ℕ_{≥ 1}` is infinite and satisfies `a ∈ A ↔ a + D ∈ A` for all
`a ≥ N₀`, then `∑_{n ∈ A} 1 / (2^n - 1)` is irrational. (Independent elementary base-2
specialization of Luca & Tachiya 2014, Thm. 1.1.) -/
theorem irrational_of_eventually_periodic (D N₀ : ℕ) (hD : 1 ≤ D) (A : Set ℕ)
    (hAsub : A ⊆ Set.Ici 1) (hAinf : A.Infinite)
    (hper : ∀ a, N₀ ≤ a → (a ∈ A ↔ a + D ∈ A)) :
    Irrational (∑' n : A, (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) :=
  c36_irrational_of_eventually_periodic D N₀ hD A hAsub hAinf hper

/-- **Theorem 1.2(c) (Squarefree integers in an arithmetic progression, base 2):**
If `D ≥ 1` and `{n ≥ 1 | Squarefree n ∧ n ≡ r [MOD D]}` is infinite, then its base-2 Lambert
subseries is irrational (`D = 1` recovers Duverney & Tachiya 2019). -/
theorem irrational_squarefree_mod_ap (D r : ℕ) (hD : 1 ≤ D)
    (hinf : {n : ℕ | 1 ≤ n ∧ Squarefree n ∧ n ≡ r [MOD D]}.Infinite) :
    Irrational
      (∑' n : {n : ℕ | 1 ≤ n ∧ Squarefree n ∧ n ≡ r [MOD D]},
        (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) :=
  c36_irrational_of_squarefree_ap D r hD hinf

/-- **Theorem 1.3(a) (Sums of two squares, base 2):**
The base-2 Lambert subseries over positive integers expressible as a sum of two squares
`n = a^2 + b^2` is irrational. -/
theorem irrational_sum_two_squares :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∃ a b : ℕ, n = a ^ 2 + b ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) :=
  c48_irrational_sumTwoSq

/-- **Theorem 1.3(b) (General binary quadratic norm form `x^2 + k y^2`, base 2):**
If `D ≥ 1` and every prime `p ≡ 1 [MOD D]` is representable as `u^2 + k v^2` (effective domain
`k ≥ 1`), then the base-2 Lambert subseries over `{n ≥ 1 | ∃ x y, n = x^2 + k y^2}` is
irrational. -/
theorem irrational_norm_form_of_mod_one_rep (k D : ℕ) (hD : 1 ≤ D)
    (hrep : ∀ p, p.Prime → p ≡ 1 [MOD D] → ∃ u v : ℕ, p = u ^ 2 + k * v ^ 2) :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∃ x y : ℕ, n = x ^ 2 + k * y ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) :=
  c51_irrational_normForm_of_mod_one_rep k D hD hrep

/-- **Theorem 1.3(c) (Norm form `x^2 + 2y^2`, base 2):**
The base-2 Lambert subseries over `{n ≥ 1 | ∃ x y, n = x^2 + 2 y^2}` is irrational. -/
theorem irrational_x2_add_2y2 :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∃ x y : ℕ, n = x ^ 2 + 2 * y ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) :=
  c51_irrational_x2_add_2y2

/-- **Theorem 1.3(d) (Norm form `x^2 + 3y^2`, base 2):**
The base-2 Lambert subseries over `{n ≥ 1 | ∃ x y, n = x^2 + 3 y^2}` is irrational. -/
theorem irrational_x2_add_3y2 :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∃ x y : ℕ, n = x ^ 2 + 3 * y ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) :=
  c51_irrational_x2_add_3y2

/-- **Theorem 1.3(e) (Norm form `x^2 + 4y^2`, base 2):**
The base-2 Lambert subseries over `{n ≥ 1 | ∃ x y, n = x^2 + 4 y^2}` is irrational. -/
theorem irrational_x2_add_4y2 :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∃ x y : ℕ, n = x ^ 2 + 4 * y ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) :=
  c51_irrational_x2_add_4y2

/-- **Theorem 1.3(f) (Binary norm forms in arithmetic progressions, base 2):**
If `D ≥ 1`, `D₀ ∣ D`, every prime `p ≡ 1 [MOD D₀]` is representable as `u^2 + k v^2` (effective
domain `k ≥ 1`), and `{n ≥ 1 | n ≡ r [MOD D] ∧ ∃ x y, n = x^2 + k y^2}` is infinite, then its
base-2 Lambert subseries is irrational. -/
theorem irrational_norm_form_mod_ap (k D₀ D r : ℕ) (hD : 1 ≤ D) (hdvd : D₀ ∣ D)
    (hrep : ∀ p, p.Prime → p ≡ 1 [MOD D₀] → ∃ u v : ℕ, p = u ^ 2 + k * v ^ 2)
    (hinf : {n : ℕ | 1 ≤ n ∧ n ≡ r [MOD D] ∧ ∃ x y : ℕ, n = x ^ 2 + k * y ^ 2}.Infinite) :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ n ≡ r [MOD D] ∧ ∃ x y : ℕ, n = x ^ 2 + k * y ^ 2},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) :=
  c51_irrational_normForm_mod_ap k D₀ D r hD hdvd hrep hinf

/-- **Theorem 1.3(g) (Finite symmetric-difference stability for binary norm forms, base 2):**
If `D ≥ 1`, every prime `p ≡ 1 [MOD D]` is representable as `u^2 + k v^2` (effective domain
`k ≥ 1`), `A ⊆ ℕ_{≥ 1}`, and `symmDiff A {n ≥ 1 | ∃ x y, n = x^2 + k y^2}` is finite, then
`∑_{n ∈ A} 1 / (2^n - 1)` is irrational. -/
theorem irrational_symmDiff_finite_norm_form (k D : ℕ) (hD : 1 ≤ D)
    (hrep : ∀ p, p.Prime → p ≡ 1 [MOD D] → ∃ u v : ℕ, p = u ^ 2 + k * v ^ 2)
    (A : Set ℕ) (hAsub : A ⊆ Set.Ici 1)
    (hfin : (symmDiff A {n : ℕ | 1 ≤ n ∧ ∃ x y : ℕ, n = x ^ 2 + k * y ^ 2}).Finite) :
    Irrational (∑' n : A, (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) := by
  let _ := hAsub
  exact c51_irrational_symmDiff_finite_normForm k D hD hrep A hfin

/-- **Theorem 1.4(a) (Local prime-exponent predicates with modulus constraint, base 2):**
If `D ≥ 1`, `P : ℕ → ℕ → Prop` satisfies `P p 0 ↔ P p 1` for every prime `p ≡ 1 [MOD D]`, and
`{n ≥ 1 | n % D ∈ R ∧ ∀ q prime, P q (n.factorization q)}` is infinite, then its base-2 Lambert
subseries is irrational. -/
theorem irrational_prime_exp_pred_mod (D : ℕ) (hD : 1 ≤ D)
    (P : ℕ → ℕ → Prop) (R : Set ℕ)
    (hP1 : ∀ p, p.Prime → p ≡ 1 [MOD D] → (P p 0 ↔ P p 1))
    (hinf : ({n : ℕ | 1 ≤ n ∧ n % D ∈ R ∧ ∀ q, q.Prime → P q (n.factorization q)}).Infinite) :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ n % D ∈ R ∧ ∀ q, q.Prime → P q (n.factorization q)},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) :=
  c49_irrational_primeExpPred_mod D hD P R hP1 hinf

/-- **Theorem 1.4(b) (Multiplicative monoid `S(Q_D)` of `p ≡ 1 [MOD D]` primes, base 2):**
For every `D ≥ 1`, the base-2 Lambert subseries over
`{n ≥ 1 | ∀ p prime, p ∣ n → p ≡ 1 [MOD D]}` is irrational. -/
theorem irrational_primes_mod_one_monoid (D : ℕ) (hD : 1 ≤ D) :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∀ p, p.Prime → p ∣ n → p ≡ 1 [MOD D]},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) :=
  c49_irrational_of_S_QD D hD

/-- **Theorem 1.4(c) (Modular prime-exponent divisibility sets, base 2):**
For every `D ≥ 1`, `k : ℕ`, and `Bad ⊆ ℕ` with `1 % D ∉ Bad`, the base-2 Lambert subseries over
`{n ≥ 1 | ∀ q prime, q % D ∈ Bad → k ∣ n.factorization q}` is irrational. Setting `k = 0`
recovers prime-avoidance supports `{n ≥ 1 | ∀ q prime, q ∣ n → q % D ∉ Bad}`. -/
theorem irrational_div_exp_mod_set (D k : ℕ) (Bad : Set ℕ)
    (hD : 1 ≤ D) (h1 : 1 % D ∉ Bad) :
    Irrational (∑' n : {n : ℕ | 1 ≤ n ∧ ∀ q, q.Prime → q % D ∈ Bad → k ∣ n.factorization q},
      (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) :=
  c49_irrational_divExpModSet D k Bad hD h1

/-- **Theorem 1.4(d) (Cofinite prime parity-flip criterion, base 2):**
If `A ⊆ ℕ_{≥ 1}` is infinite and there exists `N₀ : ℕ` such that `a ∈ A ↔ p * a ∉ A` for all
primes `p ≥ N₀` with `¬ p ∣ a`, then `∑_{n ∈ A} 1 / (2^n - 1)` is irrational. -/
theorem irrational_of_cofinite_prime_parity_flip (A : Set ℕ)
    (hAsub : A ⊆ Set.Ici 1) (hAinf : A.Infinite) (N₀ : ℕ)
    (hflip : ∀ p, Nat.Prime p → N₀ ≤ p → ∀ a, ¬ p ∣ a → (a ∈ A ↔ p * a ∉ A)) :
    Irrational (∑' n : A, (1 : ℝ) / ((2 : ℝ) ^ (n : ℕ) - 1)) :=
  c31_irrational_of_cofinite_prime_parity_flip A hAsub hAinf N₀ hflip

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
  refine c46_irrational_base_b_of_smooth_divisible_gaps A B P b hb hP hpos hAinf ?_ hgaps
  intro n hn
  rcases hsub hn with hB | ⟨h1, h2⟩
  · exact Or.inl hB
  · exact Or.inr ⟨by omega, h2⟩

end Erdos257

