module

public import VoronovskajaBernstein.Defs
import Mathlib

/-!
# Classical Voronovskaja Theorem for Bernstein Operators

Self-contained proof of Voronovskaja's asymptotic formula (`α = 1`) for the Bernstein operators
acting on `C^2` functions on `[0, 1]`, via exact falling-factorial moments and Taylor's theorem.
-/

namespace VoronovskajaBernsteinProof

open Topology Filter Real unitInterval Polynomial Finset VoronovskajaTypeFormula

/-- The explicit Bernstein basis weight `p_{n,k}(x) = C(n, k) x^k (1 - x)^(n - k)`. -/
private def bp (n k : ℕ) (x : ℝ) : ℝ :=
  (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)

private lemma bp_nonneg {n k : ℕ} {x : ℝ} (hx : x ∈ I) : 0 ≤ bp n k x := by
  unfold bp
  rcases hx with ⟨hx0, hx1⟩
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))
    (pow_nonneg (sub_nonneg.mpr hx1) _)

private lemma bezierBernstein_one_eq_sum (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    bezierBernstein n 1 f x = ∑ k ∈ range (n + 1), f (k / n) * bp n k x := by
  rw [bezierBernstein]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [rpow_one, rpow_one]
  congr 1
  have htail : bernsteinTail n k = bernsteinPolynomial ℝ n k + bernsteinTail n (k + 1) := by
    rw [bernsteinTail, bernsteinTail, ← insert_Icc_add_one_left_eq_Icc hkn, sum_insert]
    simp
  rw [htail, eval_add, add_sub_cancel_right]
  simp [bp, bernsteinPolynomial]

private lemma cast_descFactorial_succ (k m : ℕ) :
    ((k.descFactorial (m + 1) : ℕ) : ℝ) = (k.descFactorial m : ℝ) * ((k : ℝ) - m) := by
  by_cases h : m ≤ k
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h, mul_comm]
  · have hlt : k < m := Nat.lt_of_not_ge h
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt hlt),
      Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    simp

private lemma cast_descFactorial_one (k : ℕ) : ((k.descFactorial 1 : ℕ) : ℝ) = k := by
  simp

private lemma cast_descFactorial_two (k : ℕ) :
    ((k.descFactorial 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  rw [cast_descFactorial_succ, cast_descFactorial_one]; simp

private lemma cast_descFactorial_three (k : ℕ) :
    ((k.descFactorial 3 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
  rw [cast_descFactorial_succ, cast_descFactorial_two]; push_cast; ring

private lemma cast_descFactorial_four (k : ℕ) :
    ((k.descFactorial 4 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
  rw [cast_descFactorial_succ, cast_descFactorial_three]; push_cast; ring

private lemma sum_bp (n : ℕ) (x : ℝ) : ∑ k ∈ range (n + 1), bp n k x = 1 := by
  have h := add_pow x (1 - x) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine sum_congr rfl fun k _ => ?_
  unfold bp
  ring

private lemma sum_descFactorial_bp (m : ℕ) :
    ∀ (n : ℕ) (x : ℝ),
      ∑ k ∈ range (n + 1), (k.descFactorial m : ℝ) * bp n k x =
      (n.descFactorial m : ℝ) * x ^ m := by
  induction m with
  | zero =>
    intro n x
    simpa using sum_bp n x
  | succ m ih =>
    intro n x
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ']
      simp only [Nat.zero_descFactorial_succ, Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ k ∈ range (n + 1),
          ((k + 1).descFactorial (m + 1) : ℝ) * bp (n + 1) (k + 1) x =
          ((n + 1 : ℕ) : ℝ) * x * ((k.descFactorial m : ℝ) * bp n k x) := by
        intro k _
        have hch : ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
            ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
        rw [Nat.succ_descFactorial_succ, Nat.cast_mul]
        unfold bp
        rw [Nat.succ_sub_succ, pow_succ]
        calc
          ((k + 1 : ℕ) : ℝ) * (k.descFactorial m : ℝ) *
              (((n + 1).choose (k + 1) : ℝ) * (x ^ k * x) * (1 - x) ^ (n - k))
            = (((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
                (k.descFactorial m : ℝ) * x ^ k * x * (1 - x) ^ (n - k) := by ring
          _ = (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) *
                (k.descFactorial m : ℝ) * x ^ k * x * (1 - x) ^ (n - k) := by rw [hch]
          _ = ((n + 1 : ℕ) : ℝ) * x *
                ((k.descFactorial m : ℝ) * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))) := by ring
      rw [sum_congr rfl hterm, ← mul_sum, ih n x, Nat.succ_descFactorial_succ, Nat.cast_mul, pow_succ]
      ring

private lemma sum_pow_one_bp (n : ℕ) (x : ℝ) :
    ∑ k ∈ range (n + 1), (k : ℝ) * bp n k x = (n : ℝ) * x := by
  simpa [cast_descFactorial_one] using sum_descFactorial_bp 1 n x

private lemma sum_pow_two_bp (n : ℕ) (x : ℝ) :
    ∑ k ∈ range (n + 1), (k : ℝ) ^ 2 * bp n k x =
      (n : ℝ) * ((n : ℝ) - 1) * x ^ 2 + (n : ℝ) * x := by
  have h2 := sum_descFactorial_bp 2 n x
  have h1 := sum_descFactorial_bp 1 n x
  simp only [cast_descFactorial_two, cast_descFactorial_one] at h2 h1
  calc
    ∑ k ∈ range (n + 1), (k : ℝ) ^ 2 * bp n k x
      = ∑ k ∈ range (n + 1), (((k : ℝ) * ((k : ℝ) - 1)) * bp n k x + (k : ℝ) * bp n k x) := by
          refine sum_congr rfl fun k _ => ?_; ring
    _ = (∑ k ∈ range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * bp n k x) +
        (∑ k ∈ range (n + 1), (k : ℝ) * bp n k x) := sum_add_distrib
    _ = (n : ℝ) * ((n : ℝ) - 1) * x ^ 2 + (n : ℝ) * x := by rw [h2, h1]; ring

private lemma sum_pow_three_bp (n : ℕ) (x : ℝ) :
    ∑ k ∈ range (n + 1), (k : ℝ) ^ 3 * bp n k x =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * x ^ 3 +
      3 * ((n : ℝ) * ((n : ℝ) - 1) * x ^ 2) + (n : ℝ) * x := by
  have h3 := sum_descFactorial_bp 3 n x
  have h2 := sum_descFactorial_bp 2 n x
  have h1 := sum_descFactorial_bp 1 n x
  simp only [cast_descFactorial_three, cast_descFactorial_two, cast_descFactorial_one] at h3 h2 h1
  calc
    ∑ k ∈ range (n + 1), (k : ℝ) ^ 3 * bp n k x
      = ∑ k ∈ range (n + 1),
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * bp n k x +
           3 * ((k : ℝ) * ((k : ℝ) - 1) * bp n k x) + (k : ℝ) * bp n k x) := by
          refine sum_congr rfl fun k _ => ?_; ring
    _ = (∑ k ∈ range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * bp n k x) +
        3 * (∑ k ∈ range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * bp n k x) +
        (∑ k ∈ range (n + 1), (k : ℝ) * bp n k x) := by
          rw [sum_add_distrib, sum_add_distrib, mul_sum]
    _ = _ := by rw [h3, h2, h1]; ring

private lemma sum_pow_four_bp (n : ℕ) (x : ℝ) :
    ∑ k ∈ range (n + 1), (k : ℝ) ^ 4 * bp n k x =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * x ^ 4 +
      6 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * x ^ 3) +
      7 * ((n : ℝ) * ((n : ℝ) - 1) * x ^ 2) + (n : ℝ) * x := by
  have h4 := sum_descFactorial_bp 4 n x
  have h3 := sum_descFactorial_bp 3 n x
  have h2 := sum_descFactorial_bp 2 n x
  have h1 := sum_descFactorial_bp 1 n x
  simp only [cast_descFactorial_four, cast_descFactorial_three, cast_descFactorial_two,
    cast_descFactorial_one] at h4 h3 h2 h1
  calc
    ∑ k ∈ range (n + 1), (k : ℝ) ^ 4 * bp n k x
      = ∑ k ∈ range (n + 1),
          ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * bp n k x +
           6 * ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * bp n k x) +
           7 * ((k : ℝ) * ((k : ℝ) - 1) * bp n k x) + (k : ℝ) * bp n k x) := by
          refine sum_congr rfl fun k _ => ?_; ring
    _ = (∑ k ∈ range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * bp n k x) +
        6 * (∑ k ∈ range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * bp n k x) +
        7 * (∑ k ∈ range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * bp n k x) +
        (∑ k ∈ range (n + 1), (k : ℝ) * bp n k x) := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, mul_sum, mul_sum]
    _ = _ := by rw [h4, h3, h2, h1]; ring

private lemma sum_centered_one_bp (n : ℕ) (x : ℝ) :
    ∑ k ∈ range (n + 1), ((k : ℝ) - (n : ℝ) * x) * bp n k x = 0 := by
  calc
    ∑ k ∈ range (n + 1), ((k : ℝ) - (n : ℝ) * x) * bp n k x
      = (∑ k ∈ range (n + 1), (k : ℝ) * bp n k x) -
        (n : ℝ) * x * (∑ k ∈ range (n + 1), bp n k x) := by
          rw [mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun k _ => ?_; ring
    _ = 0 := by rw [sum_pow_one_bp, sum_bp]; ring

private lemma sum_centered_two_bp (n : ℕ) (x : ℝ) :
    ∑ k ∈ range (n + 1), ((k : ℝ) - (n : ℝ) * x) ^ 2 * bp n k x = (n : ℝ) * x * (1 - x) := by
  calc
    ∑ k ∈ range (n + 1), ((k : ℝ) - (n : ℝ) * x) ^ 2 * bp n k x
      = (∑ k ∈ range (n + 1), (k : ℝ) ^ 2 * bp n k x) -
        2 * (n : ℝ) * x * (∑ k ∈ range (n + 1), (k : ℝ) * bp n k x) +
        ((n : ℝ) * x) ^ 2 * (∑ k ∈ range (n + 1), bp n k x) := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun k _ => ?_; ring
    _ = (n : ℝ) * x * (1 - x) := by rw [sum_pow_two_bp, sum_pow_one_bp, sum_bp]; ring

private lemma sum_centered_four_bp (n : ℕ) (x : ℝ) :
    ∑ k ∈ range (n + 1), ((k : ℝ) - (n : ℝ) * x) ^ 4 * bp n k x =
      3 * (n : ℝ) ^ 2 * x ^ 2 * (1 - x) ^ 2 + (n : ℝ) * x * (1 - x) * (1 - 6 * x * (1 - x)) := by
  calc
    ∑ k ∈ range (n + 1), ((k : ℝ) - (n : ℝ) * x) ^ 4 * bp n k x
      = (∑ k ∈ range (n + 1), (k : ℝ) ^ 4 * bp n k x) -
        4 * ((n : ℝ) * x) * (∑ k ∈ range (n + 1), (k : ℝ) ^ 3 * bp n k x) +
        6 * ((n : ℝ) * x) ^ 2 * (∑ k ∈ range (n + 1), (k : ℝ) ^ 2 * bp n k x) -
        4 * ((n : ℝ) * x) ^ 3 * (∑ k ∈ range (n + 1), (k : ℝ) * bp n k x) +
        ((n : ℝ) * x) ^ 4 * (∑ k ∈ range (n + 1), bp n k x) := by
          simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun k _ => ?_; ring
    _ = _ := by
          rw [sum_pow_four_bp, sum_pow_three_bp, sum_pow_two_bp, sum_pow_one_bp, sum_bp]
          ring

private lemma sum_centered_four_bp_le {n : ℕ} {x : ℝ} (hx : x ∈ I) :
    ∑ k ∈ range (n + 1), ((k : ℝ) - (n : ℝ) * x) ^ 4 * bp n k x ≤ (n : ℝ) ^ 2 := by
  rw [sum_centered_four_bp]
  set v := x * (1 - x)
  have hv0 : 0 ≤ v := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hv1 : v ≤ 1 / 4 := by
    have : 0 ≤ (x - 1 / 2) ^ 2 := sq_nonneg _
    dsimp [v]
    linarith
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : n ≤ n * n := Nat.le_mul_self n
    exact_mod_cast (by simpa [sq] using this)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 3 * (n : ℝ) ^ 2 * x ^ 2 * (1 - x) ^ 2 = 3 * (n : ℝ) ^ 2 * v ^ 2 := by
    dsimp [v]; ring
  have h2 : (n : ℝ) * x * (1 - x) * (1 - 6 * x * (1 - x)) = (n : ℝ) * v * (1 - 6 * v) := by
    dsimp [v]; ring
  rw [h1, h2]
  have h3 : 3 * (n : ℝ) ^ 2 * v ^ 2 ≤ 3 / 16 * (n : ℝ) ^ 2 := by
    have hvsq : v ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
    nlinarith
  have h4 : (n : ℝ) * v * (1 - 6 * v) ≤ 1 / 4 * (n : ℝ) := by
    have : v * (1 - 6 * v) ≤ 1 / 4 := by nlinarith
    nlinarith
  nlinarith

private lemma sum_div_centered_one_bp {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    ∑ k ∈ range (n + 1), ((k : ℝ) / n - x) * bp n k x = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h := sum_centered_one_bp n x
  have heq : ∑ k ∈ range (n + 1), ((k : ℝ) / n - x) * bp n k x =
      (1 / (n : ℝ)) * ∑ k ∈ range (n + 1), ((k : ℝ) - (n : ℝ) * x) * bp n k x := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    field_simp
  rw [heq, h, mul_zero]

private lemma sum_div_centered_two_bp {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    ∑ k ∈ range (n + 1), ((k : ℝ) / n - x) ^ 2 * bp n k x = x * (1 - x) / n := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h := sum_centered_two_bp n x
  have heq : ∑ k ∈ range (n + 1), ((k : ℝ) / n - x) ^ 2 * bp n k x =
      (1 / (n : ℝ) ^ 2) * ∑ k ∈ range (n + 1), ((k : ℝ) - (n : ℝ) * x) ^ 2 * bp n k x := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    field_simp
  rw [heq, h]
  field_simp

private lemma sum_div_centered_four_bp_le {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : x ∈ I) :
    ∑ k ∈ range (n + 1), ((k : ℝ) / n - x) ^ 4 * bp n k x ≤ 1 / (n : ℝ) ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) 4
  have heq : ∑ k ∈ range (n + 1), ((k : ℝ) / n - x) ^ 4 * bp n k x =
      (1 / (n : ℝ) ^ 4) * ∑ k ∈ range (n + 1), ((k : ℝ) - (n : ℝ) * x) ^ 4 * bp n k x := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    field_simp
  rw [heq]
  have hle := mul_le_mul_of_nonneg_left (sum_centered_four_bp_le (n := n) hx) (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 4)
  refine hle.trans_eq ?_
  field_simp

private lemma taylorWithinEval_two (f : ℝ → ℝ) (s : Set ℝ) (x y : ℝ) :
    taylorWithinEval f 2 s x y =
      f x + iteratedDerivWithin 1 f s x * (y - x) +
      (1 / 2) * iteratedDerivWithin 2 f s x * (y - x) ^ 2 := by
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one, smul_eq_mul]
  ring

theorem voronovskaja_bernstein
    (f : ℝ → ℝ) (x : ℝ) (hx : x ∈ I) (hf : ContDiffOn ℝ 2 f I) :
    let f'' : ℝ := iteratedDerivWithin 2 f I x
    Tendsto (fun (n : ℕ) => (n : ℝ) * (bezierBernstein n 1 f x - f x))
      atTop (𝓝 ((1 / 2) * x * (1 - x) * f'')) := by
  dsimp only
  set f' : ℝ := iteratedDerivWithin 1 f I x
  set f'' : ℝ := iteratedDerivWithin 2 f I x
  let r : ℝ → ℝ := fun y => f y - taylorWithinEval f 2 I x y
  let h : ℝ → ℝ := fun y => r y / (y - x) ^ 2
  have h_eq : ∀ y : ℝ, f y = f x + f' * (y - x) + (1 / 2) * f'' * (y - x) ^ 2 + h y * (y - x) ^ 2 := by
    intro y
    by_cases hyx : y = x
    · subst hyx
      simp [h, r]
    · have hsq : (y - x) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hyx)
      dsimp only [h, r]
      rw [div_mul_cancel₀ _ hsq, taylorWithinEval_two]
      ring
  have hh_tendsto : Tendsto h (𝓝[I] x) (𝓝 0) :=
    Real.taylor_tendsto (convex_Icc 0 1) hx hf
  -- Show `h` is globally bounded on `I`
  have hh_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ I, |h y| ≤ M := by
    rw [Metric.tendsto_nhdsWithin_nhds] at hh_tendsto
    obtain ⟨δ₀, hδ₀, hsmall⟩ := hh_tendsto 1 one_pos
    have hr_cont : ContinuousOn r I := by
      have hpoly : ContinuousOn (fun y => taylorWithinEval f 2 I x y) I := by
        simp_rw [taylorWithinEval_two]
        fun_prop
      exact hf.continuousOn.sub hpoly
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hr_cont
    refine ⟨max 1 (max B 0 / δ₀ ^ 2), le_trans zero_le_one (le_max_left _ _), fun y hy => ?_⟩
    by_cases hdist : |y - x| < δ₀
    · have hlt := hsmall hy (by simpa [Real.dist_eq] using hdist)
      rw [Real.dist_eq, sub_zero] at hlt
      exact le_trans hlt.le (le_max_left _ _)
    · push Not at hdist
      have hsq_ge : δ₀ ^ 2 ≤ (y - x) ^ 2 := by
        rw [← sq_abs (y - x)]
        exact pow_le_pow_left₀ hδ₀.le hdist 2
      have hry : |r y| ≤ max B 0 := le_trans (by simpa [Real.norm_eq_abs] using hB y hy) (le_max_left _ _)
      have hdiv : |h y| ≤ max B 0 / δ₀ ^ 2 := by
        dsimp only [h]
        rw [abs_div, abs_of_nonneg (sq_nonneg (y - x))]
        exact div_le_div₀ (le_max_right B 0) hry (pow_pos hδ₀ 2) hsq_ge
      exact le_trans hdiv (le_max_right _ _)
  obtain ⟨M, hM0, hM⟩ := hh_bound
  -- Rewrite the target as tending of the remainder sum to 0
  have hrem_eq : ∀ n : ℕ, n ≠ 0 →
      (n : ℝ) * (bezierBernstein n 1 f x - f x) - (1 / 2) * x * (1 - x) * f'' =
      (n : ℝ) * ∑ k ∈ range (n + 1), h ((k : ℝ) / n) * ((k : ℝ) / n - x) ^ 2 * bp n k x := by
    intro n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [bezierBernstein_one_eq_sum]
    have hdiff : (∑ k ∈ range (n + 1), f ((k : ℝ) / n) * bp n k x) - f x =
        ∑ k ∈ range (n + 1), (f ((k : ℝ) / n) - f x) * bp n k x := by
      conv_lhs => rhs; rw [← mul_one (f x), ← sum_bp n x, mul_sum]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_; ring
    rw [hdiff]
    have hexpand : ∑ k ∈ range (n + 1), (f ((k : ℝ) / n) - f x) * bp n k x =
        f' * (∑ k ∈ range (n + 1), ((k : ℝ) / n - x) * bp n k x) +
        (1 / 2) * f'' * (∑ k ∈ range (n + 1), ((k : ℝ) / n - x) ^ 2 * bp n k x) +
        ∑ k ∈ range (n + 1), h ((k : ℝ) / n) * ((k : ℝ) / n - x) ^ 2 * bp n k x := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [h_eq ((k : ℝ) / n)]
      ring
    rw [hexpand, sum_div_centered_one_bp hn, sum_div_centered_two_bp hn]
    field_simp
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_nhdsWithin_nhds] at hh_tendsto
  obtain ⟨δ, hδ, hsmall⟩ := hh_tendsto (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt ((M / δ ^ 2) / (ε / 2))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn1
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [Real.dist_eq, hrem_eq n hn0, abs_mul, abs_of_pos hnR_pos]
  have hsum_abs :
      |∑ k ∈ range (n + 1), h ((k : ℝ) / n) * ((k : ℝ) / n - x) ^ 2 * bp n k x| ≤
      ∑ k ∈ range (n + 1),
        ((ε / 2) * ((k : ℝ) / n - x) ^ 2 + (M / δ ^ 2) * ((k : ℝ) / n - x) ^ 4) * bp n k x := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    have hk_le : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    have hkn_mem : (k : ℝ) / n ∈ I := by
      constructor
      · positivity
      · exact (div_le_one hnR_pos).mpr (Nat.cast_le.mpr hk_le)
    have hbp0 : 0 ≤ bp n k x := bp_nonneg hx
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ((k : ℝ) / n - x)), abs_of_nonneg hbp0]
    refine mul_le_mul_of_nonneg_right ?_ hbp0
    by_cases hdist : |(k : ℝ) / n - x| < δ
    · have hlt := hsmall hkn_mem (by simpa [Real.dist_eq] using hdist)
      rw [Real.dist_eq, sub_zero] at hlt
      have h1 : |h ((k : ℝ) / n)| * ((k : ℝ) / n - x) ^ 2 ≤ (ε / 2) * ((k : ℝ) / n - x) ^ 2 :=
        mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
      have h2 : 0 ≤ (M / δ ^ 2) * ((k : ℝ) / n - x) ^ 4 := by positivity
      linarith
    · push Not at hdist
      have hδsq_pos : 0 < δ ^ 2 := pow_pos hδ 2
      have hsq_ge : δ ^ 2 ≤ ((k : ℝ) / n - x) ^ 2 := by
        rw [← sq_abs ((k : ℝ) / n - x)]
        exact pow_le_pow_left₀ hδ.le hdist 2
      have h1_le : 1 ≤ ((k : ℝ) / n - x) ^ 2 / δ ^ 2 := (one_le_div hδsq_pos).mpr hsq_ge
      have hM_le : |h ((k : ℝ) / n)| ≤ M := hM _ hkn_mem
      have h2 : |h ((k : ℝ) / n)| * ((k : ℝ) / n - x) ^ 2 ≤
          (M / δ ^ 2) * ((k : ℝ) / n - x) ^ 4 := by
        calc
          |h ((k : ℝ) / n)| * ((k : ℝ) / n - x) ^ 2
            ≤ M * ((k : ℝ) / n - x) ^ 2 := mul_le_mul_of_nonneg_right hM_le (sq_nonneg _)
          _ = M * 1 * ((k : ℝ) / n - x) ^ 2 := by ring
          _ ≤ M * (((k : ℝ) / n - x) ^ 2 / δ ^ 2) * ((k : ℝ) / n - x) ^ 2 := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le hM0) (sq_nonneg _)
          _ = (M / δ ^ 2) * ((k : ℝ) / n - x) ^ 4 := by ring
      have h1 : 0 ≤ (ε / 2) * ((k : ℝ) / n - x) ^ 2 := by positivity
      linarith
  have hsum_eval :
      ∑ k ∈ range (n + 1),
        ((ε / 2) * ((k : ℝ) / n - x) ^ 2 + (M / δ ^ 2) * ((k : ℝ) / n - x) ^ 4) * bp n k x ≤
      (ε / 2) * (x * (1 - x) / n) + (M / δ ^ 2) * (1 / (n : ℝ) ^ 2) := by
    have hsplit :
        ∑ k ∈ range (n + 1),
          ((ε / 2) * ((k : ℝ) / n - x) ^ 2 + (M / δ ^ 2) * ((k : ℝ) / n - x) ^ 4) * bp n k x =
        (ε / 2) * (∑ k ∈ range (n + 1), ((k : ℝ) / n - x) ^ 2 * bp n k x) +
        (M / δ ^ 2) * (∑ k ∈ range (n + 1), ((k : ℝ) / n - x) ^ 4 * bp n k x) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_; ring
    rw [hsplit, sum_div_centered_two_bp hn0]
    gcongr
    exact sum_div_centered_four_bp_le hn0 hx
  have hmul_bound :
      (n : ℝ) * |∑ k ∈ range (n + 1), h ((k : ℝ) / n) * ((k : ℝ) / n - x) ^ 2 * bp n k x| ≤
      (ε / 2) * (x * (1 - x)) + (M / δ ^ 2) / (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (hsum_abs.trans hsum_eval) hnR_pos.le
    refine h1.trans_eq ?_
    field_simp
  have hx_le : x * (1 - x) ≤ 1 := by
    rcases hx with ⟨hx0, hx1⟩
    nlinarith
  have hfirst : (ε / 2) * (x * (1 - x)) ≤ ε / 2 := by nlinarith
  have hsecond : (M / δ ^ 2) / (n : ℝ) < ε / 2 := by
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left N 1) hn)
    have hlt : (M / δ ^ 2) / (ε / 2) < (n : ℝ) := lt_of_lt_of_le hN hNn
    rw [div_lt_iff₀ hnR_pos]
    have hlt2 := (div_lt_iff₀ (half_pos hε)).mp hlt
    linarith
  linarith

end VoronovskajaBernsteinProof

namespace VoronovskajaTypeFormula

open Topology Filter Real unitInterval

public theorem voronovskaja_theorem.bernstein_operators
    (f : ℝ → ℝ) (x : ℝ) (hx : x ∈ I)
    (hf : ContDiffOn ℝ 2 f I) :
    let f'' : ℝ := iteratedDerivWithin 2 f I x
    Tendsto (fun (n : ℕ) => (n : ℝ) * (bezierBernstein n 1 f x - f x))
    atTop
    (𝓝 ((1 / 2) * x * (1 - x) * f'')) :=
  VoronovskajaBernsteinProof.voronovskaja_bernstein f x hx hf

end VoronovskajaTypeFormula
