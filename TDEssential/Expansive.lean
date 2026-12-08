import TDEssential.Maps

/-!
# Expansivity of the monoid `{q^n : n ≥ 0}` with constant `1/2`

Four cases for distinct points `x, y` (as in the source note):
1. both on the circle: the distance grows by a factor `≥ 3/2` under squaring while it is `≤ 1/2`;
2. in rings of different levels `k < l`: `q^k` sends the first to `0` and the second to a ring of
   radius `≥ 3/4`;
3. in a ring and on the circle: `q^k` sends the ring point to `0` and the circle point to the circle;
4. in the same ring: some `q^n` makes the two points antipodal at radius `≥ 3/4`.
-/

namespace TDEssential

open Complex Metric Filter Topology

noncomputable section

lemma rad_zero : rad 0 = 0 := rfl

lemma iterate_q_circ (n : ℕ) (z : Circle) : q^[n] (.circ z) = .circ (z ^ (2 ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    show Pt.circ ((z ^ 2 ^ n) ^ 2) = _
    rw [← pow_mul, pow_succ]

lemma iterate_q_ring (n : ℕ) : ∀ (k : ℕ) (ω : Root k), n ≤ k →
    ∃ (l : ℕ) (β : Root l), l + n = k ∧ rc β = rc ω ^ (2 ^ n) ∧ q^[n] (.ring k ω) = .ring l β := by
  induction n with
  | zero => intro k ω _; exact ⟨k, ω, rfl, by simp, rfl⟩
  | succ n ih =>
    intro k ω hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨l, β, hl, hβ, he⟩ := ih j (rsq ω) (by omega)
    refine ⟨l, β, by omega, ?_, ?_⟩
    · rw [hβ, rc_rsq, ← pow_mul, pow_succ']
    · rw [Function.iterate_succ_apply]
      exact he

lemma dist_ring_zero (β : Root 0) (y : Pt) : dist (Pt.ring 0 β) y = ‖emb y‖ := by
  rw [dist_eq, emb_ring, rad_zero, Complex.ofReal_zero, zero_mul, dist_eq_norm, zero_sub, norm_neg]

/-- Case 1: two distinct points of the circle. -/
lemma circle_sep (a b : ℂ) (ha : ‖a‖ = 1) (hab : a ≠ b) :
    ∃ n : ℕ, 1 / 2 < ‖a ^ (2 ^ n) - b ^ (2 ^ n)‖ := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  set d : ℕ → ℝ := fun n => ‖a ^ (2 ^ n) - b ^ (2 ^ n)‖ with hd
  have hd0 : 0 < d 0 := by simpa [hd, sub_eq_zero] using hab
  have step : ∀ n, (3 / 2) * d n ≤ d (n + 1) := by
    intro n
    set A := a ^ (2 ^ n)
    set B := b ^ (2 ^ n)
    have hA : ‖A‖ = 1 := by simp [A, norm_pow, ha]
    have hsum : 3 / 2 ≤ ‖A + B‖ := by
      have h1 : A + B = 2 * A - (A - B) := by ring
      have h2 : ‖2 * A‖ ≤ ‖A + B‖ + ‖A - B‖ := by
        calc ‖2 * A‖ = ‖(A + B) + (A - B)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      have h3 : ‖(2 : ℂ) * A‖ = 2 := by rw [norm_mul, hA]; norm_num
      have h4 : ‖A - B‖ ≤ 1 / 2 := hcon n
      linarith
    have : d (n + 1) = d n * ‖A + B‖ := by
      simp only [hd, A, B]
      rw [← norm_mul, pow_succ, pow_mul, pow_mul]
      ring_nf
    rw [this]
    have : 0 ≤ d n := norm_nonneg _
    nlinarith
  have grow : ∀ n, (3 / 2 : ℝ) ^ n * d 0 ≤ d n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc (3 / 2 : ℝ) ^ (n + 1) * d 0 = (3 / 2) * ((3 / 2) ^ n * d 0) := by ring
        _ ≤ (3 / 2) * d n := by nlinarith
        _ ≤ d (n + 1) := step n
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / 2 / d 0) (by norm_num : (1 : ℝ) < 3 / 2)
  have h1 := grow n
  have h2 : d n ≤ 1 / 2 := hcon n
  have h3 : 1 / 2 < (3 / 2 : ℝ) ^ n * d 0 := by
    rwa [div_lt_iff₀ hd0] at hn
  linarith

/-- After `k` steps a point of ring `k` is at `0`. -/
lemma iterate_q_ring_self (k : ℕ) (ω : Root k) : ∃ β : Root 0, q^[k] (.ring k ω) = .ring 0 β := by
  obtain ⟨l, β, hl, -, he⟩ := iterate_q_ring k k ω le_rfl
  obtain rfl : l = 0 := by omega
  exact ⟨β, he⟩

/-- Case 3: a ring point and a circle point. -/
lemma ring_circ_sep (k : ℕ) (ω : Root k) (z : Circle) :
    ∃ n : ℕ, 1 / 2 < dist (q^[n] (.ring k ω)) (q^[n] (.circ z)) := by
  obtain ⟨β, hβ⟩ := iterate_q_ring_self k ω
  refine ⟨k, ?_⟩
  rw [hβ, dist_ring_zero, iterate_q_circ, emb_circ, Circle.norm_coe]
  norm_num

/-- Case 2: ring points at levels `k < l`. -/
lemma ring_lt_sep (k l : ℕ) (hkl : k < l) (ω : Root k) (ω' : Root l) :
    ∃ n : ℕ, 1 / 2 < dist (q^[n] (.ring k ω)) (q^[n] (.ring l ω')) := by
  obtain ⟨β, hβ⟩ := iterate_q_ring_self k ω
  obtain ⟨l', β', hl', -, he⟩ := iterate_q_ring k l ω' hkl.le
  refine ⟨k, ?_⟩
  rw [hβ, dist_ring_zero, he, norm_emb_ring]
  have := rad_ge l' (by omega)
  linarith

/-- Case 4: two distinct points of the same ring. -/
lemma same_ring_sep (k : ℕ) (ω ω' : Root k) (hne : ω ≠ ω') :
    ∃ n : ℕ, 1 / 2 < dist (q^[n] (.ring k ω)) (q^[n] (.ring k ω')) := by
  set a := rc ω
  set b := rc ω'
  have hab : a ≠ b := fun h => hne (rc_injective h)
  have hP : ∃ m, a ^ (2 ^ m) = b ^ (2 ^ m) := ⟨k, by rw [rc_pow, rc_pow]⟩
  classical
  set m := Nat.find hP with hm
  have hmk : m ≤ k := Nat.find_min' hP (by rw [rc_pow, rc_pow])
  have hm0 : m ≠ 0 := by
    intro h0
    have := Nat.find_spec hP
    rw [← hm, h0] at this
    simp at this
    exact hab this
  obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hPn1 : a ^ (2 ^ (n + 1)) = b ^ (2 ^ (n + 1)) := by
    rw [← hn]; exact Nat.find_spec hP
  have hPn : a ^ (2 ^ n) ≠ b ^ (2 ^ n) := Nat.find_min hP (by omega)
  obtain ⟨l1, β1, hl1, hβ1, he1⟩ := iterate_q_ring n k ω (by omega)
  obtain ⟨l2, β2, hl2, hβ2, he2⟩ := iterate_q_ring n k ω' (by omega)
  have hl : l2 = l1 := by omega
  subst hl
  refine ⟨n, ?_⟩
  rw [he1, he2, dist_eq, emb_ring, emb_ring, dist_eq_norm, ← mul_sub, hβ1, hβ2]
  set x := a ^ (2 ^ n)
  set y := b ^ (2 ^ n)
  have hx : ‖x‖ = 1 := by simp [x, a, norm_pow, norm_rc]
  have hsq : x ^ 2 = y ^ 2 := by
    simp only [x, y, ← pow_mul, ← pow_succ]; exact hPn1
  have hxy : x = -y := by
    have : (x - y) * (x + y) = 0 := by ring_nf; rw [hsq]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hPn
    · exact eq_neg_of_add_eq_zero_left h
  have hnorm : ‖x - y‖ = 2 := by
    rw [show x - y = 2 * x by rw [hxy]; ring, norm_mul, hx]; norm_num
  rw [norm_mul, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rad_nonneg _)]
  have := rad_ge l2 (by omega)
  linarith

lemma q_sep (x y : Pt) (hxy : x ≠ y) : ∃ n : ℕ, 1 / 2 < dist (q^[n] x) (q^[n] y) := by
  cases x with
  | ring k ω =>
    cases y with
    | ring l ω' =>
      rcases lt_trichotomy k l with h | rfl | h
      · exact ring_lt_sep k l h ω ω'
      · exact same_ring_sep k ω ω' (fun h => hxy (h ▸ rfl))
      · obtain ⟨n, hn⟩ := ring_lt_sep l k h ω' ω
        exact ⟨n, by rwa [dist_comm]⟩
    | circ z => exact ring_circ_sep k ω z
  | circ z =>
    cases y with
    | ring l ω' =>
      obtain ⟨n, hn⟩ := ring_circ_sep l ω' z
      exact ⟨n, by rwa [dist_comm]⟩
    | circ w =>
      have hzw : (z : ℂ) ≠ w := fun h => hxy (by rw [Circle.coe_injective h])
      obtain ⟨n, hn⟩ := circle_sep z w (Circle.norm_coe z) hzw
      refine ⟨n, ?_⟩
      rw [iterate_q_circ, iterate_q_circ, dist_eq, emb_circ, emb_circ, Circle.coe_pow,
        Circle.coe_pow, dist_eq_norm]
      exact hn

/-- The monoid `{q^n : n ≥ 0}` acts expansively, with constant `1/2`. -/
theorem expansive : IsExpansive (fun (n : Multiplicative ℕ) (x : Pt) => q^[n.toAdd] x) := by
  refine ⟨1 / 2, by norm_num, fun x y hxy => ?_⟩
  obtain ⟨n, hn⟩ := q_sep x y hxy
  exact ⟨Multiplicative.ofAdd n, hn⟩

end

end TDEssential
