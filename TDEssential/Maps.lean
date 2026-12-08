import TDEssential.Space

/-!
# The maps: the rotation `T` (as an action of `ℤ`) and the angle-doubling map `q`

`T` rotates ring `k` by one step, i.e. multiplies its points by `ζ k = exp(2πi / 2^k)`, and fixes the
circle. The integer `n` acts by `T^n`. The map `q` squares (doubles angles) and moves ring `k + 1` to
ring `k`; it sends ring `0` (the point `0`) to itself and squares points of the circle.
-/

namespace TDEssential

open Complex Metric Filter Topology Real

noncomputable section

/-- The rotation step of ring `k`: `exp(2πi / 2^k)`, a primitive `2^k`-th root of unity. -/
def ζ (k : ℕ) : Root k :=
  rootsOfUnity.mkOfPowEq (exp (2 * π * I / ((2 ^ k : ℕ) : ℂ)))
    (Complex.isPrimitiveRoot_exp (2 ^ k) (pow_ne_zero _ two_ne_zero)).pow_eq_one

lemma rc_ζ (k : ℕ) : rc (ζ k) = exp (2 * π * I / ((2 ^ k : ℕ) : ℂ)) := rfl

lemma isPrimitiveRoot_ζ (k : ℕ) : IsPrimitiveRoot (rc (ζ k)) (2 ^ k) :=
  Complex.isPrimitiveRoot_exp (2 ^ k) (pow_ne_zero _ two_ne_zero)

lemma rc_ζ_succ_sq (k : ℕ) : rc (ζ (k + 1)) ^ 2 = rc (ζ k) := by
  rw [rc_ζ, rc_ζ, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  field_simp
  ring

lemma tendsto_ζ : Tendsto (fun k => rc (ζ k)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun k : ℕ => 2 * π * I / ((2 ^ k : ℕ) : ℂ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      simpa [Function.comp_def] using this
    have h2 := h1.const_mul (2 * π * I)
    rw [mul_zero] at h2
    refine h2.congr fun k => ?_
    push_cast
    field_simp
    rw [← mul_pow]
    norm_num
  have :=(Complex.continuous_exp.tendsto 0).comp h0
  simpa [rc_ζ, Function.comp_def] using this

/-! ### The action of `ℤ` (powers of `T`) -/

/-- `T^n`: rotate ring `k` by `n` steps, fix the circle. -/
def rot (n : ℤ) : Pt → Pt
  | .ring k ω => .ring k (ζ k ^ n * ω)
  | .circ z => .circ z

instance : MulAction (Multiplicative ℤ) Pt where
  smul g x := rot g.toAdd x
  one_smul x := by
    show rot (Multiplicative.toAdd 1) x = x
    cases x <;> simp [rot]
  mul_smul a b x := by
    show rot (Multiplicative.toAdd (a * b)) x = rot a.toAdd (rot b.toAdd x)
    cases x <;> simp [rot, zpow_add, mul_assoc]

lemma smul_ring (g : Multiplicative ℤ) (k : ℕ) (ω : Root k) :
    g • Pt.ring k ω = .ring k (ζ k ^ g.toAdd * ω) := rfl

lemma smul_circ (g : Multiplicative ℤ) (z : Circle) : g • Pt.circ z = .circ z := rfl

/-- A map that multiplies ring `k` by `c k` and fixes the circle is continuous, provided `c k → 1`. -/
lemma continuous_of_ringwise (F : Pt → Pt) (c : ∀ k, Root k)
    (hc : Tendsto (fun k => rc (c k)) atTop (𝓝 1))
    (hring : ∀ k ω, F (.ring k ω) = .ring k (c k * ω)) (hcirc : ∀ z, F (.circ z) = .circ z) :
    Continuous F := by
  refine Metric.continuous_iff.2 fun b ε hε => ?_
  cases b with
  | ring k ω =>
    obtain ⟨δ, hδ, h⟩ := isolated_ring k ω
    exact ⟨δ, hδ, fun a ha => by rw [h a ha, dist_self]; exact hε⟩
  | circ z =>
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hc (ε / 2) (by positivity)
    obtain ⟨δ₁, hδ₁, hlev⟩ := level_large_of_near_circle K
    refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (by positivity), fun a ha => ?_⟩
    have ha1 : dist a (.circ z) < δ₁ := lt_of_lt_of_le ha (min_le_left _ _)
    have ha2 : dist a (.circ z) < ε / 2 := lt_of_lt_of_le ha (min_le_right _ _)
    rw [hcirc]
    cases a with
    | circ w => rw [hcirc]; linarith
    | ring l ω' =>
      have hl : K < l := hlev z l ω' ha1
      have hcl := hK l hl.le
      rw [hring]
      have hstep : dist (Pt.ring l (c l * ω')) (Pt.ring l ω') ≤ dist (rc (c l)) 1 := by
        rw [dist_eq, emb_ring, emb_ring, rc_mul, dist_eq_norm, dist_eq_norm]
        have : (rad l : ℂ) * (rc (c l) * rc ω') - rad l * rc ω' =
            (rad l : ℂ) * rc ω' * (rc (c l) - 1) := by ring
        rw [this, norm_mul, norm_mul, norm_rc, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (rad_nonneg l), mul_one]
        exact mul_le_of_le_one_left (norm_nonneg _) (rad_lt_one l).le
      calc dist (Pt.ring l (c l * ω')) (Pt.circ z)
          ≤ dist (Pt.ring l (c l * ω')) (Pt.ring l ω') + dist (Pt.ring l ω') (Pt.circ z) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hstep.trans hcl.le) ha2
        _ = ε := by ring

lemma continuous_smul_pt (g : Multiplicative ℤ) : Continuous fun x : Pt => g • x := by
  refine continuous_of_ringwise _ (fun k => ζ k ^ g.toAdd) ?_ (fun k ω => rfl) (fun z => rfl)
  have := tendsto_ζ.zpow₀ g.toAdd (Or.inl one_ne_zero)
  simpa [rc_zpow] using this

/-! ### Faithfulness and finite orbits -/

lemma faithful : FaithfulSMul (Multiplicative ℤ) Pt := by
  refine ⟨fun {g₁ g₂} h => ?_⟩
  set d : ℤ := g₁.toAdd - g₂.toAdd
  set k := d.natAbs
  have h1 := h (Pt.ring k 1)
  rw [smul_ring, smul_ring] at h1
  injection h1 with _ h1
  have h2 : rc (ζ k) ^ g₁.toAdd = rc (ζ k) ^ g₂.toAdd := by
    have := congrArg rc h1
    simpa [rc_mul, rc_zpow, rc_one] using this
  have hne : rc (ζ k) ≠ 0 := by
    intro h0; have := norm_rc (ζ k); rw [h0, norm_zero] at this; exact zero_ne_one this
  have h3 : rc (ζ k) ^ d = 1 := by
    rw [zpow_sub₀ hne, h2, div_self (zpow_ne_zero _ hne)]
  have hdvd := ((isPrimitiveRoot_ζ k).zpow_eq_one_iff_dvd d).1 h3
  have hd : d = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by
    push_cast
    rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self)
  have : g₁.toAdd = g₂.toAdd := by omega
  exact Multiplicative.toAdd.injective this

lemma pointwisePeriodic : IsPointwisePeriodic (Multiplicative ℤ) Pt := by
  intro x
  cases x with
  | ring k ω =>
    refine (Set.finite_range fun β : Root k => Pt.ring k β).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨_, (smul_ring g k ω).symm⟩
  | circ z =>
    refine (Set.finite_singleton (Pt.circ z)).subset ?_
    rintro _ ⟨g, rfl⟩
    exact smul_circ g z

/-! ### The angle-doubling map `q` -/

/-- `q`: square, moving ring `k + 1` to ring `k`; ring `0` is fixed; square on the circle. -/
def q : Pt → Pt
  | .ring 0 _ => .ring 0 1
  | .ring (k + 1) ω => .ring k (rsq ω)
  | .circ z => .circ (z ^ 2)

lemma q_commute (g : Multiplicative ℤ) (x : Pt) : q (g • x) = g • q x := by
  cases x with
  | ring k ω =>
    cases k with
    | zero =>
      rw [smul_ring]
      show Pt.ring 0 1 = g • Pt.ring 0 1
      rw [smul_ring, root_zero_eq (ζ 0 ^ g.toAdd * 1) 1]
    | succ k =>
      rw [smul_ring]
      show Pt.ring k (rsq (ζ (k + 1) ^ g.toAdd * ω)) = g • Pt.ring k (rsq ω)
      rw [smul_ring]
      congr 1
      apply rc_injective
      rw [rc_rsq, rc_mul, rc_mul, rc_zpow, rc_zpow, rc_rsq, mul_pow, ← rc_ζ_succ_sq k]
      congr 1
      simp only [← zpow_natCast, ← zpow_mul]
      ring_nf
  | circ z => rfl

lemma continuous_q : Continuous q := by
  refine Metric.continuous_iff.2 fun b ε hε => ?_
  cases b with
  | ring k ω =>
    obtain ⟨δ, hδ, h⟩ := isolated_ring k ω
    exact ⟨δ, hδ, fun a ha => by rw [h a ha, dist_self]; exact hε⟩
  | circ z =>
    refine ⟨min (1 / 8) (ε / 7), lt_min (by norm_num) (by positivity), fun a ha => ?_⟩
    have hδ1 : dist a (.circ z) < 1 / 8 := lt_of_lt_of_le ha (min_le_left _ _)
    have hδ2 : dist a (.circ z) < ε / 7 := lt_of_lt_of_le ha (min_le_right _ _)
    set δ := dist a (.circ z) with hδdef
    have hz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    show dist (emb (q a)) (emb (q (.circ z))) < ε
    have hqz : emb (q (.circ z)) = (z : ℂ) ^ 2 := by simp [q]
    rw [hqz]
    -- `‖a² - b²‖ ≤ 2 ‖a - b‖` on the closed unit disc
    have sq_bound : ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u ^ 2 - v ^ 2‖ ≤ 2 * ‖u - v‖ := by
      intro u v hu hv
      have : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
      rw [this, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)
    cases a with
    | circ w =>
      have hw : emb (q (.circ w)) = (w : ℂ) ^ 2 := by simp [q]
      rw [hw, dist_eq_norm]
      have : ‖(w : ℂ) - z‖ = δ := by rw [hδdef, dist_eq, dist_eq_norm]; rfl
      have := sq_bound w z (by simp) (by simp)
      linarith
    | ring k ω =>
      have hdist : ‖(rad k : ℂ) * rc ω - z‖ = δ := by rw [hδdef, dist_eq, dist_eq_norm]; rfl
      -- the point is close to the circle, so its radius is close to `1`
      have hrad : 1 - δ ≤ rad k := by
        have : ‖(z : ℂ)‖ ≤ ‖(rad k : ℂ) * rc ω‖ + ‖(rad k : ℂ) * rc ω - z‖ := by
          calc ‖(z : ℂ)‖ = ‖(rad k : ℂ) * rc ω - ((rad k : ℂ) * rc ω - z)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        rw [← emb_ring, norm_emb_ring, emb_ring, hdist, hz] at this
        linarith
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := by
        refine ⟨k - 2, ?_⟩
        by_contra hk
        have hk2 : k ≤ 1 := by omega
        have := rad_mono hk2
        have h1 : rad 1 = 3 / 4 := by norm_num [rad]
        linarith
      have hq : emb (q (.ring (j + 2) ω)) = (rad (j + 1) : ℂ) * rc ω ^ 2 := by
        show emb (Pt.ring (j + 1) (rsq ω)) = _
        rw [emb_ring, rc_rsq]
      rw [hq, dist_eq_norm]
      have hhalf := one_sub_rad_eq (j + 1) (by omega)
      have hr1 := rad_lt_one (j + 1)
      have hr2 := rad_lt_one (j + 2)
      -- `‖ω - z‖ ≤ (1 - rad k) + δ`
      have hωz : ‖rc ω - z‖ ≤ (1 - rad (j + 2)) + δ := by
        calc ‖rc ω - z‖ = ‖(rc ω - (rad (j + 2) : ℂ) * rc ω) + ((rad (j + 2) : ℂ) * rc ω - z)‖ := by
              ring_nf
          _ ≤ ‖rc ω - (rad (j + 2) : ℂ) * rc ω‖ + ‖(rad (j + 2) : ℂ) * rc ω - z‖ := norm_add_le _ _
          _ = (1 - rad (j + 2)) + δ := by
              rw [hdist]
              congr 1
              have : rc ω - (rad (j + 2) : ℂ) * rc ω = ((1 - rad (j + 2) : ℝ) : ℂ) * rc ω := by
                push_cast; ring
              rw [this, norm_mul, norm_rc, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (by linarith)]
      have hpart1 : ‖(rad (j + 1) : ℂ) * rc ω ^ 2 - rc ω ^ 2‖ = 1 - rad (j + 1) := by
        have : (rad (j + 1) : ℂ) * rc ω ^ 2 - rc ω ^ 2 = ((rad (j + 1) - 1 : ℝ) : ℂ) * rc ω ^ 2 := by
          push_cast; ring
        rw [this, norm_mul, norm_pow, norm_rc, one_pow, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        ring
      have hpart2 := sq_bound (rc ω) z (by rw [norm_rc]) (by rw [hz])
      calc ‖(rad (j + 1) : ℂ) * rc ω ^ 2 - (z : ℂ) ^ 2‖
          = ‖((rad (j + 1) : ℂ) * rc ω ^ 2 - rc ω ^ 2) + (rc ω ^ 2 - (z : ℂ) ^ 2)‖ := by ring_nf
        _ ≤ ‖(rad (j + 1) : ℂ) * rc ω ^ 2 - rc ω ^ 2‖ + ‖rc ω ^ 2 - (z : ℂ) ^ 2‖ := norm_add_le _ _
        _ < ε := by
          rw [hpart1]
          have : 0 ≤ δ := dist_nonneg
          nlinarith

end

end TDEssential
