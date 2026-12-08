import TDEssential.Statement

/-!
# The space: the unit circle together with rings of `2^k` points

Ring `k` consists of the `2^k`-th roots of unity scaled to radius `rad k`, where `rad 0 = 0` and
`rad k = 1 - 2^{-(k+1)}` for `k ≥ 1`. So ring `0` is the single point `0`, and ring `k ≥ 1` lies at
radius at least `3/4`. The space `Pt` is the disjoint union of the rings and the unit circle, with the
metric pulled back from `ℂ` along the obvious embedding `emb`.
-/

namespace TDEssential

open Complex Metric Filter Topology

noncomputable section

/-- Radii of the rings: `rad 0 = 0`, `rad (k+1) = 1 - (1/2)^(k+2)`. -/
def rad : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 - (1 / 2 : ℝ) ^ (k + 2)

lemma rad_succ (k : ℕ) : rad (k + 1) = 1 - (1 / 2 : ℝ) ^ (k + 2) := rfl

lemma rad_nonneg (k : ℕ) : 0 ≤ rad k := by
  cases k with
  | zero => simp [rad]
  | succ k =>
    rw [rad_succ]
    have : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

lemma rad_lt_one (k : ℕ) : rad k < 1 := by
  cases k with
  | zero => simp [rad]
  | succ k =>
    rw [rad_succ]
    have : 0 < (1 / 2 : ℝ) ^ (k + 2) := by positivity
    linarith

lemma rad_ge (k : ℕ) (hk : 1 ≤ k) : 3 / 4 ≤ rad k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [rad_succ]
  have : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  norm_num at this ⊢
  linarith

lemma rad_mono {k l : ℕ} (h : k ≤ l) : rad k ≤ rad l := by
  cases k with
  | zero => simpa [rad] using rad_nonneg l
  | succ k =>
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    rw [rad_succ, rad_succ]
    have : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2) ^ (k + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith

lemma rad_strictMono : StrictMono rad := by
  intro k l h
  cases k with
  | zero =>
    have := rad_ge l (by omega)
    show (0 : ℝ) < rad l
    linarith
  | succ k =>
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    rw [rad_succ, rad_succ]
    have : (1 / 2 : ℝ) ^ (j + 2) < (1 / 2) ^ (k + 2) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith

/-- Halving the distance to the circle: `1 - rad k = 2 (1 - rad (k+1))` for `k ≥ 1`. -/
lemma one_sub_rad_eq (k : ℕ) (hk : 1 ≤ k) : 1 - rad k = 2 * (1 - rad (k + 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [rad_succ, rad_succ]
  ring

/-- If `rad k > rad K` then `k > K`. -/
lemma lt_of_rad_lt {K k : ℕ} (h : rad K < rad k) : K < k := by
  by_contra h'
  exact absurd (rad_mono (not_lt.1 h')) (not_le.2 h)

/-- The radii accumulate at `1`. -/
lemma exists_rad_gt {x : ℝ} (hx : x < 1) : ∃ N, x < rad N := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hx) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n + 1, ?_⟩
  rw [rad_succ]
  have : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

/-! ### Roots of unity -/

/-- The `2^k`-th roots of unity in `ℂ`. -/
abbrev Root (k : ℕ) := rootsOfUnity (2 ^ k) ℂ

/-- The complex number underlying a root of unity. -/
def rc {k : ℕ} (ω : Root k) : ℂ := ((ω : ℂˣ) : ℂ)

lemma rc_pow {k : ℕ} (ω : Root k) : rc ω ^ (2 ^ k) = 1 := by
  have h := (_root_.mem_rootsOfUnity _ _).1 ω.2
  have := congrArg Units.val h
  simpa [rc] using this

lemma norm_rc {k : ℕ} (ω : Root k) : ‖rc ω‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (rc_pow ω) (pow_ne_zero _ two_ne_zero)

lemma rc_injective {k : ℕ} : Function.Injective (rc (k := k)) := by
  intro a b h
  exact Subtype.ext (Units.ext h)

lemma rc_mul {k : ℕ} (a b : Root k) : rc (a * b) = rc a * rc b := rfl

lemma rc_one {k : ℕ} : rc (1 : Root k) = 1 := rfl

lemma rc_zpow {k : ℕ} (a : Root k) (n : ℤ) : rc (a ^ n) = rc a ^ n := by
  simp [rc]

lemma rc_zero (ω : Root 0) : rc ω = 1 := by
  simpa using rc_pow ω

lemma root_zero_eq (ω ω' : Root 0) : ω = ω' :=
  rc_injective (by rw [rc_zero, rc_zero])

/-- Squaring sends `2^(k+1)`-th roots of unity to `2^k`-th roots of unity. -/
def rsq {k : ℕ} (ω : Root (k + 1)) : Root k :=
  ⟨(ω : ℂˣ) ^ 2, by
    rw [_root_.mem_rootsOfUnity, ← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by ring]
    exact (_root_.mem_rootsOfUnity _ _).1 ω.2⟩

lemma rc_rsq {k : ℕ} (ω : Root (k + 1)) : rc (rsq ω) = rc ω ^ 2 := by
  simp [rsq, rc]

/-! ### The points -/

/-- A point of the space: a point `ω` of ring `k`, or a point `z` of the unit circle. -/
inductive Pt
  | ring (k : ℕ) (ω : Root k)
  | circ (z : Circle)

/-- The embedding of the space into the complex plane. -/
def emb : Pt → ℂ
  | .ring k ω => (rad k : ℂ) * rc ω
  | .circ z => (z : ℂ)

@[simp] lemma emb_ring (k : ℕ) (ω : Root k) : emb (.ring k ω) = (rad k : ℂ) * rc ω := rfl
@[simp] lemma emb_circ (z : Circle) : emb (.circ z) = (z : ℂ) := rfl

lemma norm_emb_ring (k : ℕ) (ω : Root k) : ‖emb (.ring k ω)‖ = rad k := by
  rw [emb_ring, norm_mul, norm_rc, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (rad_nonneg k)]

lemma norm_emb_le (x : Pt) : ‖emb x‖ ≤ 1 := by
  cases x with
  | ring k ω => rw [norm_emb_ring]; exact (rad_lt_one k).le
  | circ z => simp

lemma emb_injective : Function.Injective emb := by
  intro x y h
  cases x with
  | ring k ω =>
    cases y with
    | ring l ω' =>
      have hn := congrArg norm h
      rw [norm_emb_ring, norm_emb_ring] at hn
      obtain rfl : k = l := rad_strictMono.injective hn
      cases k with
      | zero => rw [root_zero_eq ω ω']
      | succ k =>
        have hr : (rad (k + 1) : ℂ) ≠ 0 := by
          have := rad_ge (k + 1) (by omega)
          exact_mod_cast (show rad (k + 1) ≠ 0 by linarith)
        rw [emb_ring, emb_ring] at h
        rw [rc_injective (mul_left_cancel₀ hr h)]
    | circ z =>
      have hn := congrArg norm h
      rw [norm_emb_ring, emb_circ, Circle.norm_coe] at hn
      exact absurd hn (rad_lt_one k).ne
  | circ z =>
    cases y with
    | ring l ω' =>
      have hn := congrArg norm h
      rw [norm_emb_ring, emb_circ, Circle.norm_coe] at hn
      exact absurd hn.symm (rad_lt_one l).ne
    | circ z' => rw [Circle.coe_injective h]

/-- The metric on `Pt` is the one induced from `ℂ`. -/
instance : MetricSpace Pt := MetricSpace.induced emb emb_injective inferInstance

lemma dist_eq (x y : Pt) : dist x y = dist (emb x) (emb y) := rfl

lemma emb_isometry : Isometry emb := Isometry.of_dist_eq fun _ _ => rfl

lemma emb_isInducing : IsInducing emb := emb_isometry.isEmbedding.isInducing

/-- Every point of the plane inside the open unit disc has a neighbourhood containing no point of
the space other than (possibly) itself. -/
lemma isolated {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ δ > 0, ∀ x : Pt, dist (emb x) z < δ → emb x = z := by
  obtain ⟨N, hN⟩ := exists_rad_gt hz
  set F : Set ℂ := ⋃ k ∈ Finset.range N, Set.range fun ω : Root k => emb (.ring k ω) with hF
  have hFfin : F.Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => Set.finite_range _
  set C : Set ℂ := (F \ {z}) ∪ {w | rad N ≤ ‖w‖}
  have hC : IsClosed C :=
    (hFfin.sdiff).isClosed.union (isClosed_le continuous_const continuous_norm)
  have hzC : z ∉ C := by
    rintro (⟨_, hz'⟩ | hz')
    · exact hz' rfl
    · exact absurd (lt_of_lt_of_le hN hz') (lt_irrefl _)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hC.isOpen_compl z hzC
  refine ⟨δ, hδ, fun x hx => ?_⟩
  by_contra hne
  apply hball (mem_ball.2 hx)
  cases x with
  | ring k ω =>
    by_cases hk : k < N
    · left
      refine ⟨?_, hne⟩
      exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hk)) ⟨ω, rfl⟩
    · right
      show rad N ≤ ‖emb (.ring k ω)‖
      rw [norm_emb_ring]
      exact rad_mono (not_lt.1 hk)
  | circ w =>
    right
    show rad N ≤ ‖emb (.circ w)‖
    rw [emb_circ, Circle.norm_coe]
    exact (rad_lt_one N).le

/-- Ring points are isolated in the space. -/
lemma isolated_ring (k : ℕ) (ω : Root k) :
    ∃ δ > 0, ∀ x : Pt, dist x (.ring k ω) < δ → x = .ring k ω := by
  have hz : ‖emb (.ring k ω)‖ < 1 := by rw [norm_emb_ring]; exact rad_lt_one k
  obtain ⟨δ, hδ, h⟩ := isolated hz
  exact ⟨δ, hδ, fun x hx => emb_injective (h x hx)⟩

/-- A point of the space close to the circle lies in a ring of large index (or on the circle). -/
lemma level_large_of_near_circle (K : ℕ) :
    ∃ δ > 0, ∀ (z : Circle) (k : ℕ) (ω : Root k), dist (emb (.ring k ω)) (z : ℂ) < δ → K < k := by
  refine ⟨1 - rad K, sub_pos.2 (rad_lt_one K), fun z k ω h => lt_of_rad_lt ?_⟩
  have h1 : ‖(z : ℂ)‖ ≤ ‖emb (.ring k ω)‖ + dist (emb (.ring k ω)) (z : ℂ) := by
    rw [dist_eq_norm]
    calc ‖(z : ℂ)‖ = ‖emb (.ring k ω) - (emb (.ring k ω) - z)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  rw [Circle.norm_coe, norm_emb_ring] at h1
  linarith

lemma range_emb_closed : IsClosed (Set.range emb) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have hz1 : ‖z‖ ≤ 1 := by
    have : closure (Set.range emb) ⊆ closedBall 0 1 :=
      closure_minimal (by rintro _ ⟨x, rfl⟩; simpa using norm_emb_le x) isClosed_closedBall
    simpa using this hz
  rcases hz1.lt_or_eq with hlt | heq
  · obtain ⟨δ, hδ, h⟩ := isolated hlt
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 hz δ hδ
    rw [dist_comm] at hx
    exact ⟨x, h x hx⟩
  · let w : Circle := ⟨z, mem_sphere_zero_iff_norm.2 heq⟩
    exact ⟨.circ w, rfl⟩

instance : CompactSpace Pt := by
  refine ⟨?_⟩
  rw [emb_isInducing.isCompact_iff, Set.image_univ]
  exact Metric.isCompact_of_isClosed_isBounded range_emb_closed
    (isBounded_closedBall (x := (0 : ℂ)) (r := 1) |>.subset (by
      rintro _ ⟨x, rfl⟩; simpa using norm_emb_le x))

/-- The space is not totally disconnected: it contains the whole unit circle. -/
lemma not_totallyDisconnected : ¬ TotallyDisconnectedSpace Pt := by
  intro h
  have hS : IsPreconnected (Set.range Pt.circ) := by
    rw [← emb_isInducing.isPreconnected_image]
    have : emb '' Set.range Pt.circ = sphere (0 : ℂ) 1 := by
      ext w
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; simp
      · intro hw
        exact ⟨.circ ⟨w, hw⟩, ⟨_, rfl⟩, rfl⟩
    rw [this]
    exact (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one).2
  have hsub := h.isTotallyDisconnected_univ _ (Set.subset_univ _) hS
  have : Pt.circ 1 = Pt.circ (-1) := hsub ⟨1, rfl⟩ ⟨-1, rfl⟩
  have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := by
    have := congrArg emb this
    simpa using this
  norm_num at h2

end

end TDEssential
