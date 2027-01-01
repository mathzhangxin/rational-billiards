/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.E4_TorusCover
import RationalBilliards.Strata.E3_PoincareDuality
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Every surface, 5: the tiling by unit squares

`F : S₀ → ℂ/ℤ[i]` is the map to the torus of a structure `a` with Gaussian integral relative
periods. The squares are the points over the centre `(1 + i)/2`; `J i` is the lift of `Dm` with this
centre.
* `exists_corner`: the lift has a limit at each corner, a point over `0` (a vertex);
* `Pre.turn`, `Pre.conn`: the squares at a vertex are reached by turning around it, and the squares
  are connected;
* `Tile a 𝓛`: the tiling: squares, vertices, the right and upper neighbours (`SqSys`), the
  coordinates `J i` on the squares, and the number of squares with a given lower left vertex `v`,
  which is `κ_v + 1`;
* **`exists_tile`**.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat20

open Sec13 Sat12Com Sat13 Sat19

set_option linter.unusedSectionVars false

/-! ### Corners -/

/-- (D) the corners of the unit square -/
noncomputable def cp : Bool → Bool → ℂ
  | false, false => 0
  | true, false => 1
  | false, true => Complex.I
  | true, true => 1 + Complex.I

/-- (D) the centre -/
noncomputable def ctr : ℂ := ⟨1 / 2, 1 / 2⟩

lemma ctr_mem : ctr ∈ Dm := by simp [ctr, Dm]

lemma mem_dm {z : ℂ} : z ∈ Dm ↔ |z.re - 1 / 2| + |z.im - 1 / 2| < 1 := Iff.rfl

lemma q_cp (α β : Bool) : q (cp α β) = 0 := by
  cases α <;> cases β
  · exact map_zero q
  · exact q_eq_zero.2 ⟨0, 1, by simp [cp]⟩
  · exact q_eq_zero.2 ⟨1, 0, by simp [cp]⟩
  · exact q_eq_zero.2 ⟨1, 1, by simp [cp]⟩

/-- the segment from a corner to a point of the square is in the square -/
lemma seg_mem (α β : Bool) {z : ℂ} (hz : z ∈ Dm) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    cp α β + (t : ℂ) * (z - cp α β) ∈ Dm := by
  have e : |(cp α β).re - 1 / 2| = 1 / 2 ∧ |(cp α β).im - 1 / 2| = 1 / 2 := by
    cases α <;> cases β <;> norm_num [cp, abs_of_pos, abs_of_neg]
  rw [mem_dm] at hz ⊢
  have e3 : (cp α β + (t : ℂ) * (z - cp α β)).re - 1 / 2 =
      (1 - t) * ((cp α β).re - 1 / 2) + t * (z.re - 1 / 2) := by simp; ring
  have e4 : (cp α β + (t : ℂ) * (z - cp α β)).im - 1 / 2 =
      (1 - t) * ((cp α β).im - 1 / 2) + t * (z.im - 1 / 2) := by simp; ring
  have h3 := abs_add_le ((1 - t) * ((cp α β).re - 1 / 2)) (t * (z.re - 1 / 2))
  have h4 := abs_add_le ((1 - t) * ((cp α β).im - 1 / 2)) (t * (z.im - 1 / 2))
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 h1), abs_of_pos h0] at h3 h4
  rw [e.1] at h3
  rw [e.2] at h4
  rw [e3, e4]
  nlinarith

lemma tendsto_seg (α β : Bool) (z : ℂ) :
    Tendsto (fun t : ℝ => cp α β + (t : ℂ) * (z - cp α β)) (𝓝[>] 0) (𝓝 (cp α β)) := by
  have h1 : Continuous fun t : ℝ => cp α β + (t : ℂ) * (z - cp α β) := by fun_prop
  have := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using this

lemma tendsto_seg' (α β : Bool) {z : ℂ} (hz : z ∈ Dm) :
    Tendsto (fun t : ℝ => cp α β + (t : ℂ) * (z - cp α β)) (𝓝[>] 0) (𝓝[Dm] (cp α β)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_seg α β z, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ⟨h0, h3⟩
    using seg_mem α β hz h0 h3.le

lemma cp_abs (α β : Bool) : |(cp α β).re - 1 / 2| = 1 / 2 ∧ |(cp α β).im - 1 / 2| = 1 / 2 := by
  cases α <;> cases β <;> norm_num [cp, abs_of_pos, abs_of_neg]

/-- the square meets every neighbourhood of a corner -/
instance neBot_cp (α β : Bool) : (𝓝[Dm] (cp α β)).NeBot := (tendsto_seg' α β ctr_mem).neBot

/-- near a corner the offset of a point of the square is in a half plane, and the four half planes
cover -/
lemma exists_cp {ζ : ℂ} (h0 : ζ ≠ 0) (h : ‖ζ‖ < 1 / 2) : ∃ α β, cp α β + ζ ∈ Dm := by
  have h1 := (Complex.abs_re_le_norm ζ).trans_lt h
  have h2 := (Complex.abs_im_le_norm ζ).trans_lt h
  rw [abs_lt] at h1 h2
  have hne : ¬(ζ.re = 0 ∧ ζ.im = 0) := fun h => h0 (Complex.ext h.1 h.2)
  by_cases a : 0 < ζ.re + ζ.im
  · refine ⟨false, false, ?_⟩
    rw [mem_dm]
    simp only [cp, zero_add]
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  by_cases b : 0 < -ζ.re + ζ.im
  · refine ⟨true, false, ?_⟩
    rw [mem_dm]
    simp only [cp, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith
  by_cases c : 0 < ζ.re - ζ.im
  · refine ⟨false, true, ?_⟩
    rw [mem_dm]
    simp only [cp, Complex.add_re, Complex.I_re, Complex.add_im, Complex.I_im, zero_add]
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]; linarith
  refine ⟨true, true, ?_⟩
  rw [mem_dm]
  simp only [cp, Complex.add_re, Complex.one_re, Complex.I_re, Complex.add_im, Complex.one_im,
    Complex.I_im, zero_add, add_zero]
  have d : 0 < -(ζ.re + ζ.im) := by
    refine lt_of_le_of_ne (by linarith) fun h => hne ⟨?_, ?_⟩ <;> linarith
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ} {F : S₀ → T}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- the differences of points of the square -/
lemma dm_sub {z w : ℂ} (hz : z ∈ Dm) (hw : w ∈ Dm) {m n : ℤ} (h : z = w + m + n * Complex.I) :
    z = w ∨ z = w + 1 ∨ w = z + 1 ∨ z = w + Complex.I ∨ w = z + Complex.I := by
  rw [mem_dm] at hz hw
  have h1 : z.re = w.re + m := by rw [h]; simp
  have h2 : z.im = w.im + n := by rw [h]; simp
  have h3 : |(m : ℝ)| + |(n : ℝ)| < 2 := by
    have a1 := abs_sub (z.re - 1 / 2) (w.re - 1 / 2)
    have a2 := abs_sub (z.im - 1 / 2) (w.im - 1 / 2)
    rw [show z.re - 1 / 2 - (w.re - 1 / 2) = m by rw [h1]; ring] at a1
    rw [show z.im - 1 / 2 - (w.im - 1 / 2) = n by rw [h2]; ring] at a2
    linarith
  have h4 : |m| + |n| < 2 := by exact_mod_cast h3
  have h5 : (m = 0 ∧ n = 0) ∨ (m = 1 ∧ n = 0) ∨ (m = -1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨
      (m = 0 ∧ n = -1) := by
    rcases abs_cases m with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases n with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
  rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; simpa using h
  · right; left; simpa using h
  · right; right; left; rw [h]; push_cast; ring
  · right; right; right; left; simpa using h
  · right; right; right; right; rw [h]; push_cast; ring

/-- every point of the torus but `0` has a representative in the closed unit square -/
lemma exists_rep {t : T} (ht : t ≠ 0) :
    ∃ z ∈ Dm, z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1 ∧ q z = t := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective t.1
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective t.2
  have h0 : q ⟨x, y⟩ = t := Prod.ext hx hy
  have h1 : q ⟨Int.fract x, Int.fract y⟩ = t := by
    rw [← h0]
    refine q_eq.2 ⟨-⌊x⌋, -⌊y⌋, Complex.ext ?_ ?_⟩
    · simp [Int.fract, sub_eq_add_neg]
    · simp [Int.fract, sub_eq_add_neg]
  have a1 := Int.fract_nonneg x
  have a2 := (Int.fract_lt_one x).le
  have b1 := Int.fract_nonneg y
  have b2 := (Int.fract_lt_one y).le
  refine ⟨_, ?_, ⟨a1, a2⟩, ⟨b1, b2⟩, h1⟩
  have c1 : |Int.fract x - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have c2 : |Int.fract y - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [mem_dm]
  refine lt_of_le_of_ne (by simpa using by linarith : _ ≤ (1 : ℝ)) fun h => ht ?_
  have d1 : |Int.fract x - 1 / 2| = 1 / 2 := by simp only at h; linarith
  have d2 : |Int.fract y - 1 / 2| = 1 / 2 := by simp only at h; linarith
  have e1 : Int.fract x = 0 := by
    rcases (abs_eq (by norm_num)).1 d1 with h | h
    · linarith [Int.fract_lt_one x]
    · linarith
  have e2 : Int.fract y = 0 := by
    rcases (abs_eq (by norm_num)).1 d2 with h | h
    · linarith [Int.fract_lt_one y]
    · linarith
  rw [← h1, e1, e2]
  exact map_zero q

namespace TorMap

variable (H : TorMap a F) (h𝓛 : IsNatural a 𝓛)

include H h𝓛

/-- every fibre is finite -/
theorem finite_fib (t : T) : (F ⁻¹' {t}).Finite := by
  have hc : IsCompact (F ⁻¹' {t}) := (isClosed_singleton.preimage H.continuous).isCompact
  have h1 : ∀ x ∈ F ⁻¹' {t}, ∃ U ∈ 𝓝 x, ∀ y ∈ U, F y = t → y = x := fun x hx => by
    refine ⟨_, H.near_inj h𝓛 x, fun y ⟨b1, _, b3⟩ hy => ?_⟩
    have h2 := b3 0 (by simp) (by rw [map_zero, add_zero, hy]; exact (show F x = t from hx).symm)
    have h3 : 𝓛.c x y = 𝓛.c x x := by
      rw [𝓛.c_self]; exact pow_eq_zero_iff (Nat.succ_ne_zero _) |>.1 h2
    exact (𝓛.c x).injOn b1 (𝓛.mem x) h3
  choose! U hU hUx using h1
  obtain ⟨s, hs, hsc⟩ := hc.elim_nhds_subcover U hU
  refine s.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hsc hy)
  rw [hUx x (hs x hx) y hyx hy]; exact hx

/-- small separated neighbourhoods of the vertices contain all that lies over a small disc -/
theorem exists_sep (W : S₀ → Set S₀) (hW : ∀ v, W v ∈ 𝓝 v) :
    ∃ U : S₀ → Set S₀, (∀ v, v ∈ U v ∧ IsOpen (U v)) ∧ (∀ v, U v ⊆ W v) ∧
      (F ⁻¹' {0}).PairwiseDisjoint U ∧
      ∃ ρ > 0, ∀ ζ : ℂ, ‖ζ‖ < ρ → ∀ x, F x = q ζ → ∃ v ∈ F ⁻¹' {0}, x ∈ U v := by
  obtain ⟨U, hU, hUd⟩ := (H.finite_V h𝓛).t2_separation
  let U' : S₀ → Set S₀ := fun v => U v ∩ interior (W v)
  have hU' : ∀ v, v ∈ U' v ∧ IsOpen (U' v) := fun v =>
    ⟨⟨(hU v).1, mem_interior_iff_mem_nhds.2 (hW v)⟩, (hU v).2.inter isOpen_interior⟩
  refine ⟨U', hU', fun v => inter_subset_right.trans interior_subset,
    fun v hv w hw h => (hUd hv hw h).mono inter_subset_left inter_subset_left, ?_⟩
  have h1 := Sat18.eventually_fibre_subset H.continuous.isClosedMap (y := (0 : T))
    (isOpen_biUnion fun v (_ : v ∈ F ⁻¹' {0}) => (hU' v).2)
    fun v hv => mem_iUnion₂.2 ⟨v, hv, (hU' v).1⟩
  have h2 : Tendsto q (𝓝 0) (𝓝 0) := by simpa using continuous_q.tendsto 0
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 (h2.eventually h1)
  refine ⟨ρ, hρ, fun ζ hζ x hx => ?_⟩
  obtain ⟨v, hv, h3⟩ := mem_iUnion₂.1 (hb (by simpa using hζ) (show x ∈ F ⁻¹' {q ζ} from hx))
  exact ⟨v, hv, h3⟩

omit h𝓛 in
/-- a lift stays in one of the neighbourhoods near a corner -/
theorem stay {J : ℂ → S₀} (hJ : ContinuousOn J Dm) (hF : ∀ z ∈ Dm, F (J z) = q z)
    {U : S₀ → Set S₀} (hU : ∀ v, v ∈ U v ∧ IsOpen (U v)) (hd : (F ⁻¹' {0}).PairwiseDisjoint U)
    {ρ : ℝ} (hb : ∀ ζ : ℂ, ‖ζ‖ < ρ → ∀ x, F x = q ζ → ∃ v ∈ F ⁻¹' {0}, x ∈ U v)
    (α β : Bool) {v : S₀} (hv : v ∈ F ⁻¹' {0}) {z₁ : ℂ} (hz₁ : z₁ ∈ Dm ∩ ball (cp α β) ρ)
    (h1 : J z₁ ∈ U v) : ∀ z ∈ Dm ∩ ball (cp α β) ρ, J z ∈ U v := by
  let C : Set ℂ := Dm ∩ ball (cp α β) ρ
  have hC : IsPreconnected C := (convex_dm.inter (convex_ball _ _)).isPreconnected
  have h2 : IsPreconnected (J '' C) := hC.image J (hJ.mono inter_subset_left)
  have h3 := h2.subset_left_of_subset_union (hU v).2
    (isOpen_biUnion fun v' (_ : v' ∈ F ⁻¹' {0} \ {v}) => (hU v').2)
    (disjoint_iUnion₂_right.2 fun v' hv' => hd hv hv'.1 fun h => hv'.2 h.symm)
    (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨v', hv', h3⟩ := hb (z - cp α β) (by simpa [dist_eq_norm] using hz.2) (J z)
        (by rw [hF z hz.1, map_sub, q_cp, sub_zero])
      by_cases h4 : v' = v
      · exact Or.inl (h4 ▸ h3)
      · exact Or.inr (mem_iUnion₂.2 ⟨v', ⟨hv', h4⟩, h3⟩))
    ⟨_, mem_image_of_mem J hz₁, h1⟩
  exact fun z hz => h3 (mem_image_of_mem J hz)

/-- **the lifts have limits at the corners** -/
theorem exists_corner {J : ℂ → S₀} (hJ : ContinuousOn J Dm) (hF : ∀ z ∈ Dm, F (J z) = q z)
    (α β : Bool) : ∃ v, F v = 0 ∧ Tendsto J (𝓝[Dm] (cp α β)) (𝓝 v) := by
  have hC : ∀ ρ > 0, ∀ᶠ z in 𝓝[Dm] (cp α β), z ∈ Dm ∩ ball (cp α β) ρ := fun ρ hρ => by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)]
      with z h1 h2 using ⟨h1, h2⟩
  have hb' : ∀ ρ : ℝ, ∀ z ∈ Dm ∩ ball (cp α β) ρ, ‖z - cp α β‖ < ρ ∧ F (J z) = q (z - cp α β) :=
    fun ρ z hz => ⟨by simpa [dist_eq_norm] using hz.2,
      by rw [hF z hz.1, map_sub, q_cp, sub_zero]⟩
  classical
  obtain ⟨U, hU, -, hd, ρ, hρ, hb⟩ := H.exists_sep h𝓛 (fun _ => univ) fun _ => univ_mem
  obtain ⟨z₁, hz₁⟩ := (hC ρ hρ).exists
  obtain ⟨v, hv, hvz⟩ := hb _ (hb' ρ z₁ hz₁).1 _ (hb' ρ z₁ hz₁).2
  have hs := H.stay hJ hF hU hd hb α β hv hz₁ hvz
  refine ⟨v, hv, tendsto_def.2 fun N hN => ?_⟩
  obtain ⟨U', hU', hW', hd', ρ', hρ', hb₂⟩ := H.exists_sep h𝓛
    (fun v' => (if v' = v then N else univ) ∩ U v') fun v' => by
      refine inter_mem ?_ ((hU v').2.mem_nhds (hU v').1)
      split_ifs with h
      · exact h ▸ hN
      · exact univ_mem
  filter_upwards [hC ρ hρ, hC ρ' hρ'] with z hz hz'
  obtain ⟨v', hv', h2⟩ := hb₂ _ (hb' ρ' z hz').1 _ (hb' ρ' z hz').2
  have h3 := hW' v' h2
  by_cases h : v' = v
  · subst h; simpa using h3.1
  · exact absurd (hs z hz) (disjoint_left.1 (hd hv' hv h) h3.2)

/-- lifts that agree at a point agree near it -/
lemma eq_near {X : Type*} [TopologicalSpace X] {J J' : X → S₀} {x : X} (h1 : ContinuousAt J x)
    (h2 : ContinuousAt J' x) (h : ∀ᶠ y in 𝓝 x, F (J y) = F (J' y)) (h0 : F (J x) ≠ 0)
    (he : J x = J' x) : ∀ᶠ y in 𝓝 x, J y = J' y := by
  obtain ⟨φ, hφ, hφF⟩ := H.locHomeo h𝓛 (J x) h0
  filter_upwards [h1.eventually (φ.open_source.mem_nhds hφ),
    h2.eventually (φ.open_source.mem_nhds (show J' x ∈ _ from he ▸ hφ)), h] with w b1 b2 b3
  refine φ.injOn b1 b2 ?_
  rw [← hφF]; exact b3

/-- near a vertex: small powers of the coordinate are the offsets on the torus -/
lemma exists_root_nhds {v : S₀} (hv : F v = 0) {W : Set S₀} (hW : W ∈ 𝓝 v) :
    ∃ ε > 0, ∀ w : ℂ, ‖w ^ (𝓛.k v + 1)‖ < ε → ‖w‖ < 𝓛.δ v ∧ (𝓛.c v).symm w ∈ W ∧
      F ((𝓛.c v).symm w) = q (w ^ (𝓛.k v + 1)) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (𝓛.δ v) := mem_ball_self (𝓛.δ_pos v)
  have h1 : Tendsto (𝓛.c v).symm (𝓝 0) (𝓝 v) := by
    have := 𝓛.continuousAt_symm v h0
    rwa [ContinuousAt, 𝓛.symm_zero] at this
  have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < 𝓛.δ v ∧ (𝓛.c v).symm w ∈ W ∧
      F ((𝓛.c v).symm w) = q (w ^ (𝓛.k v + 1)) := by
    filter_upwards [isOpen_ball.mem_nhds h0, h1.eventually hW, h1.eventually (H.near h𝓛 v)]
      with w b1 b2 b3
    refine ⟨mem_ball_zero_iff.1 b1, b2, ?_⟩
    rw [b3, hv, zero_add, (𝓛.c v).right_inv (𝓛.ball_sub v b1)]
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨η ^ (𝓛.k v + 1), pow_pos hη _, fun w hw => hb ?_⟩
  rw [dist_zero_right]
  rw [norm_pow] at hw
  exact lt_of_pow_lt_pow_left₀ _ hη.le hw

end TorMap

/-! ### The squares -/

/-- (D) the lifts of the square with their neighbours and corners -/
structure Pre (F : S₀ → T) where
  /-- the squares -/
  I : Type
  finI : Finite I
  neI : Nonempty I
  /-- the coordinates -/
  J : I → ℂ → S₀
  cont : ∀ i, ContinuousOn (J i) Dm
  proj : ∀ i, ∀ z ∈ Dm, F (J i z) = q z
  uniq : ∀ i j, ∀ z ∈ Dm, J i z = J j z → i = j
  ex : ∀ z ∈ Dm, ∀ x, F x = q z → ∃ i, J i z = x
  /-- the right neighbour -/
  r : Equiv.Perm I
  /-- the upper neighbour -/
  u : Equiv.Perm I
  right : ∀ i z, z ∈ Dm → z + 1 ∈ Dm → J i (z + 1) = J (r i) z
  up : ∀ i z, z ∈ Dm → z + Complex.I ∈ Dm → J i (z + Complex.I) = J (u i) z
  /-- the corners -/
  cr : I → Bool → Bool → S₀
  crV : ∀ i α β, F (cr i α β) = 0
  crT : ∀ i α β, Tendsto (J i) (𝓝[Dm] (cp α β)) (𝓝 (cr i α β))

/-- **the squares exist** -/
theorem exists_pre (H : TorMap a F) (h𝓛 : IsNatural a 𝓛) (hne : ∃ x, F x = 0) :
    Nonempty (Pre F) := by
  classical
  let I : Type := F ⁻¹' {q ctr}
  choose J hJc hJF hJ0 using fun i : I => H.exists_lift h𝓛 ctr_mem (x := i) i.2
  have hu : ∀ i j, ∀ z ∈ Dm, J i z = J j z → i = j := fun i j z hz h => by
    have := H.lift_unique h𝓛 convex_dm.isPreconnected (hJc i) (hJc j)
      (fun w hw => by rw [hJF i w hw, hJF j w hw]) (fun w hw => by rw [hJF i w hw]; exact dm_ne hw)
      hz h ctr ctr_mem
    rw [hJ0, hJ0] at this
    exact Subtype.ext this
  have he : ∀ z ∈ Dm, ∀ x, F x = q z → ∃ i, J i z = x := fun z hz x hx => by
    obtain ⟨J', h1, h2, h3⟩ := H.exists_lift h𝓛 hz hx
    let i : I := ⟨J' ctr, h2 ctr ctr_mem⟩
    refine ⟨i, ?_⟩
    rw [← h3]
    exact H.lift_unique h𝓛 convex_dm.isPreconnected (hJc i) h1
      (fun w hw => by rw [hJF i w hw, h2 w hw]) (fun w hw => by rw [hJF i w hw]; exact dm_ne hw)
      ctr_mem (hJ0 i) z hz
  have hn : ∀ t : ℂ, q t = 0 → (∃ z ∈ Dm, z + t ∈ Dm) → ∀ i, ∃ j, ∀ z, z ∈ Dm → z + t ∈ Dm →
      J i (z + t) = J j z := fun t ht ⟨z₀, h0, h0'⟩ i => by
    obtain ⟨j, hj⟩ := he z₀ h0 (J i (z₀ + t)) (by rw [hJF i _ h0', map_add, ht, add_zero])
    refine ⟨j, fun z hz hz' => ?_⟩
    have hC : Convex ℝ (Dm ∩ (fun z => z + t) ⁻¹' Dm) :=
      convex_dm.inter (convex_dm.translate_preimage_left t)
    refine H.lift_unique h𝓛 hC.isPreconnected (J := fun z => J i (z + t)) (J' := J j)
      ((hJc i).comp (by fun_prop) fun z hz => hz.2) ((hJc j).mono inter_subset_left)
      (fun w hw => ?_) (fun w hw => ?_) ⟨h0, h0'⟩ hj.symm z ⟨hz, hz'⟩
    · rw [hJF i _ hw.2, hJF j _ hw.1, map_add, ht, add_zero]
    · rw [hJF i _ hw.2]; exact dm_ne hw.2
  have key : ∀ t : ℂ, q t = 0 → (∃ z ∈ Dm, z + t ∈ Dm) → ∃ e : Equiv.Perm I, ∀ i z, z ∈ Dm →
      z + t ∈ Dm → J i (z + t) = J (e i) z := fun t ht h => by
    choose f hf using hn t ht h
    obtain ⟨z₀, h0, h0'⟩ := h
    choose g hg using hn (-t) (by rw [map_neg, ht, neg_zero])
      ⟨z₀ + t, h0', by rwa [add_neg_cancel_right]⟩
    refine ⟨⟨f, g, fun i => ?_, fun i => ?_⟩, hf⟩
    · refine hu _ _ (z₀ + t) h0' ?_
      rw [← hg _ _ h0' (by rwa [add_neg_cancel_right]), add_neg_cancel_right, hf _ _ h0 h0']
    · refine hu _ _ z₀ h0 ?_
      rw [← hf _ _ h0 h0', ← hg _ _ h0' (by rwa [add_neg_cancel_right]), add_neg_cancel_right]
  obtain ⟨r, hr⟩ := key 1 (q_eq_zero.2 ⟨1, 0, by simp⟩)
    ⟨⟨0, 1 / 2⟩, by norm_num [mem_dm], by norm_num [mem_dm]⟩
  obtain ⟨u, hu'⟩ := key Complex.I (q_eq_zero.2 ⟨0, 1, by simp⟩)
    ⟨⟨1 / 2, 0⟩, by norm_num [mem_dm], by norm_num [mem_dm]⟩
  choose cr h1 h2 using fun i α β => H.exists_corner h𝓛 (hJc i) (hJF i) α β
  refine ⟨⟨I, (H.finite_fib h𝓛 _).to_subtype, ?_, J, hJc, hJF, hu, he, r, u, hr, hu', cr, h1, h2⟩⟩
  obtain ⟨v, hv⟩ := hne
  obtain ⟨ε, hε, hb⟩ := H.exists_root_nhds h𝓛 hv univ_mem
  let s : ℝ := min (1 / 4) (ε / 2)
  have hs : 0 < s := lt_min (by norm_num) (half_pos hε)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (s : ℂ) (Nat.succ_pos (𝓛.k v))
  have hw' : w ^ (𝓛.k v + 1) = s := hw
  have h3 : ‖w ^ (𝓛.k v + 1)‖ < ε := by
    rw [hw', Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  have h4 : (s : ℂ) ∈ Dm := by
    have : s ≤ 1 / 4 := min_le_left _ _
    rw [mem_dm, Complex.ofReal_re, Complex.ofReal_im, abs_of_neg (by linarith),
      abs_of_neg (by norm_num)]
    linarith
  obtain ⟨i, -⟩ := he s h4 _ (by rw [← hw']; exact (hb w h3).2.2)
  exact ⟨i⟩

namespace Pre

variable (H : TorMap a F) (h𝓛 : IsNatural a 𝓛) (P : Pre F)

/-- the corners of neighbours -/
lemma cr_nb {i j : P.I} {t : ℂ} {α β α' β' : Bool} (ht : cp α' β' = cp α β + t)
    (h : ∀ z, z ∈ Dm → z + t ∈ Dm → P.J i (z + t) = P.J j z) (h0 : ∃ z ∈ Dm, z + t ∈ Dm) :
    P.cr i α' β' = P.cr j α β := by
  obtain ⟨z, hz, hz'⟩ := h0
  have h1 := (P.crT j α β).comp (tendsto_seg' α β hz)
  have h2 := (P.crT i α' β').comp (tendsto_seg' α' β' hz')
  refine tendsto_nhds_unique_of_eventuallyEq h2 h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s ⟨a1, a2⟩
  have h3 : cp α' β' + (s : ℂ) * (z + t - cp α' β') = cp α β + (s : ℂ) * (z - cp α β) + t := by
    rw [ht]; ring
  change P.J i (cp α' β' + (s : ℂ) * (z + t - cp α' β')) = _
  rw [h3]
  refine h _ (seg_mem α β hz a1 a2.le) ?_
  rw [← h3]; exact seg_mem α' β' hz' a1 a2.le

lemma ex_right : ∃ z ∈ Dm, z + 1 ∈ Dm :=
  ⟨⟨0, 1 / 2⟩, by norm_num [mem_dm], by norm_num [mem_dm]⟩

lemma ex_up : ∃ z ∈ Dm, z + Complex.I ∈ Dm :=
  ⟨⟨1 / 2, 0⟩, by norm_num [mem_dm], by norm_num [mem_dm]⟩

/-- (D) the square with lower left corner at the given corner of `i` -/
def bs (P : Pre F) : Bool → Bool → P.I → P.I
  | false, false, i => i
  | true, false, i => P.r i
  | false, true, i => P.u i
  | true, true, i => P.u (P.r i)

lemma cr_r (i : P.I) (β : Bool) : P.cr i true β = P.cr (P.r i) false β :=
  P.cr_nb (t := 1) (by cases β <;> simp [cp, add_comm]) (P.right i) ex_right

lemma cr_u (i : P.I) (α : Bool) : P.cr i α true = P.cr (P.u i) α false :=
  P.cr_nb (t := Complex.I) (by cases α <;> simp [cp]) (P.up i) ex_up

lemma cr_bs (i : P.I) (α β : Bool) : P.cr i α β = P.cr (P.bs α β i) false false := by
  cases α <;> cases β
  · rfl
  · exact P.cr_u i false
  · exact P.cr_r i false
  · rw [P.cr_r, P.cr_u]; rfl

lemma bs_surj (α β : Bool) (i : P.I) : ∃ j, P.bs α β j = i := by
  cases α <;> cases β
  · exact ⟨i, rfl⟩
  · exact ⟨P.u.symm i, P.u.apply_symm_apply i⟩
  · exact ⟨P.r.symm i, P.r.apply_symm_apply i⟩
  · exact ⟨P.r.symm (P.u.symm i), by
      change P.u (P.r (P.r.symm (P.u.symm i))) = i
      rw [P.r.apply_symm_apply, P.u.apply_symm_apply]⟩

/-- the same point seen from two corners -/
lemma bs_iff {A : Set P.I} (hA : ∀ i, P.r (P.u i) ∈ A ↔ P.u (P.r i) ∈ A) {α β α' β' : Bool}
    {i j : P.I} {ζ : ℂ} (h1 : cp α β + ζ ∈ Dm) (h2 : cp α' β' + ζ ∈ Dm)
    (h : P.J i (cp α β + ζ) = P.J j (cp α' β' + ζ)) : P.bs α β i ∈ A ↔ P.bs α' β' j ∈ A := by
  have hr : ∀ {i j : P.I} {z : ℂ}, z ∈ Dm → z + 1 ∈ Dm → P.J i (z + 1) = P.J j z → j = P.r i :=
    fun {i j z} a b c => P.uniq _ _ z a (by rw [← c, P.right i z a b])
  have hu : ∀ {i j : P.I} {z : ℂ}, z ∈ Dm → z + Complex.I ∈ Dm →
      P.J i (z + Complex.I) = P.J j z → j = P.u i :=
    fun {i j z} a b c => P.uniq _ _ z a (by rw [← c, P.up i z a b])
  have e1 : cp true false + ζ = cp false false + ζ + 1 := by simp only [cp]; ring
  have e2 : cp false true + ζ = cp false false + ζ + Complex.I := by simp only [cp]; ring
  have e3 : cp true true + ζ = cp false true + ζ + 1 := by simp only [cp]; ring
  have e4 : cp true true + ζ = cp true false + ζ + Complex.I := by simp only [cp]; ring
  have d1 : ¬(cp false false + ζ ∈ Dm ∧ cp true true + ζ ∈ Dm) := by
    rintro ⟨a, b⟩
    rw [mem_dm] at a b
    simp only [cp, Complex.add_re, Complex.one_re, Complex.I_re, Complex.add_im, Complex.one_im,
      Complex.I_im, zero_add, add_zero] at a b
    linarith [neg_abs_le (ζ.re - 1 / 2), neg_abs_le (ζ.im - 1 / 2), le_abs_self (1 + ζ.re - 1 / 2),
      le_abs_self (1 + ζ.im - 1 / 2)]
  have d2 : ¬(cp true false + ζ ∈ Dm ∧ cp false true + ζ ∈ Dm) := by
    rintro ⟨a, b⟩
    rw [mem_dm] at a b
    simp only [cp, Complex.add_re, Complex.one_re, Complex.I_re, Complex.add_im, Complex.one_im,
      Complex.I_im, zero_add] at a b
    linarith [neg_abs_le (ζ.re - 1 / 2), neg_abs_le (ζ.im - 1 / 2), le_abs_self (1 + ζ.re - 1 / 2),
      le_abs_self (1 + ζ.im - 1 / 2)]
  cases α <;> cases β <;> cases α' <;> cases β'
  · rw [P.uniq _ _ _ h1 h]
  · rw [e2] at h h2; rw [hu h1 h2 h.symm]; rfl
  · rw [e1] at h h2; rw [hr h1 h2 h.symm]; rfl
  · exact absurd ⟨h1, h2⟩ d1
  · rw [e2] at h h1; rw [hu h2 h1 h]; rfl
  · rw [P.uniq _ _ _ h1 h]
  · exact absurd ⟨h2, h1⟩ d2
  · rw [e3] at h h2; rw [hr h1 h2 h.symm]; rfl
  · rw [e1] at h h1; rw [hr h2 h1 h]; rfl
  · exact absurd ⟨h1, h2⟩ d2
  · rw [P.uniq _ _ _ h1 h]
  · rw [e4] at h h2; rw [hu h1 h2 h.symm]; exact hA j
  · exact absurd ⟨h2, h1⟩ d1
  · rw [e3] at h h1; rw [hr h2 h1 h]; rfl
  · rw [e4] at h h1; rw [hu h2 h1 h]; exact (hA i).symm
  · rw [P.uniq _ _ _ h1 h]

include H h𝓛

/-- **the squares around a vertex** -/
theorem vertex {v : S₀} (hv : F v = 0) : ∃ ε > 0, ε ≤ 1 / 2 ∧
    (∀ w : ℂ, ‖w ^ (𝓛.k v + 1)‖ < ε → ‖w‖ < 𝓛.δ v ∧
      F ((𝓛.c v).symm w) = q (w ^ (𝓛.k v + 1)) ∧
      ∀ α β, cp α β + w ^ (𝓛.k v + 1) ∈ Dm → ∃ i, P.J i (cp α β + w ^ (𝓛.k v + 1)) =
        (𝓛.c v).symm w ∧ P.cr i α β = v) ∧
    ∀ i α β, P.cr i α β = v → ∀ ζ : ℂ, ‖ζ‖ < ε → cp α β + ζ ∈ Dm → ∃ w, w ^ (𝓛.k v + 1) = ζ ∧
      P.J i (cp α β + ζ) = (𝓛.c v).symm w := by
  obtain ⟨U, hU, hW, hd, ρ, hρ, hb⟩ := H.exists_sep h𝓛 (fun v => {y | y ∈ (𝓛.c v).source ∧
    ‖𝓛.c v y‖ < 𝓛.δ v ∧ ∀ ζ : ℂ, ‖ζ‖ < 1 / 2 → F y = F v + q ζ → 𝓛.c v y ^ (𝓛.k v + 1) = ζ})
    fun v => H.near_inj h𝓛 v
  obtain ⟨ε, hε, hr⟩ := H.exists_root_nhds h𝓛 hv ((hU v).2.mem_nhds (hU v).1)
  have hball : ∀ α β (ζ : ℂ), ‖ζ‖ < ρ → cp α β + ζ ∈ Dm → cp α β + ζ ∈ Dm ∩ ball (cp α β) ρ :=
    fun α β ζ h1 h2 => ⟨h2, by simpa [dist_eq_norm] using h1⟩
  have hF : ∀ i α β (ζ : ℂ), cp α β + ζ ∈ Dm → F (P.J i (cp α β + ζ)) = q ζ := fun i α β ζ h => by
    rw [P.proj i _ h, map_add, q_cp, zero_add]
  have hcr : ∀ i α β, ∀ ζ : ℂ, ‖ζ‖ < ρ → cp α β + ζ ∈ Dm → ∀ v', F v' = 0 →
      P.J i (cp α β + ζ) ∈ U v' → P.cr i α β = v' := fun i α β ζ h1 h2 v' hv' h3 => by
    have h4 := H.stay (P.cont i) (P.proj i) hU hd hb α β hv' (hball α β ζ h1 h2) h3
    have h5 : ∀ᶠ z in 𝓝[Dm] (cp α β), P.J i z ∈ U (P.cr i α β) :=
      (P.crT i α β).eventually ((hU _).2.mem_nhds (hU _).1)
    obtain ⟨z, a1, a2, a3⟩ := (h5.and ((eventually_mem_nhdsWithin (s := Dm)).and
      (eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (cp α β) hρ)))).exists
    by_contra hne
    exact disjoint_left.1 (hd (P.crV i α β) hv' hne) a1 (h4 z ⟨a2, a3⟩)
  refine ⟨min (min ε ρ) (1 / 2), lt_min (lt_min hε hρ) (by norm_num), min_le_right _ _,
    fun w hw => ?_, fun i α β hi ζ hζ hD => ?_⟩
  · have a1 := hw.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have a2 := hw.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    obtain ⟨b1, b2, b3⟩ := hr w a1
    refine ⟨b1, b3, fun α β hD => ?_⟩
    obtain ⟨i, hi⟩ := P.ex _ hD ((𝓛.c v).symm w) (by rw [b3, map_add, q_cp, zero_add])
    exact ⟨i, hi, hcr i α β _ a2 hD v hv (hi ▸ b2)⟩
  · have a2 := hζ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have a3 := hζ.trans_le (min_le_right _ _)
    obtain ⟨v', hv', h3⟩ := hb ζ a2 _ (hF i α β ζ hD)
    have h4 := hcr i α β ζ a2 hD v' hv' h3
    rw [hi] at h4
    subst h4
    obtain ⟨c1, c2, c3⟩ := hW _ h3
    exact ⟨_, c3 ζ a3 (by rw [hF i α β ζ hD, hv, zero_add]), ((𝓛.c v).left_inv c1).symm⟩

/-- **the number of squares at a vertex** -/
theorem card_at {v : S₀} (hv : F v = 0) :
    Nat.card {i : P.I // P.cr i false false = v} = 𝓛.k v + 1 := by
  classical
  obtain ⟨ε, hε, hε2, h1, h2⟩ := P.vertex H h𝓛 hv
  let ζ : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hζ : ‖ζ‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hζ0 : ζ ≠ 0 := by
    simp only [ζ, ne_eq, Complex.ofReal_eq_zero]; linarith
  have hD : cp false false + ζ ∈ Dm := by
    rw [mem_dm]
    simp only [cp, zero_add, ζ, Complex.ofReal_re, Complex.ofReal_im]
    rw [abs_of_neg (by linarith), abs_of_neg (by norm_num)]
    linarith
  let R : Finset ℂ := (Polynomial.nthRoots (𝓛.k v + 1) ζ).toFinset
  have hR : ∀ w, w ∈ R ↔ w ^ (𝓛.k v + 1) = ζ := fun w => by
    simp only [R, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.succ_pos _)]
  have hRc : R.card = 𝓛.k v + 1 := by
    have hp := Complex.isPrimitiveRoot_exp (𝓛.k v + 1) (Nat.succ_ne_zero _)
    rw [Multiset.toFinset_card_of_nodup (hp.nthRoots_nodup hζ0), hp.card_nthRoots, ite_eq_left]
    exact IsAlgClosed.exists_pow_nat_eq ζ (Nat.succ_pos _)
  have key : ∀ w : R, ∃ i, P.J i (cp false false + ζ) = (𝓛.c v).symm w ∧
      P.cr i false false = v := fun w => by
    have h3 := (hR w).1 w.2
    have h4 := (h1 w (by rw [h3]; exact hζ)).2.2 false false (by rw [h3]; exact hD)
    rwa [h3] at h4
  choose f hf hf' using key
  let g : R → {i : P.I // P.cr i false false = v} := fun w => ⟨f w, hf' w⟩
  have hg : Function.Bijective g := by
    refine ⟨fun w w' h => ?_, fun ⟨i, hi⟩ => ?_⟩
    · have h3 : f w = f w' := congrArg Subtype.val h
      have h4 : (𝓛.c v).symm w = (𝓛.c v).symm w' := by rw [← hf, ← hf, h3]
      have ht : ∀ w : R, (w : ℂ) ∈ (𝓛.c v).target := fun w => 𝓛.ball_sub v
        (mem_ball_zero_iff.2 (h1 w (by rw [(hR w).1 w.2]; exact hζ)).1)
      exact Subtype.ext ((𝓛.c v).symm.injOn (ht w) (ht w') h4)
    · obtain ⟨w, hw, hw'⟩ := h2 i _ _ hi ζ hζ hD
      refine ⟨⟨w, (hR w).2 hw⟩, Subtype.ext (P.uniq _ _ _ hD ?_)⟩
      rw [hw']; exact hf ⟨w, _⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card, Fintype.card_coe, hRc]

/-- **the squares at a vertex are reached by turning around it** -/
theorem turn {A : Set P.I} (hA : ∀ i, P.r (P.u i) ∈ A ↔ P.u (P.r i) ∈ A) {i j : P.I}
    (hij : P.cr i false false = P.cr j false false) (hi : i ∈ A) : j ∈ A := by
  set v := P.cr i false false with hvd
  have hv : F v = 0 := P.crV _ _ _
  obtain ⟨ε, hε, hε2, h1, h2⟩ := P.vertex H h𝓛 hv
  let n := 𝓛.k v + 1
  let X : Set ℂ := {w | 0 < ‖w‖ ^ n ∧ ‖w‖ ^ n < ε}
  have hX : IsPreconnected X := isPreconnected_annulus _ _
  have hXc : Continuous fun w : ℂ => ‖w‖ ^ n := by fun_prop
  have hXo : IsOpen X := (isOpen_lt continuous_const hXc).and (isOpen_lt hXc continuous_const)
  let G : Set P.I → Set ℂ := fun B => {w | w ∈ X ∧ ∃ α β, cp α β + w ^ n ∈ Dm ∧
    ∃ i, P.J i (cp α β + w ^ n) = (𝓛.c v).symm w ∧ P.bs α β i ∈ B}
  have hGo : ∀ B, IsOpen (G B) := fun B => isOpen_iff_mem_nhds.2
      fun w ⟨hw, α, β, hD, i, hi, hB⟩ => by
    have hD' : ∀ᶠ w' in 𝓝 w, cp α β + w' ^ n ∈ Dm :=
      (show Continuous fun w' : ℂ => cp α β + w' ^ n by fun_prop).continuousAt.eventually
        (isOpen_dm.mem_nhds hD)
    have hw1 := (h1 w (by rw [norm_pow]; exact hw.2)).1
    have h3 : ∀ᶠ w' in 𝓝 w, P.J i (cp α β + w' ^ n) = (𝓛.c v).symm w' := by
      refine H.eq_near h𝓛 (J := fun w' => P.J i (cp α β + w' ^ n)) ?_
        (𝓛.continuousAt_symm v (mem_ball_zero_iff.2 hw1)) ?_ ?_ hi
      · exact ((P.cont i).continuousAt (isOpen_dm.mem_nhds hD)).comp
          (f := fun w' : ℂ => cp α β + w' ^ n) (by fun_prop)
      · filter_upwards [hD', hXo.mem_nhds hw] with w' b1 b2
        rw [P.proj i _ b1, map_add, q_cp, zero_add, (h1 w' (by rw [norm_pow]; exact b2.2)).2.1]
      · rw [P.proj i _ hD]; exact dm_ne hD
    filter_upwards [hD', h3, hXo.mem_nhds hw] with w' b1 b2 b3
    exact ⟨b3, α, β, b1, i, b2, hB⟩
  have hd : Disjoint (G A) (G Aᶜ) := disjoint_left.2 fun w ⟨_, α, β, hD, i, hi, hB⟩
    ⟨_, α', β', hD', i', hi', hB'⟩ => hB' ((P.bs_iff hA hD hD' (hi.trans hi'.symm)).1 hB)
  have hcov : X ⊆ G A ∪ G Aᶜ := fun w hw => by
    have h3 : ‖w ^ n‖ < ε := by rw [norm_pow]; exact hw.2
    obtain ⟨α, β, hD⟩ := exists_cp (ζ := w ^ n) (by rw [← norm_pos_iff, norm_pow]; exact hw.1)
      (h3.trans_le hε2)
    obtain ⟨i, hi, -⟩ := (h1 w h3).2.2 α β hD
    by_cases hB : P.bs α β i ∈ A
    · exact Or.inl ⟨hw, α, β, hD, i, hi, hB⟩
    · exact Or.inr ⟨hw, α, β, hD, i, hi, hB⟩
  let ζ : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hζ : ‖ζ‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hζ0 : ζ ≠ 0 := by
    simp only [ζ, ne_eq, Complex.ofReal_eq_zero]; linarith
  have hD : cp false false + ζ ∈ Dm := by
    rw [mem_dm]
    simp only [cp, zero_add, ζ, Complex.ofReal_re, Complex.ofReal_im]
    rw [abs_of_neg (by linarith), abs_of_neg (by norm_num)]
    linarith
  have hpt : ∀ k, P.cr k false false = v → ∃ w ∈ X, w ^ n = ζ ∧
      P.J k (cp false false + w ^ n) = (𝓛.c v).symm w := fun k hk => by
    obtain ⟨w, hw, hw'⟩ := h2 k _ _ hk ζ hζ hD
    have hwn : w ^ n = ζ := hw
    refine ⟨w, ⟨?_, ?_⟩, hwn, by rw [hwn]; exact hw'⟩
    · rw [← norm_pow, hwn]; exact norm_pos_iff.2 hζ0
    · rw [← norm_pow, hwn]; exact hζ
  obtain ⟨w, hw, hwn, hwJ⟩ := hpt i rfl
  obtain ⟨w', hw', hwn', hwJ'⟩ := hpt j hij.symm
  have h5 := hX.subset_left_of_subset_union (hGo A) (hGo Aᶜ) hd hcov
    ⟨w, hw, hw, false, false, by rw [hwn]; exact hD, i, hwJ, hi⟩ hw'
  obtain ⟨-, α, β, hD', k, hk, hB⟩ := h5
  exact (P.bs_iff hA hD' (by rw [hwn']; exact hD) (hk.trans hwJ'.symm)).1 hB

/-- the squares cover a neighbourhood of their points -/
lemma near_image (i : P.I) {z : ℂ} (hz : z ∈ Dm) :
    ∀ᶠ y in 𝓝 (P.J i z), ∃ z' ∈ Dm, P.J i z' = y := by
  have hs := H.sol h𝓛 (P.cont i) (P.proj i) hz
  set x := P.J i z
  have hx : x ∈ (𝓛.c x).source := 𝓛.mem x
  have h1 : Tendsto (fun y => z + 𝓛.c x y) (𝓝 x) (𝓝 z) := by
    have h : ContinuousAt (fun y => z + 𝓛.c x y) x :=
      continuousAt_const.add ((𝓛.c x).continuousAt hx)
    have h' := h.tendsto
    simp only [𝓛.c_self, add_zero] at h'
    exact h'
  have h2 : ∀ᶠ z' in 𝓝 z, P.J i z' ∈ (𝓛.c x).source :=
    hs.cont.eventually ((𝓛.c x).open_source.mem_nhds hx)
  filter_upwards [h1.eventually hs.dev, h1.eventually h2, h1.eventually (isOpen_dm.mem_nhds hz),
    (𝓛.c x).open_source.mem_nhds hx] with y b1 b2 b3 b4
  refine ⟨_, b3, (𝓛.c x).injOn b2 b4 ?_⟩
  rw [b1]; ring

/-- **the squares are connected** -/
theorem conn {A : Set P.I} (hr : ∀ i, P.r i ∈ A ↔ i ∈ A) (hu : ∀ i, P.u i ∈ A ↔ i ∈ A) {i : P.I}
    (hi : i ∈ A) (j : P.I) : j ∈ A := by
  have hb : ∀ α β i, P.bs α β i ∈ A ↔ i ∈ A := fun α β i => by
    cases α <;> cases β
    · rfl
    · exact hu i
    · exact hr i
    · exact (hu _).trans (hr i)
  have hA : ∀ B : Set P.I, (B = A ∨ B = Aᶜ) → ∀ i, P.r (P.u i) ∈ B ↔ P.u (P.r i) ∈ B := by
    rintro B (rfl | rfl) i
    · rw [hr, hu, hu, hr]
    · rw [mem_compl_iff, mem_compl_iff, hr, hu, hu, hr]
  have hb' : ∀ B : Set P.I, (B = A ∨ B = Aᶜ) → ∀ α β i, P.bs α β i ∈ B ↔ i ∈ B := by
    rintro B (rfl | rfl) α β i
    · exact hb α β i
    · rw [mem_compl_iff, mem_compl_iff, hb]
  let O : Set P.I → Set S₀ := fun B =>
    {x | (∃ i ∈ B, ∃ z ∈ Dm, P.J i z = x) ∨ ∃ i ∈ B, P.cr i false false = x}
  have hO : ∀ B, (B = A ∨ B = Aᶜ) → IsOpen (O B) := fun B hB => by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    rcases hx with ⟨i, hi, z, hz, rfl⟩ | ⟨i, hi, rfl⟩
    · filter_upwards [P.near_image H h𝓛 i hz] with y ⟨z', b1, b2⟩ using Or.inl ⟨i, hi, z', b1, b2⟩
    · set v := P.cr i false false
      have hv : F v = 0 := P.crV _ _ _
      obtain ⟨ε, hε, hε2, h1, h2⟩ := P.vertex H h𝓛 hv
      have hc := (𝓛.c v).continuousAt (𝓛.mem v)
      have h3 : ∀ᶠ y in 𝓝 v, ‖𝓛.c v y ^ (𝓛.k v + 1)‖ < ε := by
        refine (hc.pow (𝓛.k v + 1)).norm.eventually (gt_mem_nhds ?_)
        change ‖𝓛.c v v ^ (𝓛.k v + 1)‖ < _
        rw [𝓛.c_self, zero_pow (Nat.succ_ne_zero _), norm_zero]; exact hε
      filter_upwards [h3, (𝓛.c v).open_source.mem_nhds (𝓛.mem v)] with y b1 b2
      by_cases hy : 𝓛.c v y = 0
      · refine Or.inr ⟨i, hi, (𝓛.c v).injOn (𝓛.mem v) b2 ?_⟩
        rw [hy, 𝓛.c_self]
      · obtain ⟨α, β, hD⟩ := exists_cp (pow_ne_zero (𝓛.k v + 1) hy) (b1.trans_le hε2)
        obtain ⟨k, hk, hk'⟩ := (h1 _ b1).2.2 α β hD
        rw [(𝓛.c v).left_inv b2] at hk
        refine Or.inl ⟨k, (hb' B hB α β k).1 (P.turn H h𝓛 (hA B hB) (i := i) ?_ hi), _, hD, hk⟩
        rw [← P.cr_bs, hk']
  have hnV : ∀ i, ∀ z ∈ Dm, ∀ j, P.J i z ≠ P.cr j false false := fun i z hz j h =>
    dm_ne hz (by rw [← P.proj i z hz, h, P.crV])
  have hdis : ∀ x, x ∈ O A → x ∉ O Aᶜ := by
    rintro x (⟨i, hi, z, hz, rfl⟩ | ⟨i, hi, rfl⟩) (⟨j, hj, w, hw, h⟩ | ⟨j, hj, h⟩)
    · refine hj ?_
      obtain ⟨m, n, hmn⟩ := q_eq.1 (show q z = q w by rw [← P.proj i z hz, ← P.proj j w hw, h])
      rcases dm_sub hz hw hmn with rfl | rfl | rfl | rfl | rfl
      · rwa [P.uniq _ _ _ hz h]
      · rw [P.right _ _ hw hz] at h; rw [P.uniq _ _ _ hw h, hr]; exact hi
      · rw [P.right _ _ hz hw] at h; rw [← hr, P.uniq _ _ _ hz h]; exact hi
      · rw [P.up _ _ hw hz] at h; rw [P.uniq _ _ _ hw h, hu]; exact hi
      · rw [P.up _ _ hz hw] at h; rw [← hu, P.uniq _ _ _ hz h]; exact hi
    · exact hnV i z hz j h.symm
    · exact hnV j w hw i h
    · exact hj (P.turn H h𝓛 (hA A (Or.inl rfl)) h.symm hi)
  have hcov : ∀ x, x ∈ O A ∪ O Aᶜ := fun x => by
    have key : ∃ i, (∃ z ∈ Dm, P.J i z = x) ∨ P.cr i false false = x := by
      by_cases hx : F x = 0
      · have h1 : 0 < Nat.card {i : P.I // P.cr i false false = x} := by
          rw [P.card_at H h𝓛 hx]; exact Nat.succ_pos _
        obtain ⟨⟨i, hi⟩⟩ := (Nat.card_pos_iff.1 h1).1
        exact ⟨i, Or.inr hi⟩
      · obtain ⟨z, hz, -, -, h⟩ := exists_rep hx
        obtain ⟨i, hi⟩ := P.ex z hz x h.symm
        exact ⟨i, Or.inl ⟨z, hz, hi⟩⟩
    obtain ⟨i, h⟩ := key
    by_cases hi : i ∈ A
    · exact Or.inl (h.imp (fun h => ⟨i, hi, h⟩) fun h => ⟨i, hi, h⟩)
    · exact Or.inr (h.imp (fun h => ⟨i, hi, h⟩) fun h => ⟨i, hi, h⟩)
  have h1 := isPreconnected_univ.subset_left_of_subset_union (hO A (Or.inl rfl))
    (hO Aᶜ (Or.inr rfl)) (disjoint_left.2 fun x h h' => hdis x h h') (fun x _ => hcov x)
    ⟨P.cr i false false, mem_univ _, Or.inr ⟨i, hi, rfl⟩⟩
  by_contra hj
  exact hdis _ (h1 (mem_univ (P.cr j false false))) (Or.inr ⟨j, hj, rfl⟩)

end Pre

/-! ### The tiling -/

/-- (D) the square with lower left corner at the given corner of `i` -/
def SqSys.bs {I V : Type} (S : SqSys I V) : Bool → Bool → I → I
  | false, false, i => i
  | true, false, i => S.r i
  | false, true, i => S.u i
  | true, true, i => S.u (S.r i)

/-- (D) the corners of a square -/
def SqSys.cr {I V : Type} (S : SqSys I V) (i : I) (α β : Bool) : V := S.vt (S.bs α β i)

/-- (D) **the tiling of a square-tiled surface** -/
structure Tile (a : TranslationStructure S₀ p₀ κ) (𝓛 : FlatLoc S₀ (range p₀)) where
  /-- the squares -/
  I : Type
  /-- the vertices -/
  V : Type
  [finI : Fintype I]
  [finV : Fintype V]
  [neI : Nonempty I]
  /-- the neighbours -/
  S : SqSys I V
  /-- the coordinates on the squares -/
  J : I → ℂ → S₀
  /-- the vertices on the surface -/
  vx : V → S₀
  vx_inj : Function.Injective vx
  sol : ∀ i, ∀ z ∈ Dm, Sol 𝓛 (J i) (fun w => w) z
  right : ∀ i z, z ∈ Dm → z + 1 ∈ Dm → J i (z + 1) = J (S.r i) z
  up : ∀ i z, z ∈ Dm → z + Complex.I ∈ Dm → J i (z + Complex.I) = J (S.u i) z
  notV : ∀ i, ∀ z ∈ Dm, ∀ v, J i z ≠ vx v
  surj : ∀ x, (∃ v, vx v = x) ∨
    ∃ i, ∃ z ∈ Dm, z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1 ∧ J i z = x
  inj : ∀ i j z w, z ∈ Dm → w ∈ Dm → J i z = J j w → ∃ m n : ℤ, z = w + m + n * Complex.I
  inj' : ∀ i j z, z ∈ Dm → J i z = J j z → i = j
  corner : ∀ i α β, Tendsto (J i) (𝓝[Dm] (cp α β)) (𝓝 (vx (S.cr i α β)))
  /-- the squares around a vertex -/
  star : ∀ v, ∃ ε > 0, ε ≤ 1 / 2 ∧ (∀ w : ℂ, ‖w ^ (𝓛.k (vx v) + 1)‖ < ε → ‖w‖ < 𝓛.δ (vx v) ∧
      ∀ α β, cp α β + w ^ (𝓛.k (vx v) + 1) ∈ Dm →
        ∃ i, J i (cp α β + w ^ (𝓛.k (vx v) + 1)) = (𝓛.c (vx v)).symm w ∧ S.cr i α β = v) ∧
    ∀ i α β, S.cr i α β = v → ∀ ζ : ℂ, ‖ζ‖ < ε → cp α β + ζ ∈ Dm →
      ∃ w, w ^ (𝓛.k (vx v) + 1) = ζ ∧ J i (cp α β + ζ) = (𝓛.c (vx v)).symm w
  marked : ∀ k, ∃ v, vx v = p₀ k
  count : ∀ v, Nat.card {i // S.vt i = v} = ordFun p₀ κ (vx v) + 1

attribute [instance] Tile.finI Tile.finV Tile.neI

/-- **every surface with Gaussian relative periods is tiled by unit squares** -/
theorem exists_tile (hm : 0 < m) (hG : Gauss a) (h𝓛 : IsNatural a 𝓛) : Nonempty (Tile a 𝓛) := by
  classical
  obtain ⟨F, H⟩ := exists_tor hm hG
  obtain ⟨P⟩ := exists_pre H h𝓛 ⟨_, H.marked ⟨0, hm⟩⟩
  have := P.finI
  have := P.neI
  have := (H.finite_V h𝓛).to_subtype
  let V : Type := F ⁻¹' {0}
  let S : SqSys P.I V :=
    { r := P.r
      u := P.u
      vt := fun i => ⟨P.cr i false false, P.crV _ _ _⟩
      surj := fun ⟨v, hv⟩ => by
        have h1 : 0 < Nat.card {i : P.I // P.cr i false false = v} := by
          rw [P.card_at H h𝓛 hv]; exact Nat.succ_pos _
        obtain ⟨⟨i, hi⟩⟩ := (Nat.card_pos_iff.1 h1).1
        exact ⟨i, Subtype.ext hi⟩
      comm := fun i => Subtype.ext (by
        change P.cr (P.r (P.u i)) false false = P.cr (P.u (P.r i)) false false
        rw [← P.cr_r, ← P.cr_u, ← P.cr_u, ← P.cr_r])
      turn := fun A hA i j hij hi => P.turn H h𝓛 hA (congrArg Subtype.val hij) hi
      conn := fun A hr hu i j hi => P.conn H h𝓛 hr hu hi j }
  have hcr : ∀ i α β, P.cr i α β = (S.cr i α β).1 := fun i α β => by
    rw [P.cr_bs]
    cases α <;> cases β <;> rfl
  exact ⟨
    { I := P.I
      V := V
      finI := Fintype.ofFinite _
      finV := Fintype.ofFinite _
      S := S
      J := P.J
      vx := Subtype.val
      vx_inj := Subtype.val_injective
      sol := fun i z hz => H.sol h𝓛 (P.cont i) (P.proj i) hz
      right := P.right
      up := P.up
      notV := fun i z hz v h => dm_ne hz ((P.proj i z hz).symm.trans ((congrArg F h).trans v.2))
      surj := fun x => by
        by_cases hx : F x = 0
        · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
        · obtain ⟨z, hz, h1, h2, h⟩ := exists_rep hx
          obtain ⟨i, hi⟩ := P.ex z hz x h.symm
          exact Or.inr ⟨i, z, hz, h1, h2, hi⟩
      inj := fun i j z w hz hw h => q_eq.1 (by rw [← P.proj i z hz, ← P.proj j w hw, h])
      inj' := P.uniq
      corner := fun i α β => by
        rw [← hcr]; exact P.crT i α β
      star := fun v => by
        obtain ⟨ε, h1, h2, h3, h4⟩ := P.vertex H h𝓛 v.2
        refine ⟨ε, h1, h2, fun w hw => ⟨(h3 w hw).1, fun α β hD => ?_⟩, fun i α β hi => ?_⟩
        · obtain ⟨i, hi, hi'⟩ := (h3 w hw).2.2 α β hD
          exact ⟨i, hi, Subtype.ext (by rw [← hcr, hi'])⟩
        · exact h4 i α β (by rw [hcr, hi])
      marked := fun k => ⟨⟨p₀ k, H.marked k⟩, rfl⟩
      count := fun v => by
        rw [← h𝓛.1, ← P.card_at H h𝓛 v.2]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun i => Subtype.ext_iff) }⟩

namespace Tile

variable (Q : Tile a 𝓛)

/-- the number of squares -/
theorem card_eq (hinj : Function.Injective p₀) :
    Fintype.card Q.I = ∑ k, κ k + Fintype.card Q.V := by
  classical
  have h1 : Fintype.card Q.I = ∑ v : Q.V, (ordFun p₀ κ (Q.vx v) + 1) := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv Q.S.vt), Fintype.card_sigma]
    exact Finset.sum_congr rfl fun v _ => by rw [← Q.count v, Nat.card_eq_fintype_card]
  rw [h1, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Nat.add_right_cancel_iff]
  choose f hf using Q.marked
  have hfi : Function.Injective f := fun k l h => hinj (by rw [← hf, ← hf, h])
  symm
  refine Finset.sum_of_injOn f hfi.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun v _ hv => ordFun_unmarked ?_) fun k _ => by rw [hf, ordFun_marked hinj]
  rintro ⟨k, hk⟩
  exact hv ⟨k, Finset.mem_coe.2 (Finset.mem_univ _), Q.vx_inj (by rw [hf, hk])⟩

/-- **the stratum of the surface is admissible** -/
theorem admissible (hm : 1 ≤ m) (hinj : Function.Injective p₀) {g : ℕ}
    (hg : 2 * g + Fintype.card Q.V = Fintype.card Q.I + 2) : IsAdmissibleAbelianStratum g κ := by
  rw [Q.card_eq hinj] at hg
  exact ⟨by omega, hm, by omega⟩

end Tile

end Sat20
end RationalBilliards
