/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.TorusTorsionPoints
import RationalBilliards.Sec14_Billiards.PolygonConstant
import RationalBilliards.Sec14_Billiards.Domains
import RationalBilliards.Sec14_Billiards.Rationality

/-!
# Theorem 1.4 with its constant for the rectangle, through its unfolding

Remark 1.5 (3) and Example 14.4 (tex 360–363, 5603–5613): "For an `a × b` rectangle, `|G_Q| = 4` and
`X_Q` is a torus with four marked points.  Here `c_cyl(μ_{X_Q}) = 6/π²` … and `C_Q = 3/(8πab)`".

* `rectG a b`: the matrix whose columns span the lattice `2aℤ + 2bℤ i` divided by `√A`, `A = 4ab`;
* **`rect_laid`**: the torus `torTSN (rectG a b) 2`, marked at its four points of order dividing
  two, is glued from the four copies `g Q`, lengths divided by `√A`: it is `X_Q` in the sense of
  `Laid`;
* **`theorem_1_4_rect`**: Theorem 1.4 for the rectangle, deduced from Theorem 1.3 for `X_Q`
  (`theorem_1_3_two_torsion`): `N_Q(R)/R² → C_Q = π c_cyl(μ_{X_Q}) / (|G_Q|² area Q)`, with the
  invariant probability measure on the orbit of `X_Q`, and `C_Q = 3/(8πab)`.
-/

open Set Filter Topology Metric MeasureTheory Function Dynamics Matrix
open scoped Manifold MatrixGroups ENNReal Real ComplexConjugate

namespace RationalBilliards
namespace Sat18Cnt

open PolySystem Sat18 Sat12Com Sat13 Table

variable {a b : ℝ}

/-! ### The group -/

lemma el_signs (p : Bool × Bool) : ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
    ∀ z : ℂ, el p z = ⟨σ * z.re, τ * z.im⟩ := by
  obtain ⟨x, y⟩ := p
  cases x <;> cases y
  · exact ⟨1, 1, by simp, by simp, fun z => by rw [el_apply]; apply Complex.ext <;> simp⟩
  · exact ⟨-1, 1, by simp, by simp, fun z => by rw [el_apply]; apply Complex.ext <;> simp⟩
  · exact ⟨1, -1, by simp, by simp, fun z => by rw [el_apply]; apply Complex.ext <;> simp⟩
  · exact ⟨-1, -1, by simp, by simp, fun z => by rw [el_apply]; apply Complex.ext <;> simp⟩

lemma signs (ha : 0 < a) (hb : 0 < b) (g : (Table.rect a b).reflGroup) :
    ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      ∀ z : ℂ, (g : ℂ ≃ₗᵢ[ℝ] ℂ) z = ⟨σ * z.re, τ * z.im⟩ := by
  have h : (g : ℂ ≃ₗᵢ[ℝ] ℂ) ∈ range el := by rw [← reflGroup_rect ha hb]; exact g.2
  obtain ⟨p, hp⟩ := h
  rw [← hp]; exact el_signs p

lemma exists_signs (ha : 0 < a) (hb : 0 < b) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) : ∃ g : (Table.rect a b).reflGroup,
      ∀ z : ℂ, (g : ℂ ≃ₗᵢ[ℝ] ℂ) z = ⟨σ * z.re, τ * z.im⟩ := by
  have key : ∀ p, el p ∈ (Table.rect a b).reflGroup := fun p => by
    have : el p ∈ ((Table.rect a b).reflGroup : Set _) := by
      rw [reflGroup_rect ha hb]; exact mem_range_self p
    exact this
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · exact ⟨⟨_, key (false, false)⟩, fun z => by
      change el _ z = _; rw [el_apply]; apply Complex.ext <;> simp⟩
  · exact ⟨⟨_, key (true, false)⟩, fun z => by
      change el _ z = _; rw [el_apply]; apply Complex.ext <;> simp⟩
  · exact ⟨⟨_, key (false, true)⟩, fun z => by
      change el _ z = _; rw [el_apply]; apply Complex.ext <;> simp⟩
  · exact ⟨⟨_, key (true, true)⟩, fun z => by
      change el _ z = _; rw [el_apply]; apply Complex.ext <;> simp⟩

/-! ### The torus -/

/-- (D) `1/√A`, `A = |G_Q| area(Q) = 4ab` -/
noncomputable def rs (a b : ℝ) : ℝ := (√(4 * (a * b)))⁻¹

lemma rs_pos (ha : 0 < a) (hb : 0 < b) : 0 < rs a b := by unfold rs; positivity

lemma rs_sq (ha : 0 < a) (hb : 0 < b) : 2 * a * rs a b * (2 * b * rs a b) = 1 := by
  have h : √(4 * (a * b)) ^ 2 = 4 * (a * b) := Real.sq_sqrt (by positivity)
  have h0 : √(4 * (a * b)) ≠ 0 := by positivity
  have h1 : (√(4 * (a * b)))⁻¹ * √(4 * (a * b)) = 1 := inv_mul_cancel₀ h0
  unfold rs
  linear_combination (√(4 * (a * b)))⁻¹ ^ 2 * -h + ((√(4 * (a * b)))⁻¹ * √(4 * (a * b)) + 1) * h1

/-- (D) the matrix with the columns `(2a/√A, 0)` and `(0, 2b/√A)` -/
noncomputable def rectG (ha : 0 < a) (hb : 0 < b) : SL(2, ℝ) :=
  ⟨!![2 * a * rs a b, 0; 0, 2 * b * rs a b], by
    rw [det_fin_two_of, rs_sq ha hb]; ring⟩

/-- (D) the map of the plane, containing the copies `g Q`, to the torus -/
noncomputable def rP (ha : 0 < a) (hb : 0 < b) (z : ℂ) : Tor := torP (rectG ha hb) (rs a b * z)

lemma rP_eq_torQ (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    rP ha hb z = torQ ⟨z.re / (2 * a), z.im / (2 * b)⟩ := by
  have h := rs_sq ha hb
  have h0 := (rs_pos ha hb).ne'
  rw [rP, torP]
  congr 1
  apply Complex.ext
  · simp only [crd, rectG, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rw [eq_div_iff (by positivity)]; linear_combination z.re * h
  · simp only [crd, rectG, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rw [eq_div_iff (by positivity)]; linear_combination z.im * h

lemma rP_eq (ha : 0 < a) (hb : 0 < b) {z w : ℂ} : rP ha hb z = rP ha hb w ↔
    ∃ m n : ℤ, w.re = z.re + 2 * a * m ∧ w.im = z.im + 2 * b * n := by
  rw [rP_eq_torQ, rP_eq_torQ, torQ_eq]
  have key : ∀ (m n : ℤ), ((⟨w.re / (2 * a), w.im / (2 * b)⟩ : ℂ) =
      ⟨z.re / (2 * a), z.im / (2 * b)⟩ + ⟨m, n⟩) ↔
        w.re = z.re + 2 * a * m ∧ w.im = z.im + 2 * b * n := fun m n => by
    rw [Complex.ext_iff]
    refine and_congr ?_ ?_
    · simp only [Complex.add_re]
      rw [div_eq_iff (by positivity), add_mul, div_mul_cancel₀ _ (by positivity), mul_comm (2 * a)]
    · simp only [Complex.add_im]
      rw [div_eq_iff (by positivity), add_mul, div_mul_cancel₀ _ (by positivity), mul_comm (2 * b)]
  constructor
  · rintro ⟨r, hr⟩; exact ⟨r.1, r.2, (key _ _).1 hr⟩
  · rintro ⟨m, n, h⟩; exact ⟨(m, n), (key _ _).2 h⟩

lemma rP_cont (ha : 0 < a) (hb : 0 < b) : Continuous (rP ha hb) :=
  (torMap (rectG ha hb)).cont.comp (by fun_prop)

lemma rP_mark (ha : 0 < a) (hb : 0 < b) (z : ℂ) : rP ha hb z ∈ range (orgN 2) ↔
    ∃ m n : ℤ, z.re = a * m ∧ z.im = b * n := by
  have h := (isTorusN_torTSN (rectG ha hb) two_ne_zero).marked (rs a b * z)
  have h0 := (rs_pos ha hb).ne'
  rw [rP, h]
  have key : ∀ r : ℤ × ℤ, ((2 : ℕ) : ℂ) * (rs a b * z) =
      lat (col (rectG ha hb) 0) (col (rectG ha hb) 1) r ↔
        z.re = a * r.1 ∧ z.im = b * r.2 := fun r => by
    rw [lat_col, Complex.ext_iff]
    refine and_congr ?_ ?_
    · simp only [vec, rectG, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
      simp only [Nat.cast_ofNat, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im]
      constructor
      · intro h; exact mul_left_cancel₀ h0 (by linarith)
      · intro h; rw [h]; ring
    · simp only [vec, rectG, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
      simp only [Nat.cast_ofNat, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im]
      constructor
      · intro h; exact mul_left_cancel₀ h0 (by linarith)
      · intro h; rw [h]; ring
  constructor
  · rintro ⟨r, hr⟩; exact ⟨r.1, r.2, (key r).1 hr⟩
  · rintro ⟨m, n, h⟩; exact ⟨(m, n), (key (m, n)).2 h⟩

/-- the torus is flat off the marked points -/
lemma rP_flat (ha : 0 < a) (hb : 0 < b) (c : ℂ) :
    FlatOn (torTSN (rectG ha hb) 2) (rs a b) {w | rP ha hb (c + w) ∉ range (orgN 2)}
      fun w => rP ha hb (c + w) := by
  have hT := isTorusN_torTSN (rectG ha hb) two_ne_zero
  refine ⟨((finite_range _).isClosed.isOpen_compl).preimage
    ((rP_cont ha hb).comp (by fun_prop)), fun w hw v => ?_⟩
  have h1 : (fun t : ℝ => rP ha hb (c + (w + t • v))) =
      fun t : ℝ => torP (rectG ha hb) (rs a b * (c + w) + t * (rs a b • v)) := by
    funext t; rw [rP]; congr 1
    simp only [Complex.real_smul]; ring
  rw [h1]
  refine ⟨?_, hT.mdiff _ _ _, hT.vel _ _ _⟩
  have h2 : rP ha hb (c + w) ∉ range (orgN 2) := hw
  convert h2 using 2
  rw [rP]; congr 1; simp

lemma FlatOn.mono' {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀]
    [ConnectedSpace S₀] [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
    {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ} {s : ℝ} {O O' : Set ℂ}
    {D : ℂ → S₀} (h : FlatOn α s O D) (hO : IsOpen O') (hs : O' ⊆ O) : FlatOn α s O' D :=
  ⟨hO, fun w hw => h.geo w (hs hw)⟩

/-! ### The gluing -/

lemma rect_sides {e : ℂ × ℂ} : e ∈ (Table.rect a b).sides ↔ e = (⟨0, 0⟩, ⟨a, 0⟩) ∨
    e = (⟨a, 0⟩, ⟨a, b⟩) ∨ e = (⟨a, b⟩, ⟨0, b⟩) ∨ e = (⟨0, b⟩, ⟨0, 0⟩) := by
  simp [Table.rect]

lemma mem_rect {z : ℂ} : z ∈ (Table.rect a b).carrier ↔
    (0 < z.re ∧ z.re < a) ∧ 0 < z.im ∧ z.im < b := Iff.rfl

/-- (D) the open part of the sides of the rectangle -/
def OnSide (a b : ℝ) (q : ℂ) : Prop :=
  (0 < q.re ∧ q.re < a) ∧ (q.im = 0 ∨ q.im = b) ∨ (q.re = 0 ∨ q.re = a) ∧ 0 < q.im ∧ q.im < b

lemma onSide_of (ha : 0 < a) (hb : 0 < b) {e : ℂ × ℂ} (he : e ∈ (Table.rect a b).sides) {q : ℂ}
    (hq : q ∈ openSegment ℝ e.1 e.2) : OnSide a b q := by
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := hq
  have h1 : a * x + a * y = a := by rw [← mul_add, hxy, mul_one]
  have h2 : b * x + b * y = b := by rw [← mul_add, hxy, mul_one]
  have a1 := mul_pos ha hx
  have a2 := mul_pos ha hy
  have b1 := mul_pos hb hx
  have b2 := mul_pos hb hy
  rcases rect_sides.1 he with rfl | rfl | rfl | rfl <;>
    simp only [OnSide, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, mul_zero, add_zero, zero_add]
  · exact Or.inl ⟨⟨by linarith, by linarith⟩, Or.inl trivial⟩
  · exact Or.inr ⟨Or.inr (by linarith), by linarith, by linarith⟩
  · exact Or.inl ⟨⟨by linarith, by linarith⟩, Or.inr (by linarith)⟩
  · exact Or.inr ⟨Or.inl trivial, by linarith, by linarith⟩

lemma exists_side (ha : 0 < a) (hb : 0 < b) {q : ℂ} (hq : OnSide a b q) :
    ∃ e ∈ (Table.rect a b).sides, q ∈ openSegment ℝ e.1 e.2 := by
  have key : ∀ {x c : ℝ}, 0 < c → 0 < x → x < c → 0 < x / c ∧ 0 < 1 - x / c := fun hc h1 h2 =>
    ⟨div_pos h1 hc, by rw [sub_pos, div_lt_one hc]; exact h2⟩
  rcases hq with ⟨⟨h1, h2⟩, h | h⟩ | ⟨h | h, h1, h2⟩
  · refine ⟨_, rect_sides.2 (Or.inl rfl), 1 - q.re / a, q.re / a, (key ha h1 h2).2,
      (key ha h1 h2).1, by ring, ?_⟩
    apply Complex.ext <;> simp [h]
    field_simp
  · refine ⟨_, rect_sides.2 (Or.inr (Or.inr (Or.inl rfl))), q.re / a, 1 - q.re / a,
      (key ha h1 h2).1, (key ha h1 h2).2, by ring, ?_⟩
    apply Complex.ext <;> simp [h]
    · field_simp
    · ring
  · refine ⟨_, rect_sides.2 (Or.inr (Or.inr (Or.inr rfl))), q.im / b, 1 - q.im / b,
      (key hb h1 h2).1, (key hb h1 h2).2, by ring, ?_⟩
    apply Complex.ext <;> simp [h]
    field_simp
  · refine ⟨_, rect_sides.2 (Or.inr (Or.inl rfl)), 1 - q.im / b, q.im / b,
      (key hb h1 h2).2, (key hb h1 h2).1, by ring, ?_⟩
    apply Complex.ext <;> simp [h]
    · ring
    · field_simp

/-- a side of the copy `g Q` is the image of a side of `Q` -/
lemma mem_unf_sides {g : (Table.rect a b).reflGroup} {e : ℂ × ℂ} :
    e ∈ (Table.rect a b).unfolding.sides g ↔
      ∃ e₀ ∈ (Table.rect a b).sides, e = orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) e₀ := by
  simp only [Table.unfolding, Finset.mem_image, eq_comm]

lemma orientSide_or (g : ℂ ≃ₗᵢ[ℝ] ℂ) (e : ℂ × ℂ) :
    orientSide g e = (g e.1, g e.2) ∨ orientSide g e = (g e.2, g e.1) := by
  unfold orientSide; split_ifs <;> simp

lemma openSegment_orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) (e : ℂ × ℂ) (p : ℂ) :
    p ∈ openSegment ℝ (orientSide g e).1 (orientSide g e).2 ↔
      ∃ q ∈ openSegment ℝ e.1 e.2, p = g q := by
  have key : ∀ x y : ℂ, p ∈ openSegment ℝ (g x) (g y) ↔ ∃ q ∈ openSegment ℝ x y, p = g q :=
    fun x y => by
    constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨s • x + t • y, ⟨s, t, hs, ht, hst, rfl⟩, by
        rw [map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul]⟩
    · rintro ⟨_, ⟨s, t, hs, ht, hst, rfl⟩, rfl⟩
      exact ⟨s, t, hs, ht, hst, by
        rw [map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul]⟩
  rcases orientSide_or g e with h | h <;> rw [h]
  · exact key _ _
  · simp only; rw [key, openSegment_symm]

/-- no multiple of `c` strictly between `0` and `± c` -/
lemma ne_mul_int {c x σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h1 : 0 < x) (h2 : x < c) (n : ℤ) :
    σ * x ≠ c * n := by
  intro h
  have hc : 0 < c := h1.trans h2
  have h3 : -1 < (n : ℝ) ∧ (n : ℝ) < 1 ∧ (n : ℝ) ≠ 0 := by
    refine ⟨?_, ?_, fun h0 => ?_⟩
    · by_contra h4; rcases hσ with rfl | rfl <;> nlinarith
    · by_contra h4; rcases hσ with rfl | rfl <;> nlinarith
    · rw [h0] at h; rcases hσ with rfl | rfl <;> linarith
  have h4 : -1 < n ∧ n < 1 ∧ n ≠ 0 := by exact_mod_cast h3
  omega

/-- a point of the open part of a side is not marked -/
lemma rP_side (ha : 0 < a) (hb : 0 < b) (g : (Table.rect a b).reflGroup) {e : ℂ × ℂ}
    (he : e ∈ (Table.rect a b).unfolding.sides g) {p : ℂ} (hp : p ∈ openSegment ℝ e.1 e.2) :
    rP ha hb p ∉ range (orgN 2) := by
  obtain ⟨e₀, he₀, rfl⟩ := mem_unf_sides.1 he
  obtain ⟨q, hq, rfl⟩ := (openSegment_orientSide _ _ _).1 hp
  obtain ⟨σ, τ, hσ, hτ, hg⟩ := signs ha hb g
  rw [rP_mark, hg]
  rintro ⟨m, n, h1, h2⟩
  rcases onSide_of ha hb he₀ hq with ⟨h, -⟩ | ⟨-, h⟩
  · exact ne_mul_int hσ h.1 h.2 m h1
  · exact ne_mul_int hτ h.1 h.2 n h2

/-- the translations of the gluing are in the lattice -/
lemma rP_shift (ha : 0 < a) (hb : 0 < b) (g : (Table.rect a b).reflGroup) {e : ℂ × ℂ}
    (he : e ∈ (Table.rect a b).unfolding.sides g) (z : ℂ) :
    rP ha hb (z + (Table.rect a b).unfolding.shift g e) = rP ha hb z := by
  obtain ⟨e₀, he₀, rfl⟩ := mem_unf_sides.1 he
  obtain ⟨σ, τ, hσ, hτ, hg⟩ := signs ha hb g
  -- the translation of the rectangle itself
  have key : ∀ d p : ℂ, (∃ r : ℝ, r ≠ 0 ∧ d = r) ∧ (p.im = 0 ∨ p.im = b) ∨
      (∃ r : ℝ, r ≠ 0 ∧ d = r * Complex.I) ∧ (p.re = 0 ∨ p.re = a) →
      rP ha hb (z + (g : ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl d p - p)) = rP ha hb z := by
    rintro d p (⟨⟨r, hr, rfl⟩, h⟩ | ⟨⟨r, hr, rfl⟩, h⟩)
    · rw [linRefl_real hr, hg]
      refine (rP_eq ha hb).2 ?_
      rcases h with h | h
      · exact ⟨0, 0, by simp, by simp [h]⟩
      · rcases hτ with rfl | rfl
        · exact ⟨0, 1, by simp, by simp [h]; ring⟩
        · exact ⟨0, -1, by simp, by simp [h]; ring⟩
    · rw [linRefl_imag hr, hg]
      refine (rP_eq ha hb).2 ?_
      rcases h with h | h
      · exact ⟨0, 0, by simp [h], by simp⟩
      · rcases hσ with rfl | rfl
        · exact ⟨1, 0, by simp [h]; ring, by simp⟩
        · exact ⟨-1, 0, by simp [h]; ring, by simp⟩
  have hside : ∀ x y : ℂ, (x, y) ∈ (Table.rect a b).sides →
      ((∃ r : ℝ, r ≠ 0 ∧ y - x = r) ∧ (x.im = 0 ∨ x.im = b) ∨
        (∃ r : ℝ, r ≠ 0 ∧ y - x = r * Complex.I) ∧ (x.re = 0 ∨ x.re = a)) ∧
      ((∃ r : ℝ, r ≠ 0 ∧ x - y = r) ∧ (y.im = 0 ∨ y.im = b) ∨
        (∃ r : ℝ, r ≠ 0 ∧ x - y = r * Complex.I) ∧ (y.re = 0 ∨ y.re = a)) := by
    intro x y hxy
    have ha' : -a ≠ 0 := neg_ne_zero.2 ha.ne'
    have hb' : -b ≠ 0 := neg_ne_zero.2 hb.ne'
    rcases rect_sides.1 hxy with h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact ⟨Or.inl ⟨⟨a, ha.ne', by apply Complex.ext <;> simp⟩, by simp⟩,
        Or.inl ⟨⟨-a, ha', by apply Complex.ext <;> simp⟩, by simp⟩⟩
    · exact ⟨Or.inr ⟨⟨b, hb.ne', by apply Complex.ext <;> simp⟩, by simp⟩,
        Or.inr ⟨⟨-b, hb', by apply Complex.ext <;> simp⟩, by simp⟩⟩
    · exact ⟨Or.inl ⟨⟨-a, ha', by apply Complex.ext <;> simp⟩, by simp⟩,
        Or.inl ⟨⟨a, ha.ne', by apply Complex.ext <;> simp⟩, by simp⟩⟩
    · exact ⟨Or.inr ⟨⟨-b, hb', by apply Complex.ext <;> simp⟩, by simp⟩,
        Or.inr ⟨⟨b, hb.ne', by apply Complex.ext <;> simp⟩, by simp⟩⟩
  have hs := hside e₀.1 e₀.2 he₀
  change rP ha hb (z + (g : ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm _) _ - _)) = _
  rcases orientSide_or (g : ℂ ≃ₗᵢ[ℝ] ℂ) e₀ with h | h <;> rw [h] <;>
    simp only [map_sub, LinearIsometryEquiv.symm_apply_apply]
  · rw [← map_sub]; exact key _ _ hs.1
  · rw [← map_sub]; exact key _ _ hs.2

/-- points of the pieces are not marked -/
lemma rP_piece (ha : 0 < a) (hb : 0 < b) (g : (Table.rect a b).reflGroup) {z : ℂ}
    (hz : z ∈ (Table.rect a b).unfolding.piece g) : rP ha hb z ∉ range (orgN 2) := by
  obtain ⟨q, hq, rfl⟩ := hz
  obtain ⟨σ, τ, hσ, hτ, hg⟩ := signs ha hb g
  rw [rP_mark, hg]
  rintro ⟨m, n, h1, -⟩
  exact ne_mul_int hσ hq.1.1 hq.1.2 m h1

lemma isOpen_unf_piece (ha : 0 < a) (hb : 0 < b) (g : (Table.rect a b).reflGroup) :
    IsOpen ((Table.rect a b).unfolding.piece g) :=
  (g : ℂ ≃ₗᵢ[ℝ] ℂ).toHomeomorph.isOpenMap _ (Table.rect_isPolygonalDomain a b ha hb).isOpen

/-- two points of the copies with the same image: equal signs -/
lemma sign_eq {c x y σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (h1 : 0 < x) (h2 : x < c)
    (h3 : 0 < y) (h4 : y < c) {n : ℤ} (h : τ * y = σ * x + 2 * c * n) : n = 0 ∧ σ = τ := by
  have hc : 0 < c := h1.trans h2
  have h5 : -1 < (n : ℝ) ∧ (n : ℝ) < 1 := by
    constructor <;> by_contra h4 <;> rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
      nlinarith
  have h6 : -1 < n ∧ n < 1 := by exact_mod_cast h5
  have h7 : n = 0 := by omega
  refine ⟨h7, ?_⟩
  rw [h7, Int.cast_zero, mul_zero, add_zero] at h
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> first | rfl | (exfalso; linarith)

lemma rect_sideDisc (ha : 0 < a) (hb : 0 < b) (g : (Table.rect a b).reflGroup) {e : ℂ × ℂ}
    (he : e ∈ (Table.rect a b).unfolding.sides g) {p : ℂ} (hp : p ∈ openSegment ℝ e.1 e.2) {u : ℂ}
    (hu : ∃ τ > 0, ∀ t : ℝ, 0 < t → t < τ → p - t • u ∈ (Table.rect a b).unfolding.piece g) :
    ∃ ε, SideDisc (Table.rect a b).unfolding (torTSN (rectG ha hb) 2) (rs a b)
      (fun _ => rP ha hb) g e p u ε fun w => rP ha hb (p + w) := by
  obtain ⟨ε, D, h⟩ := (xq_laid (Table.rect_isPolygonalDomain a b ha hb)
    (Table.rect_isRational a b ha hb)).side g e he p hp u hu
  have hO : IsOpen {w | rP ha hb (p + w) ∉ range (orgN 2)} := (rP_flat ha hb p).isOpen
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO 0 (by
    rw [mem_ofPred_eq, add_zero]; exact rP_side ha hb g he hp)
  refine ⟨min ε r, h.mem, h.mem_side, h.ne, lt_min h.pos hr,
    (rP_flat ha hb p).mono' isOpen_ball ((ball_subset_ball (min_le_right _ _)).trans hball),
    fun w hw hs => ?_, fun w hw hs => ?_⟩
  · obtain ⟨h1, h2, -⟩ := h.left w (hw.trans_le (min_le_left _ _)) hs
    exact ⟨h1, h2, rfl⟩
  · obtain ⟨h1, h2, -⟩ := h.right w (hw.trans_le (min_le_left _ _)) hs
    refine ⟨h1, h2, ?_⟩
    rw [add_right_comm, rP_shift ha hb g he]

/-- **the torus with four marked points is the unfolding of the rectangle**, glued from the four
copies `g Q`, lengths divided by `√A` (tex 360–363, 5605) -/
noncomputable def rect_laid (ha : 0 < a) (hb : 0 < b) :
    Laid (Table.rect a b).unfolding (torTSN (rectG ha hb) 2) (rs a b) where
  glued := (xq_laid (Table.rect_isPolygonalDomain a b ha hb)
    (Table.rect_isRational a b ha hb)).glued
  pos := rs_pos ha hb
  Φ := fun _ => rP ha hb
  flat i := by
    have hO := isOpen_unf_piece ha hb i
    have h1 : FlatOn (torTSN (rectG ha hb) 2) (rs a b) ((rect a b).unfolding.piece i)
        (rP ha hb) := by
      have h2 := (rP_flat ha hb 0).mono' hO fun w hw => by
        rw [mem_ofPred_eq, zero_add]; exact rP_piece ha hb i hw
      have h3 : (fun w => rP ha hb (0 + w)) = rP ha hb := by funext w; rw [zero_add]
      rwa [h3] at h2
    exact h1.mono' (hO.sdiff ((Table.rect a b).unfolding.marked i).finite_toSet.isClosed)
      sdiff_subset
  inj i j z hz w hw h := by
    obtain ⟨q, hq, rfl⟩ := hz.1
    obtain ⟨q', hq', rfl⟩ := hw.1
    obtain ⟨σ, τ, hσ, hτ, hg⟩ := signs ha hb i
    obtain ⟨σ', τ', hσ', hτ', hg'⟩ := signs ha hb j
    obtain ⟨m, n, h1, h2⟩ := (rP_eq ha hb).1 h
    rw [hg, hg'] at h1 h2
    obtain ⟨rfl, rfl⟩ := sign_eq hσ hσ' hq.1.1 hq.1.2 hq'.1.1 hq'.1.2 h1
    obtain ⟨rfl, rfl⟩ := sign_eq hτ hτ' hq.2.1 hq.2.2 hq'.2.1 hq'.2.2 h2
    refine ⟨Subtype.ext (LinearIsometryEquiv.ext fun z => by rw [hg, hg']), ?_⟩
    rw [hg, hg']
    exact Complex.ext (by simpa using h1.symm) (by simpa using h2.symm)
  side i e he p hp u hu := by
    obtain ⟨ε, h⟩ := rect_sideDisc ha hb i he hp hu
    exact ⟨ε, _, h⟩
  corner i q hq := by
    obtain ⟨σ, τ, hσ, hτ, hg⟩ := signs ha hb i
    have key : ∀ c : ℂ, (c.re = 0 ∨ c.re = a) → (c.im = 0 ∨ c.im = b) →
        rP ha hb ((i : ℂ ≃ₗᵢ[ℝ] ℂ) c) ∈ range (orgN 2) := fun c h1 h2 => by
      have h3 : ∀ {r c σ : ℝ}, (σ = 1 ∨ σ = -1) → (c = 0 ∨ c = r) → ∃ m : ℤ, σ * c = r * m := by
        rintro r c σ (rfl | rfl) (rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
        · exact ⟨-1, by simp⟩
      rw [rP_mark, hg]
      obtain ⟨m, hm⟩ := h3 hσ h1
      obtain ⟨n, hn⟩ := h3 hτ h2
      exact ⟨m, n, hm, hn⟩
    have hend : ∀ e ∈ (Table.rect a b).sides, (e.1.re = 0 ∨ e.1.re = a) ∧
        (e.1.im = 0 ∨ e.1.im = b) ∧ (e.2.re = 0 ∨ e.2.re = a) ∧ (e.2.im = 0 ∨ e.2.im = b) := by
      intro e he
      rcases rect_sides.1 he with rfl | rfl | rfl | rfl <;> simp
    have hq' : rP ha hb q ∈ range (orgN 2) := by
      have h4 : ∀ e ∈ (Table.rect a b).unfolding.sides i, rP ha hb e.1 ∈ range (orgN 2) ∧
          rP ha hb e.2 ∈ range (orgN 2) := by
        intro e he
        obtain ⟨e₀, he₀, rfl⟩ := mem_unf_sides.1 he
        obtain ⟨h5, h6, h7, h8⟩ := hend e₀ he₀
        rcases orientSide_or (i : ℂ ≃ₗᵢ[ℝ] ℂ) e₀ with h | h <;> rw [h]
        · exact ⟨key _ h5 h6, key _ h7 h8⟩
        · exact ⟨key _ h7 h8, key _ h5 h6⟩
      rcases hq with (hq | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
      · simp [Table.unfolding] at hq
      · exact (h4 e he).1
      · exact (h4 e he).2
    exact ((rP_cont ha hb).tendsto q).mono_left nhdsWithin_le_nhds |>.mono_right
      (nhds_le_nhdsSet hq')
  surj x hx := by
    obtain ⟨z', hz'⟩ := (torMap (rectG ha hb)).surj x
    have h0 : (rs a b : ℂ) ≠ 0 := by exact_mod_cast (rs_pos ha hb).ne'
    have hz : rP ha hb (z' / rs a b) = x := by rw [rP, mul_div_cancel₀ _ h0, hz']
    set z := z' / rs a b
    -- reduce to `[-a, a] × [-b, b]`
    have hred : ∀ {c : ℝ}, 0 < c → ∀ y : ℝ, ∃ (n : ℤ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
        ∃ r, 0 ≤ r ∧ r ≤ c ∧ σ * r = y + 2 * c * n := fun {c} hc y => by
      have h1 := abs_sub_round (y / (2 * c))
      have h2 : |y + 2 * c * (-round (y / (2 * c)) : ℤ)| ≤ c := by
        have h3 : y + 2 * c * (-round (y / (2 * c)) : ℤ) =
            2 * c * (y / (2 * c) - round (y / (2 * c))) := by push_cast; field_simp; ring
        rw [h3, abs_mul, abs_of_pos (by positivity : 0 < 2 * c)]
        nlinarith
      refine ⟨-round (y / (2 * c)), ?_⟩
      rcases le_total 0 (y + 2 * c * (-round (y / (2 * c)) : ℤ)) with h4 | h4
      · exact ⟨1, Or.inl rfl, _, abs_nonneg _, h2, by rw [abs_of_nonneg h4, one_mul]⟩
      · exact ⟨-1, Or.inr rfl, _, abs_nonneg _, h2, by rw [abs_of_nonpos h4]; ring⟩
    obtain ⟨m, σ, hσ, r, r1, r2, r3⟩ := hred ha z.re
    obtain ⟨n, τ, hτ, t, t1, t2, t3⟩ := hred hb z.im
    obtain ⟨g, hg⟩ := exists_signs ha hb hσ hτ
    have hgq : rP ha hb ((g : ℂ ≃ₗᵢ[ℝ] ℂ) ⟨r, t⟩) = x := by
      rw [← hz, eq_comm, rP_eq, hg]; exact ⟨m, n, r3, t3⟩
    by_cases hin : (0 < r ∧ r < a) ∧ 0 < t ∧ t < b
    · exact Or.inl ⟨g, _, ⟨⟨⟨r, t⟩, hin, rfl⟩, by simp [Table.unfolding]⟩, hgq⟩
    · right
      have hon : OnSide a b ⟨r, t⟩ := by
        by_contra hoff
        refine hx ?_
        have hr' : r = 0 ∨ r = a := by
          by_contra h; push Not at h
          have h1 : 0 < r := lt_of_le_of_ne r1 h.1.symm
          have h2 : r < a := lt_of_le_of_ne r2 h.2
          by_cases ht : t = 0 ∨ t = b
          · exact hoff (Or.inl ⟨⟨h1, h2⟩, ht⟩)
          · push Not at ht
            exact hin ⟨⟨h1, h2⟩, lt_of_le_of_ne t1 ht.1.symm, lt_of_le_of_ne t2 ht.2⟩
        have ht' : t = 0 ∨ t = b := by
          by_contra h; push Not at h
          exact hoff (Or.inr ⟨hr', lt_of_le_of_ne t1 h.1.symm, lt_of_le_of_ne t2 h.2⟩)
        rw [← hgq, rP_mark, hg]
        have h3 : ∀ {r c σ : ℝ}, (σ = 1 ∨ σ = -1) → (c = 0 ∨ c = r) → ∃ m : ℤ, σ * c = r * m := by
          rintro r c σ (rfl | rfl) (rfl | rfl)
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
          · exact ⟨0, by simp⟩
          · exact ⟨-1, by simp⟩
        obtain ⟨m, hm⟩ := h3 hσ hr'
        obtain ⟨n, hn⟩ := h3 hτ ht'
        exact ⟨m, n, hm, hn⟩
      obtain ⟨e, he, hqe⟩ := exists_side ha hb hon
      have he' := (mem_unf_sides (g := g)).2 ⟨e, he, rfl⟩
      have hp := (openSegment_orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) e _).2 ⟨_, hqe, rfl⟩
      obtain ⟨ε, h⟩ := rect_sideDisc ha hb g he' hp
        (u := (g : ℂ ≃ₗᵢ[ℝ] ℂ) (⟨r, t⟩ - ⟨a / 2, b / 2⟩)) ⟨1, one_pos, fun s h0 h1 => by
          refine ⟨⟨r, t⟩ - s • (⟨r, t⟩ - ⟨a / 2, b / 2⟩), ?_, by
            rw [map_sub, LinearIsometryEquiv.map_smul]⟩
          rw [mem_rect]
          simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
          have a1 := mul_nonneg r1 (sub_nonneg.2 h1.le)
          have a2 := mul_nonneg t1 (sub_nonneg.2 h1.le)
          have a3 := mul_nonneg (sub_nonneg.2 r2) (sub_nonneg.2 h1.le)
          have a4 := mul_nonneg (sub_nonneg.2 t2) (sub_nonneg.2 h1.le)
          have a5 := mul_pos ha h0
          have a6 := mul_pos hb h0
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
      exact ⟨g, _, _, _, ε, _, h, by simp only [add_zero]; exact hgq⟩

/-! ### Theorem 1.4 for the rectangle -/

/-- **Theorem 1.4 with its constant for the rectangle** (tex 324–331, 360–363, 5603–5613), from
Theorem 1.3 for its unfolding.  `ν` is the invariant probability measure on the orbit
`SL(2, ℝ)/SL(2, ℤ)` of `X_Q = torTSN (rectG ha hb) 2` (`rect_laid`), `c_cyl(ν) = 6/π²`, and
`N_Q(R)/R² → C_Q = π c_cyl(ν) / (|G_Q|² area Q) = 3/(8πab)`. -/
theorem theorem_1_4_rect (ha : 0 < a) (hb : 0 < b) : ∃ ν : Measure Haar.Lat,
    IsProbabilityMeasure ν ∧ (∀ g : SL(2, ℝ), MeasurePreserving (g • ·) ν ν) ∧
    CylAsymptotics ν (torCylN 2) (rectG ha hb : Haar.Lat) ∧
    ccyl ν (torCylN 2) = ENNReal.ofReal (6 / π ^ 2) ∧
    (∀ R, ((Table.rect a b).billiard.familiesUpTo R).Finite) ∧
    Tendsto (fun R => ((Table.rect a b).N R : ℝ) / R ^ 2) atTop
      (𝓝 (CQ (Table.rect a b) (ccyl ν (torCylN 2)))) ∧
    CQ (Table.rect a b) (ccyl ν (torCylN 2)) = 3 / (8 * π * a * b) := by
  obtain ⟨ν, h1, h2, h3, h4⟩ := theorem_1_3_two_torsion
  have hQ := Table.rect_isPolygonalDomain a b ha hb
  have hr := Table.rect_isRational a b ha hb
  have : Finite (Table.rect a b).reflGroup := hr.to_subtype
  obtain ⟨h5, -, h6⟩ := theorem_1_4_constant (Table.rect a b) hQ hr (h3 (rectG ha hb)) fun R _ => by
    rw [(rect_laid ha hb).count_eq R, torCylN_coe, groupOrder_rect ha hb, area_rect ha hb]
    congr 1
    unfold rs; push_cast; rw [div_eq_inv_mul]
  exact ⟨ν, h1, h2, h3 _, h4, h5, h6, by rw [h4, CQ_rect ha hb]⟩

end Sat18Cnt
end RationalBilliards
