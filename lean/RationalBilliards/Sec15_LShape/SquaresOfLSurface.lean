/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.SquaresUnderMoves
import RationalBilliards.Sec15_LShape.LSurfacePeriods
import RationalBilliards.Sec15_LShape.LSurfaceDeformation

/-!
# The squares of an L-shaped surface

`D` is an L-shaped surface (`PolySystem.Dims`: three rectangles with opposite sides glued), and a
diagonal map `diag(x, y)` takes its columns to the widths `1`, `w - 1` and its rows to the heights
`1`, `k`.

* `exists_torM_L`: the position in the rectangles gives a map of the surface to the torus `ℂ/ℤ[i]`,
  twisted by the diagonal map;
* `conj_of_cells`: squares on a surface that are seen in coordinates are all the squares;
* **`conj_L`**: the squares are those of the two-cylinder surface `S2(1, w, 0, 0, k, 1)`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics Function Equiv
open scoped Manifold

namespace RationalBilliards
namespace OneH2

open Sec13 Sat12Com Sat13 Sat18 Sat19 Sat20 PolySystem

/-- (D) the closed unit square without its corners -/
def Qo : Set ℂ := {z | z ∈ Dm ∧ z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1}

lemma convex_qo : Convex ℝ Qo := by
  intro z hz w hw s t hs ht hst
  have h1 := convex_Icc (0 : ℝ) 1 hz.2.1 hw.2.1 hs ht hst
  have h2 := convex_Icc (0 : ℝ) 1 hz.2.2 hw.2.2 hs ht hst
  exact ⟨convex_dm hz.1 hw.1 hs ht hst, by simpa using h1, by simpa using h2⟩

section Cells

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ} {F : S₀ → T}

/-- **squares seen in coordinates are all the squares** -/
theorem conj_of_cells (H : TorMap a F) (P : Pre F) {C : Type} [Nonempty C] {r u : Perm C}
    {φ : C → ℂ → S₀} (hc : ∀ c, ContinuousOn (φ c) Qo) (hF : ∀ c, ∀ z ∈ Qo, F (φ c z) = q z)
    (hr : ∀ c, φ c ⟨1, 1 / 2⟩ = φ (r c) ⟨0, 1 / 2⟩) (hu : ∀ c, φ c ⟨1 / 2, 1⟩ = φ (u c) ⟨1 / 2, 0⟩)
    (hi : ∀ c c', φ c ctr = φ c' ctr → c = c') : ∃ e : C ≃ P.I, Sq.Conj r u P.r P.u e := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural a
  have m0 : ctr ∈ Qo := ⟨ctr_mem, by norm_num [ctr], by norm_num [ctr]⟩
  have m1 : (⟨1, 1 / 2⟩ : ℂ) ∈ Qo := ⟨by rw [mem_dm]; norm_num, by norm_num, by norm_num⟩
  have m2 : (⟨0, 1 / 2⟩ : ℂ) ∈ Qo := ⟨by rw [mem_dm]; norm_num, by norm_num, by norm_num⟩
  have m3 : (⟨1 / 2, 1⟩ : ℂ) ∈ Qo := ⟨by rw [mem_dm]; norm_num, by norm_num, by norm_num⟩
  have m4 : (⟨1 / 2, 0⟩ : ℂ) ∈ Qo := ⟨by rw [mem_dm]; norm_num, by norm_num, by norm_num⟩
  have h1 : ∀ c, ∃ i, ∀ z ∈ Qo, P.J i z = φ c z := fun c => by
    obtain ⟨i, h1⟩ := P.ex ctr ctr_mem (φ c ctr) (hF c _ m0)
    exact ⟨i, H.lift_unique h𝓛 convex_qo.isPreconnected ((P.cont i).mono fun z hz => hz.1) (hc c)
      (fun z hz => by rw [P.proj i z hz.1, hF c z hz])
      (fun z hz => by rw [P.proj i z hz.1]; exact dm_ne hz.1) m0 h1⟩
  choose f hf using h1
  have hfr : ∀ c, f (r c) = P.r (f c) := fun c => by
    refine P.uniq _ _ _ m2.1 ?_
    have e : (⟨0, 1 / 2⟩ + 1 : ℂ) = ⟨1, 1 / 2⟩ := Complex.ext (by simp) (by simp)
    rw [hf _ _ m2, ← hr, ← hf _ _ m1, ← P.right _ _ m2.1 (e ▸ m1.1), e]
  have hfu : ∀ c, f (u c) = P.u (f c) := fun c => by
    refine P.uniq _ _ _ m4.1 ?_
    have e : (⟨1 / 2, 0⟩ + Complex.I : ℂ) = ⟨1 / 2, 1⟩ := Complex.ext (by simp) (by simp)
    rw [hf _ _ m4, ← hu, ← hf _ _ m3, ← P.up _ _ m4.1 (e ▸ m3.1), e]
  have hfi : Injective f := fun c c' h => hi c c' (by rw [← hf _ _ m0, ← hf _ _ m0, h])
  have hfs : Surjective f := fun j => by
    obtain ⟨c₀⟩ := ‹Nonempty C›
    refine P.conn H h𝓛 (A := range f) (fun i => ?_) (fun i => ?_) (mem_range_self c₀) j
    · refine ⟨fun ⟨c, hc⟩ => ⟨r⁻¹ c, P.r.injective ?_⟩, fun ⟨c, hc⟩ => ⟨r c, by rw [hfr, hc]⟩⟩
      rw [← hfr, Sq.ai, hc]
    · refine ⟨fun ⟨c, hc⟩ => ⟨u⁻¹ c, P.u.injective ?_⟩, fun ⟨c, hc⟩ => ⟨u c, by rw [hfu, hc]⟩⟩
      rw [← hfu, Sq.ai, hc]
  exact ⟨Equiv.ofBijective f ⟨hfi, hfs⟩, hfr, hfu⟩

end Cells

section L

variable {D : Dims} {x y : ℝ} {w k : ℕ}

/-- (D) the diagonal map takes the L to the integer L with columns `1`, `w - 1`, rows `1`, `k` -/
structure Fits (D : Dims) (x y : ℝ) (w k : ℕ) : Prop where
  hx : 0 < x
  hy : 0 < y
  hw : 1 < w
  hk : 0 < k
  a0 : D.a₀ * x = 1
  a1 : D.a₁ * x = w - 1
  b0 : D.b₀ * y = 1
  b1 : D.b₁ * y = k

/-- (D) the diagonal map -/
noncomputable def dg (x y : ℝ) : ℂ →L[ℝ] ℂ := lm !![x, 0; 0, y]

lemma dg_apply (x y : ℝ) (z : ℂ) : dg x y z = ⟨x * z.re, y * z.im⟩ :=
  Complex.ext (by simp [dg, lm_re]) (by simp [dg, lm_im])

lemma Fits.wd (h : Fits D x y w k) (i : Fin 3) : ∃ n : ℤ, x * D.wd i = n := by
  fin_cases i
  · exact ⟨1, by simp [Dims.wd]; linarith [h.a0]⟩
  · exact ⟨w - 1, by simp [Dims.wd]; linarith [h.a1]⟩
  · exact ⟨1, by simp [Dims.wd]; linarith [h.a0]⟩

lemma Fits.hg (h : Fits D x y w k) (i : Fin 3) : ∃ n : ℤ, y * D.hg i = n := by
  fin_cases i
  · exact ⟨1, by simp [Dims.hg]; linarith [h.b0]⟩
  · exact ⟨1, by simp [Dims.hg]; linarith [h.b0]⟩
  · exact ⟨k, by simp [Dims.hg]; linarith [h.b1]⟩

lemma Fits.shd (h : Fits D x y w k) (i : Fin 3) (j : Fin 4) : q (dg x y (D.shd i j)) = 0 := by
  rw [q_eq_zero]
  fin_cases j
  · obtain ⟨n, hn⟩ := h.hg (Three.nx i 0)
    exact ⟨0, n, by rw [dg_apply]; exact Complex.ext (by simp [Dims.shd]) (by simp [Dims.shd, hn])⟩
  · obtain ⟨n, hn⟩ := h.wd i
    exact ⟨-n, 0, by rw [dg_apply]; exact Complex.ext (by simp [Dims.shd, hn]) (by simp [Dims.shd])⟩
  · obtain ⟨n, hn⟩ := h.hg i
    exact ⟨0, -n, by rw [dg_apply]; exact Complex.ext (by simp [Dims.shd]) (by simp [Dims.shd, hn])⟩
  · obtain ⟨n, hn⟩ := h.wd (Three.nx i 3)
    exact ⟨n, 0, by rw [dg_apply]; exact Complex.ext (by simp [Dims.shd, hn]) (by simp [Dims.shd])⟩

/-- **the position as a map to the torus** -/
theorem exists_torM_L (h : Fits D x y w k) : ∃ G : D.Sf → T, TorM D.trans (dg x y) G ∧
    ∀ i, ∀ z ∈ closure (D.surf.piece i), G (Jm D.geoSys D.zero i z) = q (dg x y z) := by
  let G : D.Sf → T := Quot.lift (fun p : Pt D.surf => q (dg x y p.2.1)) (by
    rintro ⟨i, z, hz⟩ ⟨j, w, hw⟩ ⟨e, he, -, h2⟩
    obtain ⟨l, rfl⟩ := D.mem_sides.1 he
    have h3 : w = z + D.surf.shift i (D.s i l) := congrArg Prod.snd h2
    change q (dg x y z) = q (dg x y w)
    rw [h3, Dims.shift_s, map_add, map_add, h.shd, add_zero])
  have hG : ∀ p : Pt D.surf, G (prj p) = q (dg x y p.2.1) := fun p => rfl
  have hJ : ∀ i, ∀ z ∈ closure (D.surf.piece i), G (Jm D.geoSys D.zero i z) = q (dg x y z) :=
    fun i z hz => by rw [jm_eq hz]; rfl
  refine ⟨G, ⟨fun i => ?_, fun v => ?_⟩, hJ⟩
  · have h1 : Cn D.surf 0 (D.s 0 0).1 := ⟨_, D.s_mem _ _, Or.inl rfl⟩
    rw [Subsingleton.elim i 0, ← D.one.jm_cn h1, hJ _ _ (h1.mem D.geoSys)]
    have h2 : (D.s 0 0).1 = 0 := rfl
    rw [h2, map_zero, map_zero]
  · have hC := D.geoSys.isConeChart v
    refine loc_of_near ⟨fun y => D.geoSys.cht v y ^ D.geoSys.order v, ?_, ?_⟩
    · filter_upwards [(D.geoSys.cht v).open_source.mem_nhds hC.mem] with y hy
      have h1 := isPrimAt_iff.1
        (D.geoSys.isPrimAt_dev D.zero_spec.1 D.zero_order.1 D.zero_order.2 y)
      have h2 := D.geoSys.atl.compat v y y hy (D.geoSys.atl.mem y)
      have h3 := HD.outer (φ := fun z : ℂ => z + (D.geoSys.cht v y ^ D.geoSys.order v -
        D.geoSys.atl.dev y y)) ((hasFDerivAt_id (𝕜 := ℝ) _).add_const _) h1
      refine (h3.congr ?_ : HD _ ((ContinuousLinearMap.id ℝ ℂ).comp _) y)
      filter_upwards [h2] with w hw
      change D.geoSys.cht v w ^ D.geoSys.order v - D.geoSys.cht y w ^ D.geoSys.order y =
        D.geoSys.cht v y ^ D.geoSys.order v - D.geoSys.cht y y ^ D.geoSys.order y at hw
      change D.geoSys.cht v w ^ D.geoSys.order v = D.geoSys.cht y w ^ D.geoSys.order y +
        (D.geoSys.cht v y ^ D.geoSys.order v - D.geoSys.cht y y ^ D.geoSys.order y)
      linear_combination hw
    · filter_upwards [(D.geoSys.cht v).open_source.mem_nhds hC.mem] with y hy
      obtain ⟨p, rfl⟩ := mk_surjective y
      obtain ⟨p', rfl, h1, h2⟩ := (hC.mem_iff p).1 hy
      have h3 := hC.pow p p' rfl h1 h2
      have h4 : D.geoSys.cht (prj p') (prj p') ^ D.geoSys.order (prj p') = 0 :=
        (congrArg (· ^ D.geoSys.order (prj p')) hC.centre).trans (zero_pow hC.ne)
      have h5 : q (dg x y p.2.1) = q (dg x y p'.2.1) + q (dg x y (p.2.1 - p'.2.1 - 0)) := by
        rw [sub_zero, map_sub, map_sub]; abel
      exact h5.trans (congrArg (fun t => q (dg x y p'.2.1) + q (dg x y t))
        (congrArg₂ (· - ·) h3 h4).symm)

/-- across the right side -/
lemma jm_right (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 (D.hg i)) :
    Jm D.geoSys D.zero i ⟨D.wd i, t⟩ = Jm D.geoSys D.zero (Three.nx i 1) ⟨0, t⟩ := by
  have h1 : (⟨D.wd i, t⟩ : ℂ) ∈ segment ℝ (D.s i 1).1 (D.s i 1).2 := by
    have := D.hg_pos i
    refine ⟨1 - t / D.hg i, t / D.hg i, by rw [sub_nonneg, div_le_one this]; exact ht.2,
      div_nonneg ht.1 this.le, by ring, Complex.ext ?_ ?_⟩
    · simp [Dims.s]; ring
    · simp [Dims.s]; field_simp
  have h2 := jm_glue (H := D.geoSys) (p₀ := D.zero) (D.s_mem i 1) h1
  rw [Dims.next_s, Dims.shift_s] at h2
  rw [h2]; congr 1
  exact Complex.ext (by simp [Dims.shd]) (by simp [Dims.shd])

/-- across the upper side -/
lemma jm_up (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 (D.wd i)) :
    Jm D.geoSys D.zero i ⟨t, D.hg i⟩ = Jm D.geoSys D.zero (Three.nx i 2) ⟨t, 0⟩ := by
  have h1 : (⟨t, D.hg i⟩ : ℂ) ∈ segment ℝ (D.s i 2).1 (D.s i 2).2 := by
    have := D.wd_pos i
    refine ⟨t / D.wd i, 1 - t / D.wd i, div_nonneg ht.1 this.le,
      by rw [sub_nonneg, div_le_one this]; exact ht.2, by ring, Complex.ext ?_ ?_⟩
    · simp [Dims.s]; field_simp
    · simp [Dims.s]; ring
  have h2 := jm_glue (H := D.geoSys) (p₀ := D.zero) (D.s_mem i 2) h1
  rw [Dims.next_s, Dims.shift_s] at h2
  rw [h2]; congr 1
  exact Complex.ext (by simp [Dims.shd]) (by simp [Dims.shd])

/-- (D) the rectangle of a square of `S2(1, w, 0, 0, k, 1)` -/
def pc (c : Sq.Sq2 1 w k 1) : Fin 3 := if c.1.1.1 = 0 then 2 else if c.1.1.1 = 1 then 0 else 1

/-- (D) the coordinate of the left side of the square -/
def cx (c : Sq.Sq2 1 w k 1) : ℕ := c.1.1.1 - 2

/-- (D) the coordinates in a square -/
noncomputable def cell (x y : ℝ) (c : Sq.Sq2 1 w k 1) (z : ℂ) : ℂ :=
  ⟨(cx c + z.re) / x, (c.1.2 + z.im) / y⟩

/-- the three kinds of squares -/
lemma cell_cases (c : Sq.Sq2 1 w k 1) :
    (c.1.1.1 = 0 ∧ c.1.2 < k ∧ pc c = 2 ∧ cx c = 0) ∨
    (c.1.1.1 = 1 ∧ c.1.2 = 0 ∧ pc c = 0 ∧ cx c = 0) ∨
    (2 ≤ c.1.1.1 ∧ c.1.1.1 ≤ w ∧ c.1.2 = 0 ∧ pc c = 1 ∧ cx c = c.1.1.1 - 2) := by
  obtain ⟨⟨⟨n, hn⟩, j⟩, hj⟩ := c
  have hj : j < if n < 1 then k else 1 := hj
  simp only [pc, cx]
  by_cases h0 : n = 0
  · subst h0; simp at hj ⊢; exact hj
  · by_cases h1 : n = 1
    · subst h1; simp at hj ⊢; exact hj
    · have h2 : ¬ n < 1 := by omega
      rw [ite_eq_right h2] at hj
      refine Or.inr (Or.inr ⟨by omega, by omega, by omega, ?_, by trivial⟩)
      change (if n = 0 then (2 : Fin 3) else if n = 1 then 0 else 1) = 1
      rw [ite_eq_right h0, ite_eq_right h1]

lemma cell_mem (h : Fits D x y w k) (c : Sq.Sq2 1 w k 1) {z : ℂ} (h1 : z.re ∈ Icc (0 : ℝ) 1)
    (h2 : z.im ∈ Icc (0 : ℝ) 1) : cell x y c z ∈ closure (D.surf.piece (pc c)) := by
  have hx := h.hx; have hy := h.hy
  rw [Dims.mem_cl]
  have e1 : ∀ i, D.wd i = x * D.wd i / x := fun i => by field_simp
  have e2 : ∀ i, D.hg i = y * D.hg i / y := fun i => by field_simp
  rw [e1, e2]
  refine ⟨⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) h1.1) hx.le,
    div_le_div_of_nonneg_right ?_ hx.le⟩, div_nonneg (add_nonneg (Nat.cast_nonneg _) h2.1) hy.le,
    div_le_div_of_nonneg_right ?_ hy.le⟩
  · rcases cell_cases c with ⟨-, -, a, b⟩ | ⟨-, -, a, b⟩ | ⟨b0, b1, -, a, b⟩
    · rw [a, b]; change _ ≤ x * D.a₀; rw [mul_comm, h.a0]; simpa using h1.2
    · rw [a, b]; change _ ≤ x * D.a₀; rw [mul_comm, h.a0]; simpa using h1.2
    · rw [a, b]; change _ ≤ x * D.a₁; rw [mul_comm, h.a1]
      have : ((c.1.1.1 - 2 : ℕ) : ℝ) + 2 ≤ w := by exact_mod_cast (by omega)
      linarith [h1.2]
  · rcases cell_cases c with ⟨-, b, a, -⟩ | ⟨-, b, a, -⟩ | ⟨-, -, b, a, -⟩
    · rw [a]; change _ ≤ y * D.b₁; rw [mul_comm, h.b1]
      have : (c.1.2 : ℝ) + 1 ≤ k := by exact_mod_cast b
      linarith [h2.2]
    · rw [a, b]; change _ ≤ y * D.b₀; rw [mul_comm, h.b0]; simpa using h2.2
    · rw [a, b]; change _ ≤ y * D.b₀; rw [mul_comm, h.b0]; simpa using h2.2

lemma cell_inner (h : Fits D x y w k) (c : Sq.Sq2 1 w k 1) :
    cell x y c ctr ∈ D.surf.piece (pc c) := by
  have hx := h.hx; have hy := h.hy
  have e1 : ∀ i, D.wd i = x * D.wd i / x := fun i => by field_simp
  have e2 : ∀ i, D.hg i = y * D.hg i / y := fun i => by field_simp
  have h1 := cell_mem h c (z := ⟨1, 1⟩) (by simp) (by simp)
  rw [Dims.mem_cl] at h1
  change cell x y c ctr ∈ Ioo 0 (D.wd _) ×ℂ Ioo 0 (D.hg _)
  have h3 : (0 : ℝ) ≤ cx c := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ c.1.2 := Nat.cast_nonneg _
  refine ⟨⟨?_, lt_of_lt_of_le ?_ h1.1.2⟩, ?_, lt_of_lt_of_le ?_ h1.2.2⟩
  · exact div_pos (add_pos_of_nonneg_of_pos h3 (by norm_num [ctr])) hx
  · exact div_lt_div_of_pos_right (by norm_num [ctr]) hx
  · exact div_pos (add_pos_of_nonneg_of_pos h4 (by norm_num [ctr])) hy
  · exact div_lt_div_of_pos_right (by norm_num [ctr]) hy

lemma q_cell (h : Fits D x y w k) (c : Sq.Sq2 1 w k 1) (z : ℂ) :
    q (dg x y (cell x y c z)) = q z := by
  have hx := h.hx.ne'; have hy := h.hy.ne'
  refine q_eq.2 ⟨cx c, c.1.2, ?_⟩
  rw [dg_apply]
  refine Complex.ext ?_ ?_
  · simp [cell]; field_simp; ring
  · simp [cell]; field_simp; ring

/-- the right neighbours -/
lemma cell_right (h : Fits D x y w k) (hw : 1 < w) (c : Sq.Sq2 1 w k 1) :
    Jm D.geoSys D.zero (pc c) (cell x y c ⟨1, 1 / 2⟩) =
      Jm D.geoSys D.zero (pc (Sq.r2 one_pos hw k 1 c))
        (cell x y (Sq.r2 one_pos hw k 1 c) ⟨0, 1 / 2⟩) := by
  have hx := h.hx; have hy := h.hy
  have hr1 : (Sq.r2 one_pos hw k 1 c).1.1.1 = Sq.f2 1 w c.1.1.1 := rfl
  have hr2 : (Sq.r2 one_pos hw k 1 c).1.2 = c.1.2 := rfl
  have hm := cell_mem h c (z := ⟨1, 1 / 2⟩) (by simp) (by norm_num)
  rw [Dims.mem_cl] at hm
  set c' := Sq.r2 one_pos hw k 1 c
  have hgl : (cell x y c ⟨1, 1 / 2⟩).re = D.wd (pc c) → Three.nx (pc c) 1 = pc c' → cx c' = 0 →
      Jm D.geoSys D.zero (pc c) (cell x y c ⟨1, 1 / 2⟩) =
        Jm D.geoSys D.zero (pc c') (cell x y c' ⟨0, 1 / 2⟩) := fun h1 h2 h3 => by
    have := jm_right (D := D) (pc c) hm.2
    rw [← h1, h2] at this
    refine this.trans ?_
    congr 1
    exact Complex.ext (by simp [cell, h3]) (by simp [cell, hr2])
  rcases cell_cases c with ⟨a, -, b, d⟩ | ⟨a, -, b, d⟩ | ⟨a0, a1, -, b, d⟩
  · have e1 : c'.1.1.1 = 0 := by rw [hr1, a]; simp [Sq.f2]
    refine hgl ?_ ?_ (by rw [cx, e1])
    · rw [b]; change ((cx c : ℝ) + 1) / x = D.a₀; rw [d]
      rw [div_eq_iff hx.ne', h.a0]; simp
    · rw [b, pc, e1]; rfl
  · have e1 : c'.1.1.1 = 2 := by
      rw [hr1, a, Sq.f2]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine hgl ?_ ?_ (by rw [cx, e1])
    · rw [b]; change ((cx c : ℝ) + 1) / x = D.a₀; rw [d]
      rw [div_eq_iff hx.ne', h.a0]; simp
    · rw [b, pc, e1]; rfl
  · by_cases hl : c.1.1.1 = w
    · have e1 : c'.1.1.1 = 1 := by
        rw [hr1, hl, Sq.f2]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      refine hgl ?_ ?_ (by rw [cx, e1])
      · rw [b]; change ((cx c : ℝ) + 1) / x = D.a₁; rw [d]
        rw [div_eq_iff hx.ne', h.a1]
        have : ((c.1.1.1 - 2 : ℕ) : ℝ) + 2 = w := by exact_mod_cast (by omega)
        linarith
      · rw [b, pc, e1]; rfl
    · have e1 : c'.1.1.1 = c.1.1.1 + 1 := by
        rw [hr1, Sq.f2]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have e2 : pc c' = pc c := by
        rw [b, pc, e1, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [e2]; congr 1
      refine Complex.ext ?_ ?_
      · change ((cx c : ℝ) + 1) / x = ((cx c' : ℝ) + 0) / x
        have : cx c' = cx c + 1 := by rw [cx, e1, d]; omega
        rw [this]; push_cast; ring
      · simp [cell, hr2]

/-- the upper neighbours -/
lemma cell_up (h : Fits D x y w k) (hw : 1 < w) (hk : 0 < k) (c : Sq.Sq2 1 w k 1) :
    Jm D.geoSys D.zero (pc c) (cell x y c ⟨1 / 2, 1⟩) =
      Jm D.geoSys D.zero (pc (Sq.u2 hw one_pos (one_pos.trans hw) hk one_pos c))
        (cell x y (Sq.u2 hw one_pos (one_pos.trans hw) hk one_pos c) ⟨1 / 2, 0⟩) := by
  have hx := h.hx; have hy := h.hy
  have hm := cell_mem h c (z := ⟨1 / 2, 1⟩) (by norm_num) (by simp)
  rw [Dims.mem_cl] at hm
  set c' := Sq.u2 hw one_pos (one_pos.trans hw) hk one_pos c with hc'
  have hu1 : c.1.2 + 1 < Sq.ht2 1 k 1 c.1.1 → c'.1.1.1 = c.1.1.1 ∧ c'.1.2 = c.1.2 + 1 :=
      fun hl => by
    have : c' = ⟨(c.1.1, c.1.2 + 1), hl⟩ := dite_eq_left hl
    rw [this]; exact ⟨rfl, rfl⟩
  have hu2 : ¬ c.1.2 + 1 < Sq.ht2 1 k 1 c.1.1 →
      c'.1.1.1 = Sq.t2 1 w 0 0 c.1.1.1 ∧ c'.1.2 = 0 := fun hl => by
    have : c' = ⟨(Sq.T2 hw one_pos (one_pos.trans hw) c.1.1, 0),
      Sq.ht2_pos hk one_pos _⟩ := dite_eq_right hl
    rw [this]; exact ⟨rfl, rfl⟩
  have hgl : (cell x y c ⟨1 / 2, 1⟩).im = D.hg (pc c) → Three.nx (pc c) 2 = pc c' → c'.1.2 = 0 →
      cx c' = cx c → Jm D.geoSys D.zero (pc c) (cell x y c ⟨1 / 2, 1⟩) =
        Jm D.geoSys D.zero (pc c') (cell x y c' ⟨1 / 2, 0⟩) := fun h1 h2 h3 h4 => by
    have := jm_up (D := D) (pc c) hm.1
    rw [← h1, h2] at this
    refine this.trans ?_
    congr 1
    exact Complex.ext (by simp [cell, h4]) (by simp [cell, h3])
  rcases cell_cases c with ⟨a, a', b, d⟩ | ⟨a, a', b, d⟩ | ⟨a0, a1, a', b, d⟩
  · have hh : Sq.ht2 1 k 1 c.1.1 = k := by simp [Sq.ht2, a]
    rw [hh] at hu1 hu2
    by_cases hl : c.1.2 + 1 < k
    · obtain ⟨e1, e2⟩ := hu1 hl
      have e3 : pc c' = pc c := by simp only [pc, e1]
      rw [e3]; congr 1
      refine Complex.ext (by simp [cell, cx, e1]) ?_
      change ((c.1.2 : ℝ) + 1) / y = ((c'.1.2 : ℝ) + 0) / y
      rw [e2]; push_cast; ring
    · obtain ⟨e1, e2⟩ := hu2 hl
      rw [a] at e1
      have e1 : c'.1.1.1 = 1 := by rw [e1]; simp [Sq.t2]
      refine hgl ?_ ?_ e2 (by rw [d, cx, e1])
      · rw [b]; change ((c.1.2 : ℝ) + 1) / y = D.b₁
        rw [div_eq_iff hy.ne', h.b1]
        exact_mod_cast (by omega : c.1.2 + 1 = k)
      · rw [b, pc, e1]; rfl
  · have hh : Sq.ht2 1 k 1 c.1.1 = 1 := by simp [Sq.ht2, a]
    rw [hh] at hu2
    obtain ⟨e1, e2⟩ := hu2 (by omega)
    rw [a] at e1
    have e1 : c'.1.1.1 = 0 := by rw [e1]; simp [Sq.t2]
    refine hgl ?_ ?_ e2 (by rw [d, cx, e1])
    · rw [b]; change ((c.1.2 : ℝ) + 1) / y = D.b₀
      rw [div_eq_iff hy.ne', h.b0, a']; simp
    · rw [b, pc, e1]; rfl
  · have hh : Sq.ht2 1 k 1 c.1.1 = 1 := by
      unfold Sq.ht2; exact ite_eq_right (by omega)
    rw [hh] at hu2
    obtain ⟨e1, e2⟩ := hu2 (by omega)
    have e1 : c'.1.1.1 = c.1.1.1 := by
      rw [e1]; simp only [Sq.t2]
      split_ifs <;> omega
    refine hgl ?_ ?_ e2 (by simp only [cx, e1])
    · rw [b]; change ((c.1.2 : ℝ) + 1) / y = D.b₀
      rw [div_eq_iff hy.ne', h.b0, a']; simp
    · have e3 : pc c' = pc c := by simp only [pc, e1]
      rw [e3, b]; rfl

/-- **the squares of the L are those of the surface `S2(1, w, 0, 0, k, 1)`** -/
theorem conj_L (h : Fits D x y w k) (hw : 1 < w) (hk : 0 < k)
    {b : TranslationStructure D.Sf D.zero (![2] : Fin 1 → ℕ)} {F : D.Sf → T} (H : TorMap b F)
    (P : Pre F) (f : D.Sf ≃ₜ D.Sf) (hF : ∀ i, ∀ z ∈ closure (D.surf.piece i),
      F (f (Jm D.geoSys D.zero i z)) = q (dg x y z)) :
    ∃ e : Sq.Sq2 1 w k 1 ≃ P.I, Sq.Conj (Sq.r2 one_pos hw k 1)
      (Sq.u2 hw one_pos (one_pos.trans hw) hk one_pos) P.r P.u e := by
  have hne : Nonempty (Sq.Sq2 1 w k 1) :=
    ⟨⟨(⟨0, by omega⟩, 0), Sq.ht2_pos hk one_pos _⟩⟩
  refine conj_of_cells H P (φ := fun c z => f (Jm D.geoSys D.zero (pc c) (cell x y c z)))
    (fun c => ?_) (fun c z hz => ?_) (fun c => congrArg f (cell_right h hw c))
    (fun c => congrArg f (cell_up h hw hk c)) fun c c' hcc => ?_
  · refine f.continuous.comp_continuousOn ((jm_cont (pc c)).comp ?_ fun z hz =>
      cell_mem h c hz.2.1 hz.2.2)
    have h1 : cell x y c = fun z => Complex.equivRealProdCLM.symm
        ((cx c + z.re) / x, (c.1.2 + z.im) / y) := by
      funext z; exact Complex.ext (by simp [cell]) (by simp [cell])
    rw [h1]
    exact (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)).continuousOn
  · rw [hF _ _ (cell_mem h c hz.2.1 hz.2.2), q_cell h]
  · have h1 := f.injective hcc
    rw [jm_eq (subset_closure (cell_inner h c)), jm_eq (subset_closure (cell_inner h c'))] at h1
    obtain ⟨h2, h3⟩ := D.geoSys.pt_eq (cell_inner h c) _ h1
    have hx := h.hx.ne'; have hy := h.hy.ne'
    have h4 : (cx c : ℝ) = cx c' := by
      have := congrArg Complex.re h3
      simp only [cell] at this
      field_simp at this
      linarith
    have h5 : (c.1.2 : ℝ) = c'.1.2 := by
      have := congrArg Complex.im h3
      simp only [cell] at this
      field_simp at this
      linarith
    have h4 : cx c = cx c' := by exact_mod_cast h4
    have h5 : c.1.2 = c'.1.2 := by exact_mod_cast h5
    refine Subtype.ext (Prod.ext (Fin.ext ?_) h5)
    rcases cell_cases c with ⟨a, -, b, d⟩ | ⟨a, -, b, d⟩ | ⟨a0, a1, -, b, d⟩ <;>
    rcases cell_cases c' with ⟨a', -, b', d'⟩ | ⟨a', -, b', d'⟩ | ⟨a0', a1', -, b', d'⟩ <;>
    rw [b, b'] at h2 <;> omega

end L
end OneH2
end RationalBilliards
