/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C10_OneVertexSurfaces
import RationalBilliards.Strata.C07_Space
import RationalBilliards.Sec15_LShape.LSurfaceInStratum

/-!
# Construction of a stratum, 11: the surface of the L carries period coordinates of `H(2)`

`D : PolySystem.Dims` is an L with sides `a₀, a₁, b₀, b₁ > 0` (tex 5656–5658); `D.Sf` is its surface
of genus `2` with the one double zero `D.zero` and the structure `D.trans`.  Here:

* `Dims.one`: the hypotheses of `Strata/C10_OneVertexSurfaces.lean` hold;
* `Dims.span`: the bottom sides of the rectangles `0`, `1` and the left sides of the rectangles `0`,
  `2` span;
* **`Dims.exists_coord`**: there are `4` loops at the zero that generate the relative homology and
  dual closed forms with integral periods: `Coord D.zero γ θ`, with `4 = abelianPeriodDim 2 1`.

So the statements of `Strata/C07_Space.lean` hold for the space of structures on `D.Sf` without
hypotheses.  No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat18 PolySystem

/-! ### A step function -/

/-- (D) a smooth step: `0` up to `1/3` and `1` from `2/3` -/
noncomputable def bmp (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

lemma bmp_zero {t : ℝ} (h : t ≤ 1 / 3) : bmp t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma bmp_one {t : ℝ} (h : 2 / 3 ≤ t) : bmp t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma contDiff_bmp : ContDiff ℝ 1 bmp :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- near the ends of `[0, w]` the step is constant -/
lemma ev_bmp {w x : ℝ} (hw : 0 < w) (hx : x = 0 ∨ x = w) :
    ∀ᶠ y in 𝓝 x, bmp (y / w) = bmp (x / w) := by
  have hc : Continuous fun y : ℝ => y / w := continuous_id.div_const w
  rcases hx with rfl | rfl
  · have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), y / w < 1 / 3 :=
      (hc.tendsto 0).eventually (gt_mem_nhds (by simp))
    filter_upwards [h1] with y hy
    rw [bmp_zero hy.le, bmp_zero (by simp)]
  · have h1 : ∀ᶠ y in 𝓝 x, 2 / 3 < y / x :=
      (hc.tendsto x).eventually (lt_mem_nhds (by rw [div_self hw.ne']; norm_num))
    filter_upwards [h1] with y hy
    rw [bmp_one hy.le, bmp_one (by rw [div_self hw.ne']; norm_num)]

lemma bmp_int {w x : ℝ} (hw : 0 < w) (hx : x = 0 ∨ x = w) : ∃ n : ℤ, bmp (x / w) = n := by
  rcases hx with rfl | rfl
  · exact ⟨0, by rw [bmp_zero (by simp)]; simp⟩
  · exact ⟨1, by rw [bmp_one (by rw [div_self hw.ne']; norm_num)]; simp⟩

lemma end_of_comb {a b x y w : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hx : x ∈ Icc 0 w)
    (hy : y ∈ Icc 0 w) (h : a * x + b * y = 0 ∨ a * x + b * y = w) : x = 0 ∨ x = w := by
  have h1 := mul_nonneg ha.le hx.1
  have h2 := mul_nonneg hb.le hy.1
  have h3 := mul_nonneg ha.le (sub_nonneg.2 hx.2)
  have h4 := mul_nonneg hb.le (sub_nonneg.2 hy.2)
  rcases h with h | h
  · left
    have h5 : a * x = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left ha.ne'
  · right
    have h5 : a * (w - x) = 0 := by
      have : a * (w - x) + b * (w - y) = 0 := by linear_combination w * hab - h
      linarith
    linarith [(mul_eq_zero.1 h5).resolve_left ha.ne']

end Sat19

namespace PolySystem.Dims

open Sec13 Sat12Com Sat18 Sat19 Three

variable (D : Dims)

lemma cl_piece (i : Fin 3) :
    closure (D.surf.piece i) = Icc 0 (D.wd i) ×ℂ Icc 0 (D.hg i) := by
  change closure (Ioo 0 (D.wd i) ×ℂ Ioo 0 (D.hg i)) = _
  rw [Complex.closure_reProdIm, closure_Ioo (D.wd_pos i).ne, closure_Ioo (D.hg_pos i).ne]

lemma s_snd (i : Fin 3) (k : Fin 4) : (D.s i k).2 = (D.s i (k + 1)).1 := by
  fin_cases k <;> rfl

lemma cn_iff {i : Fin 3} {v : ℂ} : Cn D.surf i v ↔
    (v.re = 0 ∨ v.re = D.wd i) ∧ (v.im = 0 ∨ v.im = D.hg i) := by
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨k, rfl⟩ := D.mem_sides.1 he
    fin_cases k <;> rcases h with rfl | rfl <;> simp [Dims.s]
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact ⟨_, D.s_mem i 0, Or.inl (Complex.ext h1 h2)⟩
    · exact ⟨_, D.s_mem i 3, Or.inl (Complex.ext h1 h2)⟩
    · exact ⟨_, D.s_mem i 0, Or.inr (Complex.ext h1 h2)⟩
    · exact ⟨_, D.s_mem i 1, Or.inr (Complex.ext h1 h2)⟩

lemma cn_fst {i : Fin 3} {v : ℂ} (h : Cn D.surf i v) : ∃ k, v = (D.s i k).1 := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨k, rfl⟩ := D.mem_sides.1 he
  rcases h with h | h
  · exact ⟨k, h⟩
  · exact ⟨k + 1, h.trans (D.s_snd i k)⟩

/-- the closed rectangles without their vertices are convex -/
lemma convex_vc (i : Fin 3) : Convex ℝ (Vc D.surf i) := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simpa using hy
  rcases hb.eq_or_lt with rfl | hb
  · obtain rfl : a = 1 := by linarith
    simpa using hx
  have h1 : a • x + b • y ∈ closure (D.surf.piece i) :=
    (D.isDZ.convex i).closure hx.1 hy.1 ha.le hb.le hab
  refine (mem_vc_or h1).resolve_right fun h => (Cn.notMem (S := D.surf) (i := i) (v := x) ?_) hx
  rw [cn_iff] at h ⊢
  have hx1 := hx.1
  have hy1 := hy.1
  rw [cl_piece, Complex.mem_reProdIm] at hx1 hy1
  have e1 : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have e2 : (a • x + b • y).im = a * x.im + b * y.im := by simp
  rw [e1, e2] at h
  exact ⟨end_of_comb ha hb hab hx1.1 hy1.1 h.1, end_of_comb ha hb hab hx1.2 hy1.2 h.2⟩

/-- the L satisfies the hypotheses of `Strata/C10_OneVertexSurfaces.lean` -/
theorem one : One D.geoSys D.zero := ⟨D.zero_spec.2, D.convex_vc⟩

/-! ### The sides that span -/

/-- (D) the rectangles of the four sides -/
def Is : Fin 4 → Fin 3 := ![0, 1, 0, 2]

/-- (D) the numbers of the four sides: bottom, bottom, left, left -/
def Ks : Fin 4 → Fin 4 := ![0, 0, 3, 3]

/-- the four sides span -/
theorem span : Span D.surf Is fun j => D.s (Is j) (Ks j) := by
  intro c h1 h2 i
  have r : ∀ (i : Fin 3) (k : Fin 4), c i (D.s i (k + 1)).1 - c i (D.s i k).1 =
      c (nx i k) (D.s (nx i k) (k + 2)).1 - c (nx i k) (D.s (nx i k) (k + 2 + 1)).1 := by
    intro i k
    have h3 := h1 i _ (D.s_mem i k)
    have h4 := D.glue_s i k
    have h5 : (D.s i k).2 + D.surf.shift i (D.s i k) = (D.s (nx i k) (k + 2)).1 :=
      congrArg Prod.fst h4
    have h6 : (D.s i k).1 + D.surf.shift i (D.s i k) = (D.s (nx i k) (k + 2)).2 :=
      congrArg Prod.snd h4
    rw [h5, h6, next_s] at h3
    rwa [s_snd, s_snd] at h3
  have l0 : c 0 (D.s 0 1).1 = c 0 (D.s 0 0).1 := h2 0
  have l1 : c 1 (D.s 1 1).1 = c 1 (D.s 1 0).1 := h2 1
  have l2 : c 0 (D.s 0 0).1 = c 0 (D.s 0 3).1 := h2 2
  have l3 : c 2 (D.s 2 0).1 = c 2 (D.s 2 3).1 := h2 3
  have r00 : c 0 (D.s 0 1).1 - c 0 (D.s 0 0).1 = c 2 (D.s 2 2).1 - c 2 (D.s 2 3).1 := r 0 0
  have r01 : c 0 (D.s 0 2).1 - c 0 (D.s 0 1).1 = c 1 (D.s 1 3).1 - c 1 (D.s 1 0).1 := r 0 1
  have r03 : c 0 (D.s 0 0).1 - c 0 (D.s 0 3).1 = c 1 (D.s 1 1).1 - c 1 (D.s 1 2).1 := r 0 3
  have r10 : c 1 (D.s 1 1).1 - c 1 (D.s 1 0).1 = c 1 (D.s 1 2).1 - c 1 (D.s 1 3).1 := r 1 0
  have r21 : c 2 (D.s 2 2).1 - c 2 (D.s 2 1).1 = c 2 (D.s 2 3).1 - c 2 (D.s 2 0).1 := r 2 1
  refine ⟨c i (D.s i 0).1, fun v hv => ?_⟩
  obtain ⟨k, rfl⟩ := D.cn_fst hv
  have key : (∀ k, c 0 (D.s 0 k).1 = c 0 (D.s 0 0).1) ∧ (∀ k, c 1 (D.s 1 k).1 = c 1 (D.s 1 0).1) ∧
      ∀ k, c 2 (D.s 2 k).1 = c 2 (D.s 2 0).1 := by
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
    · fin_cases k
      · rfl
      · exact l0
      · change c 0 (D.s 0 2).1 = _
        linear_combination r01 + l0 + r10 + r03 - l2
      · change c 0 (D.s 0 3).1 = _
        linear_combination -l2
    · fin_cases k
      · rfl
      · exact l1
      · change c 1 (D.s 1 2).1 = _
        linear_combination l1 + r03 - l2
      · change c 1 (D.s 1 3).1 = _
        linear_combination r10 + r03 - l2
    · fin_cases k
      · rfl
      · change c 2 (D.s 2 1).1 = _
        linear_combination -r21 - r00 + l0 - l3 + l3
      · change c 2 (D.s 2 2).1 = _
        linear_combination l0 - r00 - l3
      · change c 2 (D.s 2 3).1 = _
        linear_combination -l3
  fin_cases i
  exacts [key.1 k, key.2.1 k, key.2.2 k]

/-! ### The dual forms -/

/-- (D) the angle function on a rectangle -/
noncomputable def qf (A B : Fin 3 → ℤ) (i : Fin 3) (z : ℂ) : ℂ :=
  A i * ((bmp (z.re / D.wd i) : ℝ) : ℂ) + B i * ((bmp (z.im / D.hg i) : ℝ) : ℂ)

lemma contDiff_qf (A B : Fin 3 → ℤ) (i : Fin 3) : ContDiff ℝ 1 (D.qf A B i) := by
  have h1 : ContDiff ℝ 1 fun z : ℂ => z.re / D.wd i :=
    (Complex.reCLM.contDiff (n := 1)).div_const _
  have h2 : ContDiff ℝ 1 fun z : ℂ => z.im / D.hg i :=
    (Complex.imCLM.contDiff (n := 1)).div_const _
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_bmp.comp h1))).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_bmp.comp h2)))

/-- near a vertex the function is constant -/
lemma ev_qf (A B : Fin 3 → ℤ) {i : Fin 3} {v : ℂ} (hv : Cn D.surf i v) :
    ∀ᶠ z in 𝓝 v, D.qf A B i z = D.qf A B i v := by
  obtain ⟨h1, h2⟩ := D.cn_iff.1 hv
  filter_upwards [(Complex.continuous_re.tendsto v).eventually (ev_bmp (D.wd_pos i) h1),
    (Complex.continuous_im.tendsto v).eventually (ev_bmp (D.hg_pos i) h2)] with z a b
  rw [qf, a, b, qf]

lemma qf_int (A B : Fin 3 → ℤ) {i : Fin 3} {v : ℂ} (hv : Cn D.surf i v) :
    ∃ n : ℤ, D.qf A B i v = n := by
  obtain ⟨h1, h2⟩ := D.cn_iff.1 hv
  obtain ⟨n, hn⟩ := bmp_int (D.wd_pos i) h1
  obtain ⟨n', hn'⟩ := bmp_int (D.hg_pos i) h2
  exact ⟨A i * n + B i * n', by rw [qf, hn, hn']; push_cast; ring⟩

/-- across a side the function changes by an integer -/
lemma qf_glue {A B : Fin 3 → ℤ} (hA : ∀ i, A (nx i 0) = A i ∧ A (nx i 2) = A i)
    (hB : ∀ i, B (nx i 1) = B i ∧ B (nx i 3) = B i) (i : Fin 3) (k : Fin 4) {b : ℂ}
    (hb : b ∈ openSegment ℝ (D.s i k).1 (D.s i k).2) :
    ∃ n : ℤ, ∀ᶠ z in 𝓝 b, D.qf A B (nx i k) (z + D.shd i k) = D.qf A B i z + n := by
  have hw := D.wd_pos i
  have hh := D.hg_pos i
  have hw' := D.wd_pos (nx i k)
  have hh' := D.hg_pos (nx i k)
  have cr : ∀ {x l : ℝ} (_ : 0 < l) (_ : b.re = x), ∀ᶠ z in 𝓝 b, |(z.re - x) / l| < 1 / 3 := by
    intro x l hl hx
    have h1 : Continuous fun z : ℂ => |(z.re - x) / l| :=
      ((Complex.continuous_re.sub continuous_const).div_const _).abs
    exact (h1.tendsto b).eventually (gt_mem_nhds (by simp [hx]))
  have ci : ∀ {x l : ℝ} (_ : 0 < l) (_ : b.im = x), ∀ᶠ z in 𝓝 b, |(z.im - x) / l| < 1 / 3 := by
    intro x l hl hx
    have h1 : Continuous fun z : ℂ => |(z.im - x) / l| :=
      ((Complex.continuous_im.sub continuous_const).div_const _).abs
    exact (h1.tendsto b).eventually (gt_mem_nhds (by simp [hx]))
  obtain ⟨s, t, hs, ht, hst, hbe⟩ := hb
  have hre := congrArg Complex.re hbe
  have him := congrArg Complex.im hbe
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
  fin_cases k
  · -- bottom
    have h1 : b.im = 0 := by rw [← him]; simp [Dims.s]
    refine ⟨B (nx i 0), ?_⟩
    filter_upwards [ci hh h1, ci hh' h1] with z a1 a2
    change D.qf A B (nx i 0) (z + ⟨0, D.hg (nx i 0)⟩) = _
    change |(z.im - 0) / D.hg (nx i 0)| < _ at a2
    change 0 < D.hg (nx i 0) at hh'
    rw [sub_zero, abs_lt] at a1 a2
    have e1 : bmp (z.im / D.hg i) = 0 := bmp_zero a1.2.le
    have e2 : bmp ((z.im + D.hg (nx i 0)) / D.hg (nx i 0)) = 1 :=
      bmp_one (by rw [add_div, div_self hh'.ne']; linarith [a2.1])
    simp only [qf, Complex.add_re, Complex.add_im, add_zero, (hA i).1, (D.wd_nx i).1, e1, e2]
    push_cast; ring
  · -- right
    have h1 : b.re = D.wd i := by
      change s * D.wd i + t * D.wd i = _ at hre
      linear_combination D.wd i * hst - hre
    refine ⟨-A i, ?_⟩
    filter_upwards [cr hw h1, cr hw' h1] with z a1 a2
    change D.qf A B (nx i 1) (z + ⟨-D.wd i, 0⟩) = _
    change |(z.re - D.wd i) / D.wd (nx i 1)| < _ at a2
    rw [abs_lt] at a1 a2
    have e1 : bmp (z.re / D.wd i) = 1 := bmp_one (by
      have := a1.1
      rw [sub_div, div_self hw.ne'] at this; linarith)
    have e2 : bmp ((z.re + -D.wd i) / D.wd (nx i 1)) = 0 := by
      rw [← sub_eq_add_neg]; exact bmp_zero a2.2.le
    simp only [qf, Complex.add_re, Complex.add_im, add_zero, (hB i).1, (D.hg_nx i).1, e1, e2]
    push_cast; ring
  · -- top
    have h1 : b.im = D.hg i := by
      change s * D.hg i + t * D.hg i = _ at him
      linear_combination D.hg i * hst - him
    refine ⟨-B i, ?_⟩
    filter_upwards [ci hh h1, ci hh' h1] with z a1 a2
    change D.qf A B (nx i 2) (z + ⟨0, -D.hg i⟩) = _
    change |(z.im - D.hg i) / D.hg (nx i 2)| < _ at a2
    rw [abs_lt] at a1 a2
    have e1 : bmp (z.im / D.hg i) = 1 := bmp_one (by
      have := a1.1
      rw [sub_div, div_self hh.ne'] at this; linarith)
    have e2 : bmp ((z.im + -D.hg i) / D.hg (nx i 2)) = 0 := by
      rw [← sub_eq_add_neg]; exact bmp_zero a2.2.le
    simp only [qf, Complex.add_re, Complex.add_im, add_zero, (hA i).2, (D.wd_nx i).2, e1, e2]
    push_cast; ring
  · -- left
    have h1 : b.re = 0 := by rw [← hre]; simp [Dims.s]
    refine ⟨A (nx i 3), ?_⟩
    filter_upwards [cr hw h1, cr hw' h1] with z a1 a2
    change D.qf A B (nx i 3) (z + ⟨D.wd (nx i 3), 0⟩) = _
    change |(z.re - 0) / D.wd (nx i 3)| < _ at a2
    change 0 < D.wd (nx i 3) at hw'
    rw [sub_zero, abs_lt] at a1 a2
    have e1 : bmp (z.re / D.wd i) = 0 := bmp_zero a1.2.le
    have e2 : bmp ((z.re + D.wd (nx i 3)) / D.wd (nx i 3)) = 1 :=
      bmp_one (by rw [add_div, div_self hw'.ne']; linarith [a2.1])
    simp only [qf, Complex.add_re, Complex.add_im, add_zero, (hB i).2, (D.hg_nx i).2, e1, e2]
    push_cast; ring

/-- **closed forms with prescribed integers on the sides** -/
theorem exists_form {A B : Fin 3 → ℤ} (hA : ∀ i, A (nx i 0) = A i ∧ A (nx i 2) = A i)
    (hB : ∀ i, B (nx i 1) = B i ∧ B (nx i 3) = B i) : ∃ θ ∈ VF D.zero,
      (∀ δ, Adm D.zero δ → ∃ n : ℤ, fP θ δ = n) ∧
      ∀ i, ∀ w ∈ Vc D.surf i, ∀ w' ∈ Vc D.surf i,
        fP θ (fun t => Jm D.geoSys D.zero i (sg w w' t)) = D.qf A B i w' - D.qf A B i w := by
  let u : Fin 3 → ℂ → ℂ := fun i z => Complex.exp (2 * Real.pi * Complex.I * D.qf A B i z)
  have huC : ∀ i, ContDiff ℝ 1 (u i) := fun i =>
    ContDiff.cexp (contDiff_const.mul (D.contDiff_qf A B i))
  obtain ⟨U, h1, h2, h3, h4⟩ := D.one.exists_circle huC (fun i z => Complex.exp_ne_zero _)
    (fun i e he b hb => by
      obtain ⟨k, rfl⟩ := D.mem_sides.1 he
      obtain ⟨n, hn⟩ := D.qf_glue hA hB i k hb
      filter_upwards [hn] with z hz
      rw [next_s, shift_s]
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
      rw [hz]; ring)
    fun i v hv => by
      obtain ⟨n, hn⟩ := D.qf_int A B hv
      filter_upwards [D.ev_qf A B hv] with z hz
      refine Complex.exp_eq_one_iff.2 ⟨n, ?_⟩
      rw [hz, hn]; ring
  refine ⟨lg U, lg_mem h1 h2 h4, fun δ hδ => ?_, fun i w hw w' hw' => ?_⟩
  · refine int_lg h1 h2 hδ.1 ?_
    obtain ⟨-, ⟨j, hj⟩, ⟨j', hj'⟩⟩ := hδ
    rw [← hj, ← hj', Subsingleton.elim j j']
  · have h5 := fP_lg h1 h2 ((D.one.good i).seg hw hw').smooth
      (q := fun t => D.qf A B i (sg w w' t))
      (((D.contDiff_qf A B i).comp (contDiff_sg w w')).differentiable one_ne_zero)
      fun t => h3 i _ (sg_mem (D.convex_vc i) hw hw' t).1
    simpa using h5

/-- (D) the values of the four forms on the horizontal sides -/
def Ad : Fin 4 → Fin 3 → ℤ := ![![1, 0, 1], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]

/-- (D) the values of the four forms on the vertical sides (upwards) -/
def Bd : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![0, 0, 0], ![-1, -1, 0], ![0, 0, -1]]

lemma ad_nx : ∀ a i, Ad a (nx i 0) = Ad a i ∧ Ad a (nx i 2) = Ad a i := by decide
lemma bd_nx : ∀ a i, Bd a (nx i 1) = Bd a i ∧ Bd a (nx i 3) = Bd a i := by decide

lemma qf_side (A B : Fin 3 → ℤ) (i : Fin 3) :
    D.qf A B i (D.s i 0).2 - D.qf A B i (D.s i 0).1 = A i ∧
      D.qf A B i (D.s i 3).2 - D.qf A B i (D.s i 3).1 = -B i := by
  have h0 : bmp 0 = 0 := bmp_zero (by norm_num)
  have h1 : bmp 1 = 1 := bmp_one (by norm_num)
  have hw := (D.wd_pos i).ne'
  have hh := (D.hg_pos i).ne'
  constructor <;> simp [qf, Dims.s, h0, h1, hw, hh]

/-- **the surface of the L carries period coordinates**: four loops at the zero that generate the
relative homology, and dual closed forms with integral periods -/
theorem exists_coord' : ∃ (γ : Fin 4 → ℝ → D.Sf) (θ : Fin 4 → FF D.Sf), Coord D.zero γ θ ∧
    ∀ a i, ∀ w ∈ Vc D.surf i, ∀ w' ∈ Vc D.surf i,
      fP (θ a) (fun t => Jm D.geoSys D.zero i (sg w w' t)) =
        D.qf (Ad a) (Bd a) i w' - D.qf (Ad a) (Bd a) i w := by
  choose γ hγ hγ' using fun j => D.one.exists_loop D.trans (D.s_mem (Is j) (Ks j))
  choose θ hθ hθi hθs using fun a => D.exists_form (ad_nx a) (bd_nx a)
  have hadm : ∀ j, Adm D.zero (γ j) := fun j =>
    ⟨(hγ j).smooth, ⟨0, (hγ j).left.symm⟩, ⟨0, (hγ j).right.symm⟩⟩
  have hper : ∀ a j, fP (θ a) (γ j) = D.qf (Ad a) (Bd a) (Is j) (D.s (Is j) (Ks j)).2 -
      D.qf (Ad a) (Bd a) (Is j) (D.s (Is j) (Ks j)).1 := by
    intro a j
    have c1 : Cn D.surf (Is j) (D.s (Is j) (Ks j)).1 := ⟨_, D.s_mem _ _, Or.inl rfl⟩
    have c2 : Cn D.surf (Is j) (D.s (Is j) (Ks j)).2 := ⟨_, D.s_mem _ _, Or.inr rfl⟩
    have n1 := neBot_vc D.geoSys c1
    have n2 := neBot_vc D.geoSys c2
    obtain ⟨w, a1, a2, a3⟩ := ((hγ' j (θ a) (hθ a)).and
      (((D.ev_qf (Ad a) (Bd a) c1).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin)).exists
    obtain ⟨w', b1, b2, b3⟩ := (a1.and
      (((D.ev_qf (Ad a) (Bd a) c2).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin)).exists
    rw [b1, hθs a _ w a3 w' b3, a2, b2]
  have hdual : Dual D.zero γ θ := by
    refine ⟨hθ, fun a j => ?_⟩
    rw [hper]
    have q := D.qf_side (Ad a) (Bd a)
    fin_cases j
    · refine (q 0).1.trans ?_
      fin_cases a <;> simp [Ad]
    · refine (q 1).1.trans ?_
      fin_cases a <;> simp [Ad]
    · refine (q 0).2.trans ?_
      fin_cases a <;> simp [Bd]
    · refine (q 2).2.trans ?_
      fin_cases a <;> simp [Bd]
  exact ⟨γ, θ, ⟨Nat.one_pos, one_inj, gens_of hadm hdual hθi fun ζ hζ h0 δ hδ =>
    D.one.zero_of_loops D.trans (fun j => D.s_mem (Is j) (Ks j)) D.span hγ' hζ h0 hδ, hdual⟩, hθs⟩

theorem exists_coord : ∃ (γ : Fin 4 → ℝ → D.Sf) (θ : Fin 4 → FF D.Sf), Coord D.zero γ θ := by
  obtain ⟨γ, θ, h, -⟩ := D.exists_coord'
  exact ⟨γ, θ, h⟩

end PolySystem.Dims
end RationalBilliards
