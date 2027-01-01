/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.E6_ClosedForms

/-!
# Every surface, 7: the area near a square-tiled structure

`F v` is the linear family `ω_a + ∑ v_k θ_k`, where `θ_k` is the form of the integral cocycle `φ_k`
(`Tile.exists_form`).

* `integral_sq`: the integral of the density over the unit square;
* **`Tile.area_eq`**: the area of `F v` as a sum over the squares.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold ComplexConjugate

namespace RationalBilliards
namespace Sat20

open Sec13 Sat12Com Sat13 Sat18 Sat19

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-! ### The integral over the unit square -/

/-- (D) the open unit square -/
def Uq : Set ℂ := {z | z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (0 : ℝ) 1}

lemma isOpen_uq : IsOpen Uq :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

lemma hd_bmp (t : ℝ) : HasDerivAt bmp (deriv bmp t) t :=
  (contDiff_bmp.differentiable one_ne_zero t).hasDerivAt

lemma cont_dbmp : Continuous (deriv bmp) := contDiff_bmp.continuous_deriv le_rfl

lemma bmp_symm (x : ℝ) : bmp (1 - x) = 1 - bmp x := by
  have h := Real.smoothTransition.pos_denom (3 * x - 1)
  simp only [bmp, Real.smoothTransition]
  rw [show 3 * (1 - x) - 1 = 1 - (3 * x - 1) by ring,
    show 1 - (1 - (3 * x - 1)) = 3 * x - 1 by ring,
    add_comm (expNegInvGlue (1 - (3 * x - 1)))]
  field_simp
  ring

lemma int_bmp : ∫ x in Ioo (0 : ℝ) 1, bmp x = 1 / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hi : IntervalIntegrable bmp volume 0 1 := contDiff_bmp.continuous.intervalIntegrable _ _
  have h1 : ∫ x in (0 : ℝ)..1, bmp (1 - x) = ∫ x in (0 : ℝ)..1, bmp x := by
    rw [intervalIntegral.integral_comp_sub_left]; simp
  simp only [bmp_symm] at h1
  rw [intervalIntegral.integral_sub (intervalIntegrable_const) hi] at h1
  simp at h1
  linarith

lemma int_dbmp : ∫ x in Ioo (0 : ℝ) 1, deriv bmp x = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd_bmp x)
      (cont_dbmp.intervalIntegrable _ _), bmp_one (by norm_num), bmp_zero (by norm_num), sub_zero]

lemma int_bdbmp : ∫ x in Ioo (0 : ℝ) 1, bmp x * deriv bmp x = 1 / 2 := by
  have h1 : ∀ x, HasDerivAt (fun x => bmp x ^ 2 / 2) (bmp x * deriv bmp x) x := fun x =>
    (((hd_bmp x).pow 2).div_const 2).congr_deriv (by push_cast; ring)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h1 x)
      ((contDiff_bmp.continuous.mul cont_dbmp).intervalIntegrable _ _), bmp_one (by norm_num),
    bmp_zero (by norm_num)]
  norm_num

lemma integrableOn_uq {f : ℂ → ℂ} (hf : Continuous f) : IntegrableOn f Uq := by
  have h1 : Uq ⊆ closedBall 0 2 := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hz.1.1, abs_of_pos hz.2.1] at this
    linarith [hz.1.2, hz.2.2]
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set h1

/-- products -/
lemma int_prod (c : ℂ) (g h : ℝ → ℝ) : ∫ z in Uq, c * ((g z.re : ℝ) * (h z.im : ℝ)) =
    c * (((∫ x in Ioo (0 : ℝ) 1, g x : ℝ) : ℂ) * ((∫ x in Ioo (0 : ℝ) 1, h x : ℝ) : ℂ)) := by
  have hpre : Uq = Complex.measurableEquivRealProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := rfl
  rw [integral_const_mul]
  congr 1
  have h1 : ∫ z in Uq, ((g z.re : ℝ) : ℂ) * (h z.im : ℝ) =
      ∫ q in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ((g q.1 : ℝ) : ℂ) * (h q.2 : ℝ) := by
    rw [hpre]
    exact Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun q : ℝ × ℝ => ((g q.1 : ℝ) : ℂ) * (h q.2 : ℝ)) _
  rw [h1, Measure.volume_eq_prod, setIntegral_prod_mul (fun x => ((g x : ℝ) : ℂ))
    (fun x => ((h x : ℝ) : ℂ))]
  exact congrArg₂ (· * ·) integral_ofReal integral_ofReal

/-- (D) the derivatives of the position of a changed structure -/
noncomputable def dX (B M : ℂ) (z : ℂ) : ℂ :=
  1 + (B + M * (bmp z.im : ℝ)) * (deriv bmp z.re : ℝ)

/-- (D) see `dX` -/
noncomputable def dY (L M : ℂ) (z : ℂ) : ℂ :=
  Complex.I + (L + M * (bmp z.re : ℝ)) * (deriv bmp z.im : ℝ)

lemma cont_dXdY (B L M : ℂ) : Continuous fun z => conj (dX B M z) * dY L M z := by
  have h1 := cont_dbmp
  have h2 := contDiff_bmp.continuous
  have h3 : Continuous (dX B M) := by unfold dX; fun_prop
  have h4 : Continuous (dY L M) := by unfold dY; fun_prop
  exact (Complex.continuous_conj.comp h3).mul h4

/-- **the integral of the density over the unit square** -/
theorem integral_sq (B L M : ℂ) : ∫ z in Uq, conj (dX B M z) * dY L M z =
    conj (1 + B + M / 2) * (Complex.I + L + M / 2) := by
  have h1 := cont_dbmp
  have h2 := contDiff_bmp.continuous
  let s : ℝ → ℝ := bmp
  let s' : ℝ → ℝ := deriv bmp
  let o : ℝ → ℝ := fun _ => 1
  let w : ℝ → ℝ := fun x => bmp x * deriv bmp x
  let c : Fin 9 → ℂ := ![Complex.I, L, M, conj B * Complex.I, conj M * Complex.I, conj B * L,
    conj B * M, conj M * L, conj M * M]
  let g : Fin 9 → ℝ → ℝ := ![o, o, s, s', s', s', w, s', w]
  let h : Fin 9 → ℝ → ℝ := ![o, s', s', o, s, s', s', w, w]
  have e1 : ∀ z, conj (dX B M z) * dY L M z =
      ∑ j, c j * ((g j z.re : ℝ) * (h j z.im : ℝ)) := fun z => by
    simp only [Fin.sum_univ_succ, c, g, h, s, s', o, w, dX, dY]
    simp
    ring
  have hg : ∀ j, Continuous (g j) := fun j => by
    fin_cases j <;> simp only [g, s, s', o, w] <;> simp <;> fun_prop
  have hh : ∀ j, Continuous (h j) := fun j => by
    fin_cases j <;> simp only [h, s, s', o, w] <;> simp <;> fun_prop
  simp only [e1]
  rw [integral_finsetSum _ fun j _ => (integrableOn_uq (by
    have a1 := hg j
    have a2 := hh j
    fun_prop))]
  simp only [int_prod]
  simp only [Fin.sum_univ_succ, c, g, h, s, s', o, w]
  have h2' : conj (2 : ℂ) = 2 := map_ofNat _ 2
  simp [int_bmp, int_dbmp, int_bdbmp, h2']
  ring

/-! ### The squares in the surface -/

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- a set whose image in a chart is null is null for the area -/
lemma null_of_chart (b : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hcs : ∀ z ∈ c.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm z) {N : Set ℂ} (hN : IsClosed N)
    (h0 : volume N = 0) : energyMeas (S₀ := S₀) b b.ω (c.source ∩ c ⁻¹' N) = 0 := by
  letI : MeasurableSpace S₀ := borel S₀
  haveI : BorelSpace S₀ := ⟨rfl⟩
  have h1 : MeasurableSet (c.source ∩ c ⁻¹' N) := by
    have h2 : c.source ∩ c ⁻¹' N = c.source \ (c.source ∩ c ⁻¹' Nᶜ) := by
      ext x; simp only [mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_compl_iff]; tauto
    rw [h2]
    exact c.open_source.measurableSet.diff
      (c.isOpen_inter_preimage hN.isOpen_compl).measurableSet
  rw [meas_chart' b hcs inter_subset_left h1]
  refine setLIntegral_measure_zero _ _ (measure_mono_null ?_ h0)
  rintro _ ⟨x, hx, rfl⟩
  exact hx.2

/-- a point is null for the area -/
lemma null_point (b : TranslationStructure S₀ p₀ κ) (x : S₀) :
    energyMeas (S₀ := S₀) b b.ω {x} = 0 := by
  obtain ⟨𝓜, h𝓜⟩ := exists_natural b
  have h1 := null_of_chart b (c := 𝓜.c x) (fun z hz => contMDiffAt_nat_symm b (h𝓜.2 x).1 hz)
    (N := {0}) isClosed_singleton (measure_singleton _)
  refine measure_mono_null ?_ h1
  rintro _ rfl
  exact ⟨𝓜.mem _, 𝓜.c_self _⟩

namespace Tile

variable (Q : Tile a 𝓛)

/-- a part of a square as a chart -/
lemma exists_chart (i : Q.I) {W : Set ℂ} (hW : IsOpen W) (hWD : W ⊆ Dm) (hinj : InjOn (Q.J i) W) :
    ∃ c : OpenPartialHomeomorph S₀ ℂ, c.source = Q.J i '' W ∧ c.target = W ∧ c.symm = Q.J i := by
  classical
  have hinv : ∀ z ∈ W, Function.invFunOn (Q.J i) W (Q.J i z) = z := fun z hz =>
    hinj (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)
  refine ⟨{ toFun := Function.invFunOn (Q.J i) W
            invFun := Q.J i
            source := Q.J i '' W
            target := W
            map_source' := fun x hx => Function.invFunOn_mem hx
            map_target' := fun z hz => mem_image_of_mem _ hz
            left_inv' := fun x hx => Function.invFunOn_eq hx
            right_inv' := hinv
            open_source := isOpen_iff_mem_nhds.2 ?_
            open_target := hW
            continuousOn_toFun := ?_
            continuousOn_invFun := fun z hz =>
              (Q.sol i z (hWD hz)).cont.continuousWithinAt }, rfl, rfl, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : ContinuousAt (fun y => z + 𝓛.c (Q.J i z) y) (Q.J i z) :=
      continuousAt_const.add ((𝓛.c _).continuousAt (𝓛.mem _))
    refine (h1.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [Q.near_reg i (hWD hz) (hW.mem_nhds hz)] with y ⟨b1, b2⟩
    conv_lhs => rw [← b2]
    exact hinv _ b1
  · rintro _ ⟨z, hz, rfl⟩
    filter_upwards [Q.near_reg i (hWD hz) (hW.mem_nhds hz)] with y ⟨b1, b2⟩ using ⟨_, b1, b2⟩

lemma uq_sub : Uq ⊆ Dm := fun z hz => by
  have h1 : |z.re - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have h2 : |z.im - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  rw [mem_dm]; linarith

/-- points of the open squares lie in one square only -/
lemma uq_inj {i j : Q.I} {z w : ℂ} (hz : z ∈ Uq) (hw : w ∈ Uq) (h : Q.J i z = Q.J j w) :
    i = j ∧ z = w := by
  obtain ⟨m, n, hmn⟩ := Q.inj i j z w (uq_sub hz) (uq_sub hw) h
  have e : z = w := by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hw
    rcases dm_sub (uq_sub ⟨⟨a1, a2⟩, a3, a4⟩) (uq_sub ⟨⟨b1, b2⟩, b3, b4⟩) hmn with
      h | rfl | rfl | rfl | rfl
    · exact h
    all_goals simp at *; linarith
  subst e
  exact ⟨Q.inj' _ _ _ (uq_sub hz) h, rfl⟩

/-- (D) a neighbourhood of the open left side, and of the open bottom side -/
def Wl : Bool → Set ℂ
  | false => Dm ∩ {z | z.re ∈ Ioo (-1 / 4 : ℝ) (1 / 4) ∧ z.im ∈ Ioo (0 : ℝ) 1}
  | true => Dm ∩ {z | z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (-1 / 4 : ℝ) (1 / 4)}

lemma isOpen_wl (β : Bool) : IsOpen (Wl β) := by
  cases β
  all_goals exact isOpen_dm.inter ((isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im))

lemma wl_sub (β : Bool) : Wl β ⊆ Dm := by cases β <;> exact inter_subset_left

lemma wl_inj (i : Q.I) (β : Bool) : InjOn (Q.J i) (Wl β) := fun z hz w hw h => by
  obtain ⟨m, n, hmn⟩ := Q.inj i i z w (wl_sub β hz) (wl_sub β hw) h
  have := dm_sub (wl_sub β hz) (wl_sub β hw) hmn
  cases β
  all_goals
    obtain ⟨-, ⟨a1, a2⟩, a3, a4⟩ := hz
    obtain ⟨-, ⟨b1, b2⟩, b3, b4⟩ := hw
    rcases this with h | rfl | rfl | rfl | rfl
    · exact h
    all_goals simp at *; linarith

/-- (D) the line of the side -/
def Ls : Bool → Set ℂ
  | false => {z | z.re = 0}
  | true => {z | z.im = 0}

lemma isClosed_ls (β : Bool) : IsClosed (Ls β) := by
  cases β
  · exact isClosed_eq Complex.continuous_re continuous_const
  · exact isClosed_eq Complex.continuous_im continuous_const

lemma null_ls (β : Bool) : volume (Ls β) = 0 := by
  cases β
  · have e : Ls false = Complex.measurableEquivRealProd ⁻¹' ({0} ×ˢ univ) := by
      ext z; simp [Ls]
    rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp
  · have e : Ls true = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {0}) := by
      ext z; simp [Ls]
    rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp

/-- every point is a vertex, on a side, or in an open square -/
lemma cover (x : S₀) : (∃ v, Q.vx v = x) ∨ (∃ i β, ∃ z ∈ Wl β ∩ Ls β, Q.J i z = x) ∨
    ∃ i, ∃ z ∈ Uq, Q.J i z = x := by
  rcases Q.surj x with h | ⟨i, z, hz, ⟨h1, h2⟩, ⟨h3, h4⟩, hx⟩
  · exact Or.inl h
  refine Or.inr ?_
  have hz' := hz
  rw [mem_dm] at hz'
  have hl : ∀ {i : Q.I} {z : ℂ}, z ∈ Dm → z.re = 0 → Q.J i z = x →
      ∃ i β, ∃ z ∈ Wl β ∩ Ls β, Q.J i z = x := fun {i z} hz h0 hx => by
    have h5 := hz
    rw [mem_dm, h0, show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num [abs_of_neg]] at h5
    have h6 := abs_lt.1 (show |z.im - 1 / 2| < 1 / 2 by linarith)
    exact ⟨i, false, z, ⟨⟨hz, by rw [mem_ofPred_eq, h0]; norm_num, by linarith [h6.1],
      by linarith [h6.2]⟩, h0⟩, hx⟩
  have hb : ∀ {i : Q.I} {z : ℂ}, z ∈ Dm → z.im = 0 → Q.J i z = x →
      ∃ i β, ∃ z ∈ Wl β ∩ Ls β, Q.J i z = x := fun {i z} hz h0 hx => by
    have h5 := hz
    rw [mem_dm, h0, show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num [abs_of_neg]] at h5
    have h6 := abs_lt.1 (show |z.re - 1 / 2| < 1 / 2 by linarith)
    exact ⟨i, true, z, ⟨⟨hz, ⟨by linarith [h6.1], by linarith [h6.2]⟩, by
      rw [h0]; norm_num⟩, h0⟩, hx⟩
  by_cases a1 : z.re = 0
  · exact Or.inl (hl hz a1 hx)
  by_cases a2 : z.re = 1
  · have h5 : z - 1 ∈ Dm := by
      rw [mem_dm]
      rw [a2] at hz'
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, a2, sub_zero]
      norm_num [abs_of_neg] at hz' ⊢; linarith
    refine Or.inl (hl (i := Q.S.r i) h5 (by simp [a2]) ?_)
    rw [← Q.right i (z - 1) h5 (by rwa [sub_add_cancel]), sub_add_cancel, hx]
  by_cases a3 : z.im = 0
  · exact Or.inl (hb hz a3 hx)
  by_cases a4 : z.im = 1
  · have h5 : z - Complex.I ∈ Dm := by
      rw [mem_dm]
      rw [a4] at hz'
      simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, a4, sub_zero]
      norm_num [abs_of_neg] at hz' ⊢; linarith
    refine Or.inl (hb (i := Q.S.u i) h5 (by simp [a4]) ?_)
    rw [← Q.up i (z - Complex.I) h5 (by rwa [sub_add_cancel]), sub_add_cancel, hx]
  exact Or.inr ⟨i, z, ⟨⟨lt_of_le_of_ne h1 (Ne.symm a1), lt_of_le_of_ne h2 a2⟩,
    lt_of_le_of_ne h3 (Ne.symm a3), lt_of_le_of_ne h4 a4⟩, hx⟩

/-- **the area is the sum over the open squares** -/
theorem area_sum (h𝓛 : IsNatural a 𝓛) (b : TranslationStructure S₀ p₀ κ) :
    flatArea b = ∑ i, energyMeas (S₀ := S₀) b b.ω (Q.J i '' Uq) := by
  classical
  letI : MeasurableSpace S₀ := borel S₀
  haveI : BorelSpace S₀ := ⟨rfl⟩
  choose c hcs hct hcJ using fun i => Q.exists_chart i isOpen_uq uq_sub
    fun z hz w hw h => (Q.uq_inj hz hw h).2
  let N : Set S₀ := range Q.vx ∪ ⋃ i, ⋃ β, Q.J i '' (Wl β ∩ Ls β)
  have hN : energyMeas (S₀ := S₀) b b.ω N = 0 := by
    refine measure_union_null ?_ (measure_iUnion_null fun i => measure_iUnion_null fun β => ?_)
    · rw [← iUnion_singleton_eq_range]
      exact measure_iUnion_null fun v => null_point b _
    · obtain ⟨c, h1, h2, h3⟩ := Q.exists_chart i (isOpen_wl β) (wl_sub β) (Q.wl_inj i β)
      refine measure_mono_null ?_ (null_of_chart b (c := c) (fun z hz => by
        rw [h3]; exact Q.c1J h𝓛 i (wl_sub β (h2 ▸ hz))) (isClosed_ls β) (null_ls β))
      rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      refine ⟨h1 ▸ mem_image_of_mem _ hz, ?_⟩
      have h4 := c.right_inv (h2.symm ▸ hz : z ∈ c.target)
      rw [h3] at h4
      rw [mem_preimage, h4]; exact hz'
  have h2 : energyMeas (S₀ := S₀) b b.ω univ =
      energyMeas (S₀ := S₀) b b.ω (⋃ i, Q.J i '' Uq) := by
    refine le_antisymm ?_ (measure_mono (subset_univ _))
    have h3 : (univ : Set S₀) ⊆ N ∪ ⋃ i, Q.J i '' Uq := fun x _ => by
      rcases Q.cover x with h | ⟨i, β, z, hz, h⟩ | ⟨i, z, hz, h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, β, z, hz, h⟩))
      · exact Or.inr (mem_iUnion.2 ⟨i, z, hz, h⟩)
    refine (measure_mono h3).trans ((measure_union_le _ _).trans ?_)
    rw [hN, zero_add]
  change energyMeas (S₀ := S₀) b b.ω univ = _
  rw [h2, measure_iUnion (fun i j hij => disjoint_left.2 ?_) (fun i => ?_), tsum_fintype]
  · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    exact hij (Q.uq_inj hw hz h).1.symm
  · rw [← hcs i]; exact (c i).open_source.measurableSet

/-- the derivative of the integral from the centre -/
lemma hd_pr (hm : 0 < m) (hinj : Function.Injective p₀) (h𝓛 : IsNatural a 𝓛) {ξ : FF S₀}
    (hξ : IsCl ξ) (i : Q.I) {z : ℂ} (hz : z ∈ Dm) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c.symm = Q.J i) : HasFDerivAt (Q.pr ξ i) (ch ξ c z) z := by
  have hs : HD c.symm (dm c.symm z) z := HD.of_contMDiffAt (hc ▸ Q.c1J h𝓛 i hz)
  obtain ⟨f, -, hf⟩ := hξ (c.symm z)
  have h3 := hf.self_of_nhds.comp hs
  have h4 : ∀ᶠ w in 𝓝 z, Q.pr ξ i w = f (c.symm w) + (Q.pr ξ i z - f (c.symm z)) := by
    have h5 := (Q.good h𝓛 i).near hξ hz (f := f) (by rwa [← hc])
    rw [isOpen_dm.nhdsWithin_eq hz] at h5
    filter_upwards [h5, isOpen_dm.mem_nhds hz] with w a1 a2
    rw [Q.pr_sub hm hinj h𝓛 hξ i hz a2] at a1
    rw [hc]; linear_combination a1
  have h6 := h3.add (HD.const (Q.pr ξ i z - f (c.symm z)) z)
  rw [add_zero] at h6
  exact hd_iff.1 (h6.congr h4)

/-! ### The linear family -/

/-- (D) the position in the square `i` of the structure with the coefficients `v` -/
noncomputable def pos (B L M z : ℂ) : ℂ :=
  z + (B * (bmp z.re : ℝ) + L * (bmp z.im : ℝ) + M * ((bmp z.re : ℝ) * (bmp z.im : ℝ)))

lemma hd_pos (B L M z : ℂ) : HasFDerivAt (pos B L M)
    (Complex.reCLM.smulRight (dX B M z) + Complex.imCLM.smulRight (dY L M z)) z := by
  have hx : HasFDerivAt (fun z : ℂ => ((bmp z.re : ℝ) : ℂ))
      (Complex.reCLM.smulRight ((deriv bmp z.re : ℝ) : ℂ)) z := by
    refine ((hd_bmp z.re).ofReal_comp.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).congr_fderiv ?_
    ext
    simp
  have hy : HasFDerivAt (fun z : ℂ => ((bmp z.im : ℝ) : ℂ))
      (Complex.imCLM.smulRight ((deriv bmp z.im : ℝ) : ℂ)) z := by
    refine ((hd_bmp z.im).ofReal_comp.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt).congr_fderiv ?_
    ext
    simp
  refine ((hasFDerivAt_id z).add (((hx.const_mul B).add (hy.const_mul L)).add
    ((hx.mul hy).const_mul M))).congr_fderiv ?_
  ext u
  have hu := Complex.re_add_im u
  simp [dX, dY]
  linear_combination -hu

variable {d : ℕ} {θ : Fin d → FF S₀} {ε : ℝ} {F : (Fin d → ℂ) → TranslationStructure S₀ p₀ κ}

/-- (D) the cocycle of the combination `v` -/
def lc (Q : Tile a 𝓛) (φ : Fin d → (Q.I → ℤ) × (Q.I → ℤ)) (v : Fin d → ℂ) :
    (Q.I → ℂ) × (Q.I → ℂ) := (fun i => ∑ k, v k * (φ k).1 i, fun i => ∑ k, v k * (φ k).2 i)

/-- **the derivative of the position** -/
lemma cvL_eq (hm : 0 < m) (hinj : Function.Injective p₀) (h𝓛 : IsNatural a 𝓛)
    (hF : LinFam a θ ε F) {φ : Fin d → (Q.I → ℤ) × (Q.I → ℤ)}
    (hθ : ∀ k i, ∀ z ∈ Em, Q.pr (θ k) i z = Q.qf (φ k) i z - Q.qf (φ k) i ctr) {v : Fin d → ℂ}
    (hv : ‖v‖ < ε) (i : Q.I) {z : ℂ} (hz : z ∈ Uq) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c.symm = Q.J i) : cvL (F v) c z =
      Complex.reCLM.smulRight (dX ((Q.lc φ v).1 i)
        ((Q.lc φ v).2 (Q.S.r i) - (Q.lc φ v).2 i) z) +
      Complex.imCLM.smulRight (dY ((Q.lc φ v).2 i)
        ((Q.lc φ v).2 (Q.S.r i) - (Q.lc φ v).2 i) z) := by
  have hzD := uq_sub hz
  have hzE : Em ∈ 𝓝 z := isOpen_em.mem_nhds (em_of_unit hzD ⟨hz.1.1.le, hz.1.2.le⟩
    ⟨hz.2.1.le, hz.2.2.le⟩)
  have h1 : HasFDerivAt (fun z => z) (ch (cv a) c z) z := by
    have h2 := (Q.hd_pr hm hinj h𝓛 (isCl_cv a) i hzD hc).add_const ctr
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_dm.mem_nhds hzD] with w hw
    rw [Q.pr_cv h𝓛 i hw]; ring
  have h2 : ∀ k, HasFDerivAt (Q.qf (φ k) i) (ch (θ k) c z) z := fun k => by
    have h3 := (Q.hd_pr hm hinj h𝓛 (hF.mem k).1 i hzD hc).add_const (Q.qf (φ k) i ctr)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hzE] with w hw
    rw [hθ k i w hw]; ring
  have h3 : HasFDerivAt (pos ((Q.lc φ v).1 i) ((Q.lc φ v).2 i)
      ((Q.lc φ v).2 (Q.S.r i) - (Q.lc φ v).2 i)) (cvL (F v) c z) z := by
    have h4 : cvL (F v) c z = ch (cv a) c z + ∑ k, v k • ch (θ k) c z := by
      rw [← ch_cv, hF.cv_eq v hv]
      ext u
      change cv a (c.symm z) (dm c.symm z u) + Sec13.lin θ v (c.symm z) (dm c.symm z u) = _
      rw [lin_apply]
      simp [ch]
    have e : pos ((Q.lc φ v).1 i) ((Q.lc φ v).2 i) ((Q.lc φ v).2 (Q.S.r i) - (Q.lc φ v).2 i) =
        fun z => z + ∑ k, v k * Q.qf (φ k) i z := by
      funext z
      simp only [pos, lc, qf]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h4, e]
    exact h1.add (HasFDerivAt.fun_sum fun k _ => (h2 k).const_mul (v k))
  exact h3.unique (hd_pos _ _ _ z)

/-- **the area of the linear family** -/
theorem area_eq (hm : 0 < m) (hinj : Function.Injective p₀) (h𝓛 : IsNatural a 𝓛)
    (hF : LinFam a θ ε F) {φ : Fin d → (Q.I → ℤ) × (Q.I → ℤ)}
    (hθ : ∀ k i, ∀ z ∈ Em, Q.pr (θ k) i z = Q.qf (φ k) i z - Q.qf (φ k) i ctr) {v : Fin d → ℂ}
    (hv : ‖v‖ < ε) : (flatArea (F v)).toReal = ∑ i,
      (conj (1 + (Q.lc φ v).1 i + ((Q.lc φ v).2 (Q.S.r i) - (Q.lc φ v).2 i) / 2) *
        (Complex.I + (Q.lc φ v).2 i + ((Q.lc φ v).2 (Q.S.r i) - (Q.lc φ v).2 i) / 2)).im := by
  letI : MeasurableSpace S₀ := borel S₀
  haveI : BorelSpace S₀ := ⟨rfl⟩
  have key : ∀ i, ∀ z ∈ Uq, ∀ c : OpenPartialHomeomorph S₀ ℂ, c.symm = Q.J i →
      |(cvL (F v) c z).det| = (conj (dX ((Q.lc φ v).1 i)
        ((Q.lc φ v).2 (Q.S.r i) - (Q.lc φ v).2 i) z) * dY ((Q.lc φ v).2 i)
          ((Q.lc φ v).2 (Q.S.r i) - (Q.lc φ v).2 i) z).im := fun i z hz c hc => by
    have h1 := abs_det_add (L₀ := cvL a c z) (η := ch (Sec13.lin θ v) c z)
      fun u => hF.small v hv (c.symm z) (dm c.symm z u)
    have h0 : ‖(0 : Fin d → ℂ)‖ < ε := by rw [norm_zero]; exact hF.pos
    have h2 : cvL a c z = ContinuousLinearMap.id ℝ ℂ := by
      have h3 := Q.cvL_eq hm hinj h𝓛 hF hθ h0 i hz hc
      rw [← ch_cv, hF.cv_zero, ch_cv] at h3
      rw [h3]
      ext
      simp [dX, dY, lc]
    have h3 : cvL a c z + ch (Sec13.lin θ v) c z = cvL (F v) c z := by
      rw [← ch_cv, ← ch_cv, hF.cv_eq v hv]; rfl
    have h4 : (ContinuousLinearMap.id ℝ ℂ).det = 1 := by rw [det_plane]; simp
    rw [h3, h2, h4, show sgn 1 = 1 by simp [sgn], one_mul] at h1
    rw [h1, Q.cvL_eq hm hinj h𝓛 hF hθ hv i hz hc]
    simp [bd, Complex.mul_im]
    ring
  choose c hcs hct hcJ using fun i => Q.exists_chart i isOpen_uq uq_sub
    fun z hz w hw h => (Q.uq_inj hz hw h).2
  have hint : ∀ i, 0 ≤ ∫ z in Uq, (conj (dX ((Q.lc φ v).1 i)
      ((Q.lc φ v).2 (Q.S.r i) - (Q.lc φ v).2 i) z) * dY ((Q.lc φ v).2 i)
        ((Q.lc φ v).2 (Q.S.r i) - (Q.lc φ v).2 i) z).im := fun i =>
    setIntegral_nonneg isOpen_uq.measurableSet fun z hz => by
      rw [← key i z hz (c i) (hcJ i)]; exact abs_nonneg _
  have hI : ∀ i, IntegrableOn (fun z => (conj (dX ((Q.lc φ v).1 i)
      ((Q.lc φ v).2 (Q.S.r i) - (Q.lc φ v).2 i) z) * dY ((Q.lc φ v).2 i)
        ((Q.lc φ v).2 (Q.S.r i) - (Q.lc φ v).2 i) z).im) Uq := fun i =>
    (integrableOn_uq (cont_dXdY _ _ _)).im
  have hpiece : ∀ i, energyMeas (S₀ := S₀) (F v) (F v).ω (Q.J i '' Uq) =
      ENNReal.ofReal (∫ z in Uq, (conj (dX ((Q.lc φ v).1 i)
        ((Q.lc φ v).2 (Q.S.r i) - (Q.lc φ v).2 i) z) * dY ((Q.lc φ v).2 i)
          ((Q.lc φ v).2 (Q.S.r i) - (Q.lc φ v).2 i) z).im) := fun i => by
    rw [← hcs i, meas_chart' (F v) (fun z hz => by
        rw [hcJ i]; exact Q.c1J h𝓛 i (uq_sub (hct i ▸ hz))) subset_rfl
      (c i).open_source.measurableSet, (c i).image_source_eq_target, hct i,
      ofReal_integral_eq_lintegral_ofReal
        (hI i) ((ae_restrict_iff' isOpen_uq.measurableSet).2 (Eventually.of_forall fun z hz =>
          (abs_nonneg _).trans_eq (key i z hz (c i) (hcJ i))))]
    exact setLIntegral_congr_fun isOpen_uq.measurableSet fun z hz => by
      rw [key i z hz (c i) (hcJ i)]
  rw [Q.area_sum h𝓛, ENNReal.toReal_sum fun i _ => by rw [hpiece]; exact ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hpiece, ENNReal.toReal_ofReal (hint i), ← integral_sq]
  exact Complex.imCLM.integral_comp_comm (integrableOn_uq (cont_dXdY _ _ _))

end Tile

end Sat20
end RationalBilliards
