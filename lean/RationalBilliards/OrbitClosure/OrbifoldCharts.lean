/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.Space

/-!
# `M` is an orbifold with linear charts

Paper v14, tex 749–756: "the image of a proper immersion of an orbifold into a stratum"; "Local
computations are carried out on a finite manifold cover of `M`"; tex 768–777: "`M` is locally the
set of pairs of rows in `V`", "unit area means `Ω(x, y) = 1`".

* (D) `locGroup 𝔐 G p`: the linear bijections `B` of the row space `V` that preserve `Ω`, fix the
  rows of `p`, and such that near `p` the points with the rows `z` and `B z` are the same point of
  `M`: a subgroup of `GL(V)`, `finite_locGroup`: a finite one;
* `germ_eq_iff_locGroup`: near `p` two points of `M̃` are the same point of `M` if and only if their
  rows differ by an element of this group;
* **`orbifold_chart`**: near every point `M` is the quotient of an open set of the area-one locus of
  `V × V` by a finite group of linear bijections that preserve `Ω`.

No `sorry`, no axiom of its own.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal MatrixGroups Matrix Dynamics

namespace RationalBilliards
namespace Sat22M

open Sec13 Moduli Sat19Com Sat20U Sat21 Thm18 CoverProper

set_option linter.unusedSectionVars false

/-! ### Forms that agree on the area-one locus -/

/-- a bilinear form that is one on the area-one locus of `Ω` near one of its points is `Ω` -/
lemma form_eq {d : ℕ} {Om Om' : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ} {z₀ : PeriodSpace d}
    (h0 : Om z₀.1 z₀.2 = 1) (h : ∀ᶠ z in 𝓝[{z | Om z.1 z.2 = 1}] z₀, Om' z.1 z.2 = 1)
    (u v : Fin d → ℝ) : Om' u v = Om u v := by
  have hcΩ : Continuous fun z : PeriodSpace d => Om z.1 z.2 := by
    have h1 : Continuous fun a : Fin d → ℝ => LinearMap.toContinuousLinearMap (Om a) :=
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Om).continuous_of_finiteDimensional
    exact (h1.comp continuous_fst).clm_apply continuous_snd
  -- the forms agree near `z₀`
  have h1 : ∀ᶠ z in 𝓝 z₀, Om' z.1 z.2 = Om z.1 z.2 := by
    have hne : ∀ᶠ z : PeriodSpace d in 𝓝 z₀, Om z.1 z.2 ≠ 0 :=
      hcΩ.continuousAt.eventually_ne (by rw [h0]; exact one_ne_zero)
    have ht : Tendsto (fun z : PeriodSpace d => ((Om z.1 z.2)⁻¹ • z.1, z.2)) (𝓝 z₀) (𝓝 z₀) := by
      have h2 : ContinuousAt (fun z : PeriodSpace d => ((Om z.1 z.2)⁻¹ • z.1, z.2)) z₀ :=
        ((hcΩ.continuousAt.inv₀ (by rw [h0]; exact one_ne_zero)).smul
          continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
      have h3 := h2.tendsto
      simp only [h0, inv_one, one_smul] at h3
      exact h3
    filter_upwards [ht.eventually (mem_nhdsWithin_iff_eventually.1 h), hne] with z a1 a2
    have h2 : Om ((Om z.1 z.2)⁻¹ • z.1) z.2 = 1 := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ a2]
    have h3 : Om' ((Om z.1 z.2)⁻¹ • z.1) z.2 = 1 := a1 h2
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_one₀ a2] at h3
    exact h3.symm
  -- a bilinear form that vanishes near a pair is zero
  have hc : Tendsto (fun q : ℝ × ℝ => (z₀.1 + q.1 • u, z₀.2 + q.2 • v)) (𝓝 (0, 0))
      (𝓝 z₀) := by
    have : Continuous fun q : ℝ × ℝ => (z₀.1 + q.1 • u, z₀.2 + q.2 • v) := by fun_prop
    simpa using this.tendsto (0, 0)
  have h4 := hc.eventually h1
  rw [nhds_prod_eq] at h4
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 h4
  obtain ⟨s, hs, hs0⟩ := ((hP.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  obtain ⟨t, ht, ht0⟩ := ((hQ.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have e1 := hPQ hs ht
  have e2 := hPQ hs hQ.self_of_nhds
  have e3 := hPQ hP.self_of_nhds ht
  have e4 := hPQ hP.self_of_nhds hQ.self_of_nhds
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, zero_mul,
    add_zero] at e1 e2 e3 e4
  have h5 : s * t * (Om' u v - Om u v) = 0 := by linear_combination e1 - e2 - e3 + e4
  have h6 := (mul_eq_zero.1 h5).resolve_left (mul_ne_zero hs0 ht0)
  linarith

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  (𝔐 : SurfaceModel g κ A) {μ : Measure (unitAreaLocus A)} (G : DevCover (g := g) (κ := κ) μ)

/-! ### The local group -/

variable {G} in
/-- a linear bijection that preserves `Ω` and fixes the rows of `p` moves the near points -/
lemma exists_move {p : G.Mt} {B : (Fin G.V.dV → ℝ) ≃ₗ[ℝ] (Fin G.V.dV → ℝ)}
    (h1 : pm B (G.dev p) = G.dev p) (h2 : ∀ u v, G.V.Ωf (B u) (B v) = G.V.Ωf u v) {W : Set G.Mt}
    (hW : W ∈ 𝓝 p) : ∀ᶠ q in 𝓝 p, ∃ q' ∈ W, G.dev q' = pm B (G.dev q) := by
  have h3 : G.dev '' W ∈ Filter.map G.dev (𝓝 p) := image_mem_map hW
  rw [map_dev, mem_nhdsWithin_iff_eventually] at h3
  have h4 : Tendsto (fun q => pm B (G.dev q)) (𝓝 p) (𝓝 (G.dev p)) := by
    have := ((Sat22M.continuous_pm B).comp G.dev_cont).tendsto p
    rwa [Function.comp_apply, h1] at this
  filter_upwards [h4.eventually h3] with q hq
  obtain ⟨q', a1, a2⟩ := hq ((h2 _ _).trans (G.dev_area q))
  exact ⟨q', a1, a2⟩

/-- (D) **the local group of `M` at the image of `p`** -/
def locGroup (p : G.Mt) : Subgroup ((Fin G.V.dV → ℝ) ≃ₗ[ℝ] (Fin G.V.dV → ℝ)) where
  carrier := {B | pm B (G.dev p) = G.dev p ∧ (∀ u v, G.V.Ωf (B u) (B v) = G.V.Ωf u v) ∧
    ∀ᶠ r : G.Mt × G.Mt in 𝓝 (p, p), G.dev r.2 = pm B (G.dev r.1) →
      germ 𝔐 G r.1 = germ 𝔐 G r.2}
  one_mem' := by
    refine ⟨rfl, fun _ _ => rfl, ?_⟩
    obtain ⟨U, hU, hinj⟩ := isLocallyInjective_iff_nhds.1 G.isLocallyInjective_dev p
    filter_upwards [(continuous_fst.tendsto (p, p)).eventually hU,
      (continuous_snd.tendsto (p, p)).eventually hU] with r a1 a2 h
    have h1 : r.2 = r.1 := hinj a2 a1 h
    rw [h1]
  mul_mem' := by
    rintro B C ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩
    refine ⟨?_, fun u v => ?_, ?_⟩
    · exact (congrArg (pm B) c1).trans b1
    · exact (b2 _ _).trans (c2 _ _)
    · rw [nhds_prod_eq] at b3 c3 ⊢
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 b3
      obtain ⟨P', hP', Q', hQ', hPQ'⟩ := Filter.eventually_prod_iff.1 c3
      refine Filter.eventually_prod_iff.2 ⟨_, hP'.and (exists_move c1 c2 (hP.and hQ')), _, hQ,
        fun {q} hq {q'} hq' h => ?_⟩
      obtain ⟨a1, w, ⟨a2, a3⟩, a4⟩ := hq
      exact (hPQ' a1 a3 a4).trans (hPQ a2 hq' (h.trans (congrArg (pm B) a4).symm))
  inv_mem' := by
    rintro B ⟨b1, b2, b3⟩
    have hs : ∀ z, pm B (pm B⁻¹ z) = z := fun z =>
      Prod.ext (B.apply_symm_apply z.1) (B.apply_symm_apply z.2)
    have hs' : ∀ z, pm B⁻¹ (pm B z) = z := fun z =>
      Prod.ext (B.symm_apply_apply z.1) (B.symm_apply_apply z.2)
    refine ⟨?_, fun u v => ?_, ?_⟩
    · conv_lhs => rw [← b1]
      exact hs' _
    · rw [← b2 (B⁻¹ u) (B⁻¹ v)]
      exact congrArg₂ (fun a b => G.V.Ωf a b) (B.apply_symm_apply u) (B.apply_symm_apply v)
    · filter_upwards [(continuous_swap.tendsto (p, p)).eventually b3] with r hr h
      exact (hr (by
        show G.dev r.1 = pm B (G.dev r.2)
        rw [h, hs])).symm

variable {𝔐 G}

lemma mem_locGroup {p : G.Mt} {B : (Fin G.V.dV → ℝ) ≃ₗ[ℝ] (Fin G.V.dV → ℝ)} :
    B ∈ locGroup 𝔐 G p ↔ pm B (G.dev p) = G.dev p ∧ (∀ u v, G.V.Ωf (B u) (B v) = G.V.Ωf u v) ∧
      ∀ᶠ r : G.Mt × G.Mt in 𝓝 (p, p), G.dev r.2 = pm B (G.dev r.1) →
        germ 𝔐 G r.1 = germ 𝔐 G r.2 := Iff.rfl

/-- **the local group is finite** -/
theorem finite_locGroup (H : 𝔐.CoverGeom) (p : G.Mt) :
    (locGroup 𝔐 G p : Set ((Fin G.V.dV → ℝ) ≃ₗ[ℝ] (Fin G.V.dV → ℝ))).Finite := by
  have he := chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) (G.pr p : X)
  have hx := mem_chart_source (PeriodSpace (abelianPeriodDim g m)) (G.pr p : X)
  set e := chartAt (PeriodSpace (abelianPeriodDim g m)) (G.pr p : X)
  obtain ⟨ι, hιi, hι⟩ := G.chart p _ he hx
  obtain ⟨𝒯, hfin, hgood, hlist⟩ := near_iso H he hx he hx
  refine (hfin.biUnion (t := fun T => {B | ∀ v, ι (B v) = T (ι v)}) fun T _ => ?_).subset ?_
  · refine Set.Subsingleton.finite fun B hB B' hB' => LinearEquiv.ext fun v => hιi ?_
    exact (hB v).trans (hB' v).symm
  rintro B ⟨b1, b2, b3⟩
  have h3 : Tendsto (fun r : G.Mt × G.Mt => (G.pr r.1, G.pr r.2)) (𝓝 (p, p))
      (𝓝 (G.pr p, G.pr p)) :=
    ((G.pr_cont.comp continuous_fst).prodMk (G.pr_cont.comp continuous_snd)).tendsto _
  have h4 := b3.and (h3.eventually hlist)
  rw [nhds_prod_eq] at h4
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 h4
  have := hfin.to_subtype
  obtain ⟨⟨T, hT⟩, hj⟩ := exists_top (G := G) (p := p)
    (V := fun T : 𝒯 => LinearMap.ker (T.1.toLinearMap ∘ₗ ι - ι ∘ₗ B.toLinearMap)) (by
      filter_upwards [exists_move b1 b2 (hQ.and hι), hP, hι] with q ⟨q', ⟨a1, a2⟩, a3⟩ a4 a5
      obtain ⟨c1, c2⟩ := hPQ a4 a1
      obtain ⟨T, hT, h5⟩ := c2 ((uproj_eq_iff 𝔐).1 (F_eq_of_germ (c1 a3) H))
      rw [show e (G.pr q' : X) = _ from a2, a3, a5] at h5
      refine ⟨⟨T, hT⟩, ?_, ?_⟩
      · exact sub_eq_zero.2 (congrArg Prod.fst h5).symm
      · exact sub_eq_zero.2 (congrArg Prod.snd h5).symm)
  refine mem_iUnion₂.2 ⟨T, hT, fun v => ?_⟩
  have h6 : v ∈ LinearMap.ker (T.toLinearMap ∘ₗ ι - ι ∘ₗ B.toLinearMap) := by
    rw [show LinearMap.ker (T.toLinearMap ∘ₗ ι - ι ∘ₗ B.toLinearMap) = ⊤ from hj]; trivial
  exact (sub_eq_zero.1 h6).symm

/-- the element of the local group of a change of the marking that preserves the row space -/
lemma exists_locGroup {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) {p : G.Mt}
    (hx : (G.pr p : X) ∈ e.source)
    {T : (Fin (abelianPeriodDim g m) → ℝ) ≃ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}
    (hT : Good 𝔐 e e (G.pr p : X) (G.pr p : X) T)
    {ι : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)} (hιi : Function.Injective ι)
    (hι : ∀ᶠ r in 𝓝 p, e (G.pr r : X) = (ι (G.dev r).1, ι (G.dev r).2))
    (hW : ∀ v, T (ι v) ∈ LinearMap.range ι) :
    ∃ B ∈ locGroup 𝔐 G p, ∀ v, ι (B v) = T (ι v) := by
  choose b hb using hW
  let L : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
    { toFun := b
      map_add' := fun u v => hιi (by simp only [hb, map_add])
      map_smul' := fun c v => hιi (by simp only [hb, map_smul, RingHom.id_apply]) }
  have hL : Function.Injective L := fun u v h => by
    have h1 : ι (b u) = ι (b v) := congrArg ι h
    rw [hb, hb] at h1
    exact hιi (T.injective h1)
  let B := LinearEquiv.ofInjectiveEndo L hL
  have hB : ∀ v, ι (B v) = T (ι v) := hb
  have hpair : ∀ {q q' : G.Mt}, e (G.pr q : X) = (ι (G.dev q).1, ι (G.dev q).2) →
      e (G.pr q' : X) = (ι (G.dev q').1, ι (G.dev q').2) →
      (e (G.pr q' : X) = pm T (e (G.pr q : X)) ↔ G.dev q' = pm B (G.dev q)) := by
    intro q q' h1 h2
    rw [h1, h2]
    constructor
    · intro h
      refine Prod.ext (hιi ?_) (hιi ?_)
      · exact (congrArg Prod.fst h).trans (hB _).symm
      · exact (congrArg Prod.snd h).trans (hB _).symm
    · intro h
      rw [h]; exact Prod.ext (hB _) (hB _)
  have hW : ∀ v, T (ι v) ∈ LinearMap.range ι := fun v => ⟨_, hb v⟩
  refine ⟨B, ⟨((hpair hι.self_of_nhds hι.self_of_nhds).1 hT.1).symm, fun u v => ?_, ?_⟩, hB⟩
  · refine form_eq (Om := G.V.Ωf) (Om' := G.V.Ωf.compl₁₂ B.toLinearMap B.toLinearMap)
      (z₀ := G.dev p) (G.dev_area p) ?_ u v
    rw [← map_dev, eventually_map]
    filter_upwards [step he hx hx hT hι hιi hι hW hι, hι] with q ⟨q', a1, a2, _⟩ a3
    have h1 := (hpair a3 a1).1 a2
    have h2 := G.dev_area q'
    rw [h1] at h2
    exact h2
  · filter_upwards [eventually_germ rfl he he hx hx hT hιi hι hιi hι hW,
      (continuous_fst.tendsto (p, p)).eventually hι,
      (continuous_snd.tendsto (p, p)).eventually hι] with r a1 a2 a3 h
    exact a1 ((hpair a2 a3).2 h)

/-- **near `p` two points of the marked cover have the same image in `M` if and only if their rows
differ by an element of the local group** -/
theorem germ_eq_iff_locGroup (H : 𝔐.CoverGeom) (p : G.Mt) :
    ∀ᶠ r : G.Mt × G.Mt in 𝓝 (p, p), germ 𝔐 G r.1 = germ 𝔐 G r.2 ↔
      ∃ B ∈ locGroup 𝔐 G p, G.dev r.2 = pm B (G.dev r.1) := by
  have he := chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) (G.pr p : X)
  have hx := mem_chart_source (PeriodSpace (abelianPeriodDim g m)) (G.pr p : X)
  set e := chartAt (PeriodSpace (abelianPeriodDim g m)) (G.pr p : X)
  obtain ⟨ι, hιi, hι⟩ := G.chart p _ he hx
  obtain ⟨𝒯, hfin, hgood, hlist⟩ := near_iso H he hx he hx
  have hpr : ∀ q : G.Mt, Tendsto (fun r : G.Mt => (G.pr r : X)) (𝓝 q) (𝓝 (G.pr q : X)) :=
    fun q => (continuous_subtypeVal.comp G.pr_cont).tendsto q
  have h1 : Tendsto (fun r : G.Mt × G.Mt => r.1) (𝓝 (p, p)) (𝓝 p) := continuous_fst.tendsto _
  have h2 : Tendsto (fun r : G.Mt × G.Mt => r.2) (𝓝 (p, p)) (𝓝 p) := continuous_snd.tendsto _
  have h3 : ∀ q q' : G.Mt, Tendsto (fun r : G.Mt × G.Mt => (G.pr r.1, G.pr r.2)) (𝓝 (q, q'))
      (𝓝 (G.pr q, G.pr q')) := fun q q' =>
    ((G.pr_cont.comp continuous_fst).prodMk (G.pr_cont.comp continuous_snd)).tendsto _
  filter_upwards [(eventually_all_finite (finite_locGroup H p)).2 fun B hB => hB.2.2,
    h1.eventually hι.eventually_nhds, h2.eventually hι.eventually_nhds,
    ((h3 p p).eventually hlist).eventually_nhds,
    h1.eventually ((hpr p).eventually (e.open_source.mem_nhds hx)),
    h2.eventually ((hpr p).eventually (e.open_source.mem_nhds hx))] with r a1 a2 a3 a4 a5 a6
  refine ⟨fun h => ?_, fun ⟨B, hB, h⟩ => a1 B hB h⟩
  obtain ⟨q, q'⟩ := r
  simp only at a2 a3 a5 a6 h ⊢
  -- the maps of the list that do not carry `q` to `q'` can be left out
  have a7 : ∀ᶠ r : G.Mt × G.Mt in 𝓝 (q, q'), ∀ T ∈ 𝒯, e (G.pr q' : X) ≠ pm T (e (G.pr q : X)) →
      e (G.pr r.2 : X) ≠ pm T (e (G.pr r.1 : X)) := by
    refine (eventually_all_finite hfin).2 fun T _ => ?_
    by_cases hne : e (G.pr q' : X) = pm T (e (G.pr q : X))
    · exact Eventually.of_forall fun _ h => absurd hne h
    · have t1 : ContinuousAt (fun r : G.Mt × G.Mt => e (G.pr r.2 : X)) (q, q') :=
        ContinuousAt.comp (g := e) (f := fun r : G.Mt × G.Mt => (G.pr r.2 : X)) (e.continuousAt a6)
          ((continuous_subtypeVal.comp (G.pr_cont.comp continuous_snd)).continuousAt)
      have t2 : ContinuousAt (fun r : G.Mt × G.Mt => pm T (e (G.pr r.1 : X))) (q, q') :=
        (Sat22M.continuous_pm T).continuousAt.comp
          (ContinuousAt.comp (g := e) (f := fun r : G.Mt × G.Mt => (G.pr r.1 : X))
            (e.continuousAt a5)
            ((continuous_subtypeVal.comp (G.pr_cont.comp continuous_fst)).continuousAt))
      exact (t1.ne_iff_eventually_ne t2 |>.1 hne).mono fun _ h _ => h
  have a8 := a4.and a7
  rw [nhds_prod_eq] at a8
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 a8
  let 𝒯' := {T | T ∈ 𝒯 ∧ e (G.pr q' : X) = pm T (e (G.pr q : X))}
  have := (hfin.subset (show 𝒯' ⊆ 𝒯 from fun T hT => hT.1)).to_subtype
  obtain ⟨⟨T, hT, hTq⟩, hj⟩ := exists_top (G := G) (p := q)
    (V := fun T : 𝒯' => (LinearMap.range ι).comap (T.1.toLinearMap ∘ₗ ι)) (by
      filter_upwards [germ_le_iff.1 h.le _ (hQ.and a3), hP, a2] with w ⟨w', ⟨c1, c2⟩, c3⟩ c4 c5
      obtain ⟨d1, d2⟩ := hPQ c4 c1
      obtain ⟨T, hT, h5⟩ := d1 ((uproj_eq_iff 𝔐).1 c3.symm)
      have h6 : e (G.pr q' : X) = pm T (e (G.pr q : X)) := by
        by_contra hne
        exact d2 T hT hne h5
      rw [show e (G.pr w' : X) = _ from c2, c5] at h5
      exact ⟨⟨T, hT, h6⟩, ⟨_, congrArg Prod.fst h5⟩, ⟨_, congrArg Prod.snd h5⟩⟩)
  have hW : ∀ v, T (ι v) ∈ LinearMap.range ι := fun v => by
    have h6 : v ∈ (LinearMap.range ι).comap (T.toLinearMap ∘ₗ ι) := by
      rw [show (LinearMap.range ι).comap (T.toLinearMap ∘ₗ ι) = ⊤ from hj]; trivial
    exact h6
  obtain ⟨B, hB, hBι⟩ := exists_locGroup he hx (hgood T hT) hιi hι hW
  refine ⟨B, hB, ?_⟩
  rw [a3.self_of_nhds, a2.self_of_nhds] at hTq
  exact Prod.ext (hιi ((congrArg Prod.fst hTq).trans (hBι _).symm))
    (hιi ((congrArg Prod.snd hTq).trans (hBι _).symm))

/-- **`M` is an orbifold** (tex 749–756, 768–777): for every point `n` of `M` there are a bilinear
form `Ω` on `V = ℝ^d`, a point `z` of the area-one locus `{Ω(x, y) = 1}` of `V × V`, a finite group
`Δ` of linear bijections of `V` that preserve `Ω` and fix `z`, a `Δ`-invariant neighbourhood `O` of
`z` in the locus, and a map `ψ` with `ψ z = n` that is continuous and open on `O` and whose fibres
in `O` are the `Δ`-orbits: `ψ` identifies `O/Δ` with a neighbourhood of `n` -/
theorem orbifold_chart {z₀ : UStr 𝔐} (H : 𝔐.CoverGeom) (hG : Setup 𝔐 G z₀) (n : OrbitSrc 𝔐 z₀) :
    ∃ (d : ℕ) (Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ) (z : PeriodSpace d)
      (Δ : Subgroup ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ))) (O : Set (PeriodSpace d))
      (ψ : PeriodSpace d → OrbitSrc 𝔐 z₀),
      Om z.1 z.2 = 1 ∧ Finite Δ ∧ (∀ B ∈ Δ, pm B z = z ∧ ∀ u v, Om (B u) (B v) = Om u v) ∧
      O ⊆ {y | Om y.1 y.2 = 1} ∧ (∀ y ∈ O, O ∈ 𝓝[{y | Om y.1 y.2 = 1}] y) ∧ z ∈ O ∧
      (∀ B ∈ Δ, ∀ y ∈ O, pm B y ∈ O) ∧ ψ z = n ∧
      (∀ y ∈ O, Filter.map ψ (𝓝[O] y) = 𝓝 (ψ y)) ∧
      ∀ y ∈ O, ∀ y' ∈ O, ψ y = ψ y' ↔ ∃ B ∈ Δ, y' = pm B y := by
  classical
  obtain ⟨p, rfl⟩ := surjective_toM H hG n
  have hM : Nonempty G.Mt := ⟨p⟩
  -- a neighbourhood of `p` on which all holds
  have h1 := germ_eq_iff_locGroup H p
  rw [nhds_prod_eq] at h1
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 h1
  obtain ⟨U₁, hU₁, hinj⟩ := isLocallyInjective_iff_nhds.1 G.isLocallyInjective_dev p
  obtain ⟨U, hUs, hUo, hpU⟩ := mem_nhds_iff.1 (Filter.inter_mem (hP.and hQ) hU₁)
  have hinjU : InjOn G.dev U := hinj.mono fun q hq => (hUs hq).2
  let Lo : Set (PeriodSpace G.V.dV) := {y | G.V.Ωf y.1 y.2 = 1}
  have hop : ∀ W : Set G.Mt, IsOpen W → ∀ q ∈ W, G.dev '' W ∈ 𝓝[Lo] (G.dev q) :=
    fun W hW q hq => by rw [← map_dev]; exact image_mem_map (hW.mem_nhds hq)
  -- the group acts on the locus
  have hBL : ∀ B ∈ locGroup 𝔐 G p, ∀ y, pm B y ∈ Lo ↔ y ∈ Lo := fun B hB y => by
    show G.V.Ωf (B y.1) (B y.2) = 1 ↔ _
    rw [hB.2.1]; exact Iff.rfl
  have hBt : ∀ B ∈ locGroup 𝔐 G p, ∀ y ∈ Lo, Tendsto (pm B) (𝓝[Lo] y) (𝓝[Lo] (pm B y)) :=
    fun B hB y hy => tendsto_nhdsWithin_iff.2
      ⟨((Sat22M.continuous_pm B).tendsto y).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun w hw => (hBL B hB w).2 hw⟩
  let O : Set (PeriodSpace G.V.dV) := {y | ∀ B ∈ locGroup 𝔐 G p, pm B y ∈ G.dev '' U}
  have hOU : O ⊆ G.dev '' U := fun y hy => hy 1 (one_mem _)
  have hOL : O ⊆ Lo := fun y hy => by
    obtain ⟨q, -, rfl⟩ := hOU hy; exact G.dev_area q
  have hfin := finite_locGroup H p
  have hOn : ∀ y ∈ O, O ∈ 𝓝[Lo] y := fun y hy => by
    refine (eventually_all_finite hfin).2 fun B hB => ?_
    obtain ⟨q, hq, hqy⟩ := hy B hB
    have h2 := hop U hUo q hq
    rw [hqy] at h2
    exact (hBt B hB y (hOL hy)).eventually h2
  let s : PeriodSpace G.V.dV → G.Mt := Function.invFunOn G.dev U
  have hs : ∀ q ∈ U, s (G.dev q) = q := fun q hq => hinjU.leftInvOn_invFunOn hq
  have hsm : ∀ y ∈ O, s y ∈ U ∧ G.dev (s y) = y := fun y hy => by
    obtain ⟨q, hq, rfl⟩ := hOU hy; rw [hs q hq]; exact ⟨hq, rfl⟩
  have hpO : G.dev p ∈ O := fun B hB => ⟨p, hpU, hB.1.symm⟩
  refine ⟨G.V.dV, G.V.Ωf, G.dev p, locGroup 𝔐 G p, O, fun y => toM H hG (s y), G.dev_area p,
    hfin.to_subtype, fun B hB => ⟨hB.1, hB.2.1⟩, hOL, hOn, hpO, fun B hB y hy C hC => ?_,
    congrArg (toM H hG) (hs p hpU), fun y hy => ?_, fun y hy y' hy' => ?_⟩
  · exact hy (C * B) (mul_mem hC hB)
  · obtain ⟨h2, h3⟩ := hsm y hy
    have h4 : 𝓝[O] y = 𝓝[Lo] y :=
      le_antisymm (nhdsWithin_mono y hOL) (nhdsWithin_le_iff.2 (hOn y hy))
    have h5 : Filter.map s (𝓝[O] y) = 𝓝 (s y) := by
      rw [h4]
      conv_lhs => rw [← h3]
      rw [← map_dev, Filter.map_map]
      refine (Filter.map_congr ?_).trans Filter.map_id
      filter_upwards [hUo.mem_nhds h2] with q hq using hs q hq
    have h6 : (fun y => toM H hG (s y)) = toM H hG ∘ s := rfl
    rw [h6, ← Filter.map_map, h5, (isOpenQuotientMap_toM H hG).map_nhds_eq]
    rfl
  · obtain ⟨h2, h3⟩ := hsm y hy
    obtain ⟨h2', h3'⟩ := hsm y' hy'
    have h4 := hPQ (hUs h2).1.1 (hUs h2').1.2
    simp only [h3, h3'] at h4
    exact (toM_eq_iff H hG).trans h4

end Sat22M
end RationalBilliards
