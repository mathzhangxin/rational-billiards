/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.TripleCoverArea
import RationalBilliards.Sec01_Theorems.CoversOfOneSurface

/-!
# The pulled-back translation structure on an unbranched cover

"Let `Z_χ → Z` be the associated connected unbranched cyclic cover of degree `p`, with the
pulled-back translation structure and marked at its zeros" (tex 6117–6121).

`f : E → S₀` is a covering map with the deck group `ℤ/p` (`IsAddQuotientCoveringMap`), `E` compact
and connected, and `a` is a translation structure on `S₀`.

* `exists_pulled`: `f^* a` is the form of a translation structure on `E`, marked at the points over
  the marked points, with the same orders;
* `flatArea_pulled`: its area is `p` times the area of `a`;
* **`exists_coverStructure`**: the cover with the pulled-back form, marked at the points over the
  marked points;
* `exists_coverSurface`: for a marked surface `Z` of area one this gives a marked surface of area
  one with the underlying space `E`, lengths divided by `√p`, and `f` is an unbranched cover of
  degree `p`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics Function
open scoped ENNReal Manifold

namespace RationalBilliards
namespace Sat22

open Sat11Top Sat12Com Cx Sat13 Sec13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

variable {E : Type} [TopologicalSpace E] [T2Space E] [CompactSpace E] [ConnectedSpace E]
  {f : E → S₀}

/-- **the pulled back form is the form of a translation structure** -/
theorem exists_pulled (a : TranslationStructure S₀ p₀ κ)
    (hf : IsLocalHomeomorph f) {m' : ℕ} {q : Fin m' → E} (hqi : Injective q)
    (hq : f ⁻¹' range p₀ = range q) {κ' : Fin m' → ℕ}
    (hκ : ∀ i, κ' i = ordFun p₀ κ (f (q i))) :
    ∃ (_ : ChartedSpace ℂ E) (_ : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) E)
      (b : TranslationStructure E q κ'),
      ∀ t ∉ range q, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f t ∧ cv b t = pul f (cv a) t := by
  obtain ⟨e, he⟩ := exists_baseCharts a
  choose φ hφ hφf using hf
  let χ : E → OpenPartialHomeomorph E ℂ := fun t => (φ t).trans (e (f t))
  have hmem : ∀ t, t ∈ (χ t).source := fun t => by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hφ t, by rw [mem_preimage, ← hφf]; exact he.mem _⟩
  have hpow : ∀ t, ∀ u ∈ (χ t).source, f u ∈ (e (f t)).source ∧ χ t u = e (f t) (f u) :=
    fun t u hu => by
      rw [OpenPartialHomeomorph.trans_source] at hu
      have h1 := hu.2
      rw [mem_preimage, ← hφf] at h1
      refine ⟨h1, ?_⟩
      change e (f t) (φ t u) = _
      rw [← hφf]
  have hzero : ∀ t, χ t t = 0 := fun t => by rw [(hpow t t (hmem t)).2, he.zero]
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => by
    rw [hφf t]; exact (φ t).continuousAt (hφ t)
  let H : ConeAtlas E :=
    { chart := χ
      deg := fun t => ordFun p₀ κ (f t) + 1
      deg_ne := fun t => Nat.succ_ne_zero _
      mem := hmem
      centre := hzero
      compat := fun x y w hx hy => by
        have h1 := he.compat (f x) (f y) (f w) (hpow x w hx).1 (hpow y w hy).1
        filter_upwards [(hfc.tendsto w).eventually h1, (χ x).open_source.mem_nhds hx,
          (χ y).open_source.mem_nhds hy] with u h2 hux huy
        rw [(hpow x u hux).2, (hpow y u huy).2, (hpow x w hx).2, (hpow y w hy).2]
        exact h2 }
  have hnm : ∀ t ∉ range q, f t ∉ range p₀ := fun t ht h => ht (hq ▸ h)
  let _ : ChartedSpace ℂ E := H.charted
  have hM : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) E := H.isManifold_real _
  have hM1 : IsManifold 𝓘(ℝ, ℂ) 1 E := H.isManifold_real _
  have hat : ∀ t, χ t ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) 1 E := fun t =>
    IsManifold.subset_maximalAtlas (mem_range_self (f := H.chart) t)
  have hc1 : ∀ t, ∀ u ∈ (χ t).source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (χ t) u := fun t u hu =>
    contMDiffAt_of_mem_maximalAtlas (hat t) hu
  have hc2 : ∀ t, ∀ z ∈ (χ t).target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (χ t).symm z := fun t z hz =>
    contMDiffAt_symm_of_mem_maximalAtlas (hat t) hz
  have h0t : ∀ t, (0 : ℂ) ∈ (χ t).target := fun t => by
    rw [← hzero t]; exact (χ t).map_source (hmem t)
  let b : TranslationStructure E q κ' := H.structureOn hqi
    (fun i => by
      change ordFun p₀ κ (f (q i)) + 1 = _
      rw [hκ])
    (fun t ht => by
      change ordFun p₀ κ (f t) + 1 = _
      rw [ordFun_unmarked (hnm t ht)])
    (fun t => hc1 t t (hmem t)) (fun t => hc2 t 0 (h0t t))
  have hprc : ∀ t, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f t := fun t => by
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun u => (e (f t)).symm (χ t u)) t :=
      ContMDiffAt.comp (g := (e (f t)).symm) t (by
        rw [hzero]
        refine he.c1_symm _ _ ?_
        rw [← he.zero (f t)]; exact (e (f t)).map_source (he.mem _)) (hc1 t t (hmem t))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(χ t).open_source.mem_nhds (hmem t)] with u hu
    rw [(hpow t u hu).2, (e (f t)).left_inv (hpow t u hu).1]
  refine ⟨inferInstance, hM, b, fun t ht => ⟨hprc t, ?_⟩⟩
  have hdeg : H.deg t = 1 := by
    change ordFun p₀ κ (f t) + 1 = _
    rw [ordFun_unmarked (hnm t ht)]
  have a1 : cv b t = dm (χ t) t := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hz : χ t ∈ atlas ℂ (Cx b) := mem_range_self (f := H.chart) t
    have b1 := cov_coeff (α := b) (z := χ t) hz (y := t) (hmem t) v
    have b2 : (om b).coeff (χ t) (Z b (χ t) t) = H.deg t * (χ t t) ^ (H.deg t - 1) :=
      H.coeff_form t ((χ t).map_source (hmem t))
    rw [cv_apply, b1, b2, hdeg]
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul]
    rfl
  have a2 : HD (χ t) (dm (χ t) t) t := HD.of_contMDiffAt (hc1 t t (hmem t))
  have a3 := (he.hd (f t) (f t) (he.mem _)).comp (HD.of_contMDiffAt (hprc t))
  have a4 : HD (χ t) (pul f (cv a) t) t := by
    refine a3.congr ?_
    filter_upwards [(χ t).open_source.mem_nhds (hmem t)] with u hu
    rw [(hpow t u hu).2, ordFun_unmarked (hnm t ht), zero_add, pow_one]
  rw [a1, a2.unique a4]

section Area

variable {m' : ℕ} {q : Fin m' → E} {κ' : Fin m' → ℕ} [ChartedSpace ℂ E]
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) E] {a : TranslationStructure S₀ p₀ κ}
  {b : TranslationStructure E q κ'}

/-- the derivative of the projection in charts -/
lemma det_rel (h : ∀ t ∉ range q, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f t ∧ cv b t = pul f (cv a) t)
    {z : OpenPartialHomeomorph (Cx b) ℂ}
    (hz : z ∈ atlas ℂ (Cx b)) {w : OpenPartialHomeomorph (Cx a) ℂ} (hw : w ∈ atlas ℂ (Cx a))
    {u : ℂ} (hu : u ∈ z.target) (hq : Zs b z u ∉ range q)
    (hfu : toC a (f (Zs b z u)) ∈ w.source) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun u => Z a w (f (Zs b z u))) D u ∧
      |D.det| * ‖(om a).coeff w (Z a w (f (Zs b z u)))‖ ^ 2 = 1 * ‖(om b).coeff z u‖ ^ 2 := by
  have h0 := (h _ hq).1
  have h1 := ((contMDiffAt_Zs hz hu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h2 := ((contMDiffAt_Z hw hfu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h3 := HasMFDerivAt.comp u (HasMFDerivAt.comp (Zs b z u) h2
    (h0.mdifferentiableAt one_ne_zero).hasMFDerivAt) h1
  let D : ℂ →L[ℝ] ℂ := ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z a w) (f (Zs b z u))).comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Zs b z u))).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs b z) u)
  refine ⟨D, h3.hasFDerivAt, ?_⟩
  set c : ℂ := (om a).coeff w (Z a w (f (Zs b z u))) with hc
  set d : ℂ := (om b).coeff z u with hd
  have key : ∀ v : ℂ, c * D v = d * v := by
    intro v
    let v' : ℂ := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs b z) u) v
    have e2 : a.complexCovector (f (Zs b z u)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Zs b z u) v') =
        b.complexCovector (Zs b z u) v' :=
      (congrArg (fun L : ℂ →L[ℝ] ℂ => L v') (h _ hq).2).symm
    have e5 : b.complexCovector (Zs b z u) v' = d * v := by
      rw [cov_coeff hz (Zs_mem hu), mfderiv_Z_Zs hz hu, Z_Zs hu]
    rw [e5] at e2
    rw [← e2]
    exact (cov_coeff hw hfu _).symm
  have e3 : ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →L[ℝ] ℂ).comp D =
      ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ) :=
    ContinuousLinearMap.ext fun v => by
      have := key v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [mul_comm, this, mul_comm v]
  have e4 := congrArg ContinuousLinearMap.det e3
  rw [det_mul_complex] at e4
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp] at e4
  have e5 := det_mul_complex c
  simp only [ContinuousLinearMap.det] at e5
  rw [e5] at e4
  have h5 := congrArg abs e4
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖c‖), abs_of_nonneg (sq_nonneg ‖d‖)] at h5
  rw [mul_comm, one_mul]; exact h5

/-- the area of a small sheet -/
lemma sheet (hfc : Continuous f) (hfo : IsOpenMap f)
    (h : ∀ t ∉ range q, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f t ∧ cv b t = pul f (cv a) t)
    {ν' : Measure (Cx b)} {ν : Measure (Cx a)}
    (hν' : IsEnergy (om b) ν') (hν : IsEnergy (om a) ν) {x : E}
    (hx : x ∉ range q) : ∃ O ∈ 𝓝 x, ∀ V : Set (Cx b), IsOpen V → V ⊆ O →
      InjOn f V → ∀ D : Set (Cx a), MeasurableSet D →
        ν ((f '' V : Set S₀) ∩ D : Set S₀) = ν' (V ∩ (f ⁻¹' D : Set E) : Set E) := by
  let P : Cx b → Cx a := f
  have hP : Continuous P := hfc
  have hPo : IsOpenMap P := hfo
  set z := chartAt ℂ (toC b x)
  set w := chartAt ℂ (toC a (f x))
  have hz : z ∈ atlas ℂ (Cx b) := chart_mem_atlas ℂ _
  have hw : w ∈ atlas ℂ (Cx a) := chart_mem_atlas ℂ _
  let O : Set (Cx b) := (z.source ∩ P ⁻¹' w.source) ∩ (range q)ᶜ
  have hO : IsOpen O := (z.open_source.inter (w.open_source.preimage hP)).inter
    (isOpen_unmarked q)
  refine ⟨O, hO.mem_nhds ⟨⟨mem_chart_source ℂ _, mem_chart_source ℂ (toC a (f x))⟩, hx⟩,
    fun V hV hVO hi D hD => ?_⟩
  have e1 : (P '' V ∩ D : Set (Cx a)) = P '' (V ∩ P ⁻¹' D) := (image_inter_preimage P V D).symm
  have h1 := energy_piece hν' hν (f := P) (c := 1) zero_le_one hz hw (s := V ∩ P ⁻¹' D)
    (fun y hy => (hVO hy.1).1.1) (fun y hy => (hVO hy.1).1.2) (hi.mono inter_subset_left)
    (hV.measurableSet.inter (hP.measurable hD))
    (by rw [← e1]; exact (hPo V hV).measurableSet.inter hD)
    fun u hu hus => det_rel h hz hw hu (hVO hus.1).2 (hVO hus.1).1.2
  rw [← e1, ENNReal.ofReal_one, one_mul] at h1
  exact h1

/-- **the area upstairs is `p` times the area downstairs** -/
theorem flatArea_pulled {p : ℕ} [NeZero p] [AddAction (ZMod p) E]
    (hf : IsAddQuotientCoveringMap f (ZMod p)) (hq : f ⁻¹' range p₀ = range q)
    (h : ∀ t ∉ range q, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f t ∧ cv b t = pul f (cv a) t) :
    flatArea b = p * flatArea a := by
  classical
  let P : Cx b → Cx a := f
  have hP : Continuous P := hf.continuous
  have hPo : IsOpenMap P := hf.isLocalHomeomorph.isOpenMap
  have hcts : ∀ g : ZMod p, Continuous fun x : E => g +ᵥ x := fun g => hf.continuous_const_vadd g
  let ν' : Measure (Cx b) := energyMeas (S₀ := E) b b.ω
  let ν : Measure (Cx a) := energyMeas (S₀ := S₀) a a.ω
  have hν' : IsEnergy (om b) ν' := energyMeas_spec b b.ω
  have hν : IsEnergy (om a) ν := energyMeas_spec a a.ω
  have : SecondCountableTopology (Cx a) := ChartedSpace.secondCountable_of_sigmaCompact ℂ (Cx a)
  -- small evenly covered sets
  have key : ∀ y : Cx a, y ∉ range p₀ → ∃ W : Set (Cx a), IsOpen W ∧ y ∈ W ∧
      ∀ D ⊆ W, MeasurableSet D → ν' (P ⁻¹' D) = p * ν D := by
    intro y hy
    obtain ⟨x, rfl⟩ := hf.surjective y
    have hx : ∀ g : ZMod p, g +ᵥ x ∉ range q := fun g hg => hy (by
      rw [← hq] at hg
      have h1 : f (g +ᵥ x) ∈ range p₀ := hg
      rwa [hf.map_vadd g] at h1)
    choose O hO H using fun g => sheet hf.continuous hPo h hν' hν (hx g)
    obtain ⟨U, hU, hdis⟩ := hf.disjoint x
    obtain ⟨V, hVs, hV, hxV⟩ := mem_nhds_iff.1 (inter_mem hU
      ((Filter.iInter_mem (s := fun g => (fun v => g +ᵥ v) ⁻¹' O g)).2 fun g =>
        (hcts g).continuousAt.preimage_mem_nhds (hO g)))
    have hdj : ∀ g g' : ZMod p, ∀ v ∈ V, ∀ v' ∈ V, g +ᵥ v = g' +ᵥ v' → g = g' := by
      intro g g' v hv v' hv' e
      have h1 : (-g' + g) +ᵥ v = v' := by rw [add_vadd, e, neg_vadd_vadd]
      have h2 := hdis _ ⟨v', ⟨v, (hVs hv).1, h1⟩, (hVs hv').1⟩
      exact (neg_add_eq_zero.1 h2).symm
    have hi : ∀ g : ZMod p, InjOn f ((fun v => g +ᵥ v) '' V) := by
      rintro g _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ e
      dsimp only at e
      rw [hf.map_vadd, hf.map_vadd] at e
      obtain ⟨k, hk⟩ := hf.apply_eq_iff_mem_orbit.1 e
      have hk : k +ᵥ v' = v := hk
      have h1 := hdj k 0 v' hv' v hv (by rw [hk, zero_vadd])
      rw [h1, zero_vadd] at hk
      rw [hk]
    let Vg : ZMod p → Set (Cx b) := fun g => ((fun v : E => g +ᵥ v) '' V : Set E)
    have hVo : ∀ g, IsOpen (Vg g) := fun g => by
      have e : Vg g = ((fun v => -g +ᵥ v) ⁻¹' V : Set E) := by
        refine Set.ext fun (v : E) => ?_
        constructor
        · rintro ⟨w, hw, rfl⟩
          change -g +ᵥ (g +ᵥ w : E) ∈ V
          rwa [neg_vadd_vadd]
        · intro hv; exact ⟨(-g +ᵥ (v : E) : E), hv, vadd_neg_vadd g (v : E)⟩
      rw [e]; exact hV.preimage (hcts (-g))
    refine ⟨P '' V, hPo V hV, ⟨x, hxV, rfl⟩, fun D hDW hD => ?_⟩
    have hDm : MeasurableSet (P ⁻¹' D) := hP.measurable hD
    have him : ∀ g : ZMod p, f '' ((fun v => g +ᵥ v) '' V) = f '' V := fun g => by
      rw [image_image]; exact image_congr fun v _ => hf.map_vadd g
    have h1 : ∀ g, ν' (Vg g ∩ P ⁻¹' D) = ν D := fun g => by
      have h2 := H g (Vg g) (hVo g) (by
        rintro _ ⟨v, hv, rfl⟩; exact mem_iInter.1 (hVs hv).2 g) (hi g) D hD
      have h2 := (congrArg (fun A : Set S₀ => ν (A ∩ D : Set S₀)) (him g)).symm.trans h2
      have f₀ : (f '' V ∩ D : Set S₀) = D := inter_eq_right.2 hDW
      rw [f₀] at h2
      exact h2.symm
    have hun : P ⁻¹' D = ⋃ g, Vg g ∩ P ⁻¹' D := by
      ext v
      rw [mem_iUnion]
      constructor
      · intro hv
        obtain ⟨w, hw, e⟩ := hDW hv
        obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.1 (show f v = f w from e.symm)
        exact ⟨g, ⟨w, hw, hg⟩, hv⟩
      · rintro ⟨g, hg⟩; exact hg.2
    rw [hun, measure_iUnion (fun g g' hg => disjoint_left.2 ?_)
      fun g => (hVo g).measurableSet.inter hDm]
    · rw [tsum_congr h1, ENNReal.tsum_const, ENat.card_eq_coe_natCard, Nat.card_zmod]; rfl
    · rintro _ ⟨⟨v, hv, rfl⟩, -⟩ ⟨⟨v', hv', e⟩, -⟩
      exact hg (hdj g g' v hv v' hv' e.symm)
  choose! W hW hyW hWD using key
  obtain ⟨c, hcs, hcc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (α := Cx a)
    (s := (range p₀)ᶜ) (f :=
        W) fun y hy => mem_nhdsWithin_of_mem_nhds ((hW y hy).mem_nhds (hyW y hy))
  obtain ⟨y₀, hy₀⟩ := exists_regular p₀
  have hcne : c.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcov hy₀)
    exact ⟨y, hy⟩
  obtain ⟨φ, rfl⟩ := hcc.exists_eq_range hcne
  have hφ : ∀ n, φ n ∉ range p₀ := fun n => hcs (mem_range_self n)
  have hfin : (range p₀ : Set (Cx a)).Finite := finite_range p₀
  let D : ℕ → Set (Cx a) := disjointed fun n => W (φ n) ∩ (range p₀)ᶜ
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed fun n =>
    (hW _ (hφ n)).measurableSet.inter hfin.measurableSet.compl
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed _
  have hDu : ⋃ n, D n = ((range p₀)ᶜ : Set (Cx a)) := by
    rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun n => inter_subset_right) fun y hy => ?_
    obtain ⟨_, ⟨n, rfl⟩, h1⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion.2 ⟨n, h1, hy⟩
  have hDW : ∀ n, D n ⊆ W (φ n) := fun n => (disjointed_subset _ n).trans inter_subset_left
  have a1 : ν univ = ∑' n, ν (D n) := by
    rw [← measure_iUnion hDd hDm, hDu, ← union_compl_self (range p₀ : Set (Cx a))]
    refine le_antisymm ((measure_union_le _ _).trans ?_) (measure_mono subset_union_right)
    rw [hν.finite hfin, zero_add]
  have hpre : P ⁻¹' (range p₀ : Set (Cx a)) = (range q : Set E) := hq
  have a2 : ν' univ = ∑' n, ν' (P ⁻¹' D n) := by
    rw [← measure_iUnion (fun i j hij => (hDd hij).preimage P) (fun n => hP.measurable (hDm n)),
      ← preimage_iUnion, hDu, preimage_compl, hpre, ← union_compl_self (range q : Set (Cx b))]
    have h0 : ν' (range q : Set E) = 0 := hν'.finite (finite_range q)
    exact le_antisymm ((measure_union_le _ _).trans
      ((congrArg (· + _) h0).trans (zero_add _)).le) (measure_mono subset_union_right)
  change ν' univ = p * ν univ
  rw [a1, a2, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => hWD _ (hφ n) _ (hDW n) (hDm n)

end Area

section Surface

open Sat19 Sat21

variable {p : ℕ} [NeZero p] [AddAction (ZMod p) E]

/-- **the cover of a marked translation surface, with the pulled back form**, marked at the points
over the marked points; the orders are those of the points below -/
theorem exists_coverStructure (hinj : Injective p₀) (a : TranslationStructure S₀ p₀ κ)
    {f : E → S₀} (hf : IsAddQuotientCoveringMap f (ZMod p)) :
    ∃ (_ : ChartedSpace ℂ E) (_ : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) E) (m' : ℕ)
      (κ' : Fin m' → ℕ) (q : Fin m' → E) (b : TranslationStructure E q κ'),
      Injective q ∧ f ⁻¹' range p₀ = range q ∧
      (∀ x ∉ range q, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x ∧ cv b x = pul f (cv a) x) ∧
      ∀ i j, f (q i) = p₀ j → κ' i = κ j := by
  classical
  have hcard : ∀ y, Nat.card (f ⁻¹' {y}) = p := fun y => by
    obtain ⟨w, hw⟩ := hf.surjective y
    exact (Nat.card_congr (hf.fiberEquivAddGroup ⟨w, hw⟩)).trans (Nat.card_zmod p)
  have hfin : (f ⁻¹' range p₀).Finite := by
    refine Finite.preimage' (finite_range p₀) fun y _ => ?_
    exact Nat.finite_of_card_ne_zero (by rw [show Nat.card (f ⁻¹' {y}) = p from hcard y]
                                         exact NeZero.ne p)
  have hft := hfin.to_subtype
  let ε := (Finite.equivFin (f ⁻¹' range p₀)).symm
  let q : Fin (Nat.card (f ⁻¹' range p₀)) → E := fun i => ε i
  have hqi : Injective q := Subtype.val_injective.comp ε.injective
  have hq : f ⁻¹' range p₀ = range q := by
    ext x
    constructor
    · intro hx; exact ⟨ε.symm ⟨x, hx⟩, congrArg Subtype.val (ε.apply_symm_apply _)⟩
    · rintro ⟨i, rfl⟩; exact (ε i).2
  obtain ⟨_, hM, b, hb⟩ := exists_pulled a hf.isLocalHomeomorph hqi hq
    (κ' := fun i => ordFun p₀ κ (f (q i))) fun i => rfl
  exact ⟨inferInstance, hM, _, _, q, b, hqi, hq, hb, fun i j hij => by
    rw [hij, ordFun_marked hinj]⟩

/-- **the cover of a marked surface of area one as a marked surface of area one**: the pulled back
form, lengths divided by `√p`, marked at the points over the marked points -/
theorem exists_coverSurface (Z : MarkedSurface) {f : E → Z.T₀}
    (hf : IsAddQuotientCoveringMap f (ZMod p)) :
    ∃ (_ : ChartedSpace ℂ E) (_ : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) E) (m' : ℕ)
      (κ' : Fin m' → ℕ) (q : Fin m' → E) (b : TranslationStructure E q κ') (hinj : Injective q)
      (hpos : 1 ≤ m') (ha : flatArea b = 1),
      IsUnbranchedCover ⟨E, m', κ', q, b, hinj, hpos, ha⟩ Z p f ∧
      ∀ i j, f (q i) = Z.q₀ j → κ' i = Z.κ j := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hcard : ∀ y, Nat.card (f ⁻¹' {y}) = p := fun y => by
    obtain ⟨w, hw⟩ := hf.surjective y
    exact (Nat.card_congr (hf.fiberEquivAddGroup ⟨w, hw⟩)).trans (Nat.card_zmod p)
  obtain ⟨_, hM, m', κ', q, b, hqi, hq, hb, ho⟩ := exists_coverStructure Z.inj Z.β hf
  have hA : flatArea b = p := by rw [flatArea_pulled hf hq hb, Z.area, mul_one]
  have hr : 0 < (√(p : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hp)
  obtain ⟨b', h1, h2⟩ := exists_scaled b hr
  refine ⟨inferInstance, hM, m', κ', q, b', hqi, ?_, ?_, ⟨hf.isCoveringMap, hcard, hq,
    fun x hx => (hb x hx).1.mdifferentiableAt one_ne_zero, fun x hx v => ?_⟩, ho⟩
  · obtain ⟨x, hx⟩ := hf.surjective (Z.q₀ ⟨0, Z.pos⟩)
    have h3 : x ∈ range q := by rw [← hq]; exact ⟨_, hx.symm⟩
    obtain ⟨i, -⟩ := h3
    exact i.pos
  · rw [h2, hA, inv_pow, Real.sq_sqrt hp.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]
  · have h3 : (√(p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp).ne'
    have h4 : Z.β.complexCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) =
        b.complexCovector x v :=
      (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (hb x hx).2).symm
    refine h4.trans ?_
    change _ = _ * b'.complexCovector x v
    rw [h1, Complex.ofReal_inv, mul_inv_cancel_left₀ h3]

end Surface

end Sat22
end RationalBilliards
