/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.VolumeOfCones
import RationalBilliards.OrbitClosure.OrbifoldCharts

/-!
# The affine measure near one point of the level cover, in the rows of the marked cover

Paper v14, tex 749–756: "measures on `M` are lifted to it by counting sheets with orbifold
multiplicity".  Let `p` be a point of the marked cover and `y` a point of the level cover.  The
points `x` near `y` that are the same point of the stratum as a point `q` near `p` have in a period
chart the rows `T ι(q)`, `T` in a finite list of changes of the marking (`near_set`).  The affine
measure of the set of these points, for `q` in a set `E` of rows that is invariant under the local
group at `p`, is a constant multiple of Lebesgue measure of the cone over `E` (`local_measure`).

No `sorry`, no axiom of its own.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal MatrixGroups Matrix Dynamics

namespace RationalBilliards
namespace Sat22M

open Sec13 Moduli Sat19Com Sat20U Sat21 Thm18 CoverProper

set_option linter.unusedSectionVars false

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {G : DevCover (g := g) (κ := κ) μ}

/-- changes of the marking can be composed -/
theorem Good.trans {e e' e'' : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    {x y z : X} {T T' : (Fin (abelianPeriodDim g m) → ℝ) ≃ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}
    (h : Good 𝔐 e e' x y T) (h' : Good 𝔐 e' e'' y z T') (hx : x ∈ e.source)
    (hy : y ∈ e'.source) : Good 𝔐 e e'' x z (T.trans T') := by
  obtain ⟨h1, h2⟩ := h.tendsto hx hy
  refine ⟨by rw [h'.1, h.1]; rfl, ?_⟩
  filter_upwards [h.2, h1.eventually h'.2, h2] with u a1 a2 a3
  rw [e'.right_inv a3] at a2
  exact a1.trans a2

/-- (D) the linear map `(u, v) ↦ (T ι u, T ι v)` on pairs of rows -/
def rowMap {d D : ℕ} (ι : (Fin d → ℝ) →ₗ[ℝ] (Fin D → ℝ)) (T : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D → ℝ)) :
    PeriodSpace d →ₗ[ℝ] PeriodSpace D :=
  (T.toLinearMap ∘ₗ ι).prodMap (T.toLinearMap ∘ₗ ι)

lemma rowMap_apply {d D : ℕ} (ι : (Fin d → ℝ) →ₗ[ℝ] (Fin D → ℝ))
    (T : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D → ℝ)) (v : PeriodSpace d) :
    rowMap ι T v = pm T (ι v.1, ι v.2) := rfl

lemma rowMap_injective {d D : ℕ} {ι : (Fin d → ℝ) →ₗ[ℝ] (Fin D → ℝ)}
    (hι : Function.Injective ι) (T : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D → ℝ)) :
    Function.Injective (rowMap ι T) := fun _ _ h =>
  Prod.ext (hι (T.injective (congrArg Prod.fst h))) (hι (T.injective (congrArg Prod.snd h)))

lemma measurableSet_rowMap {d D : ℕ} {ι : (Fin d → ℝ) →ₗ[ℝ] (Fin D → ℝ)}
    (hι : Function.Injective ι) (T : (Fin D → ℝ) ≃ₗ[ℝ] (Fin D → ℝ)) {C : Set (PeriodSpace d)}
    (hC : MeasurableSet C) : MeasurableSet (rowMap ι T '' C) :=
  (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 (rowMap_injective hι T))).measurableEmbedding.measurableSet_image.2 hC

section Local

variable {p : G.Mt} {y : unitAreaLocus A}
  {e₀ e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
  {ι : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}

/-- **the points near `y` that are the same point of the stratum as a point near `p`** -/
theorem near_set (H : 𝔐.CoverGeom) (he₀ : e₀ ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X)
    (hx : (G.pr p : X) ∈ e₀.source) (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X)
    (hy : (y : X) ∈ e.source)
    (hι : ∀ᶠ r in 𝓝 p, e₀ (G.pr r : X) = (ι (G.dev r).1, ι (G.dev r).2)) :
    ∃ 𝒯 : Set ((Fin (abelianPeriodDim g m) → ℝ) ≃ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)),
      𝒯.Finite ∧ (∀ T ∈ 𝒯, Good 𝔐 e₀ e (G.pr p : X) (y : X) T) ∧
      ∃ N₀ ∈ 𝓝 y, (∀ x ∈ N₀, (x : X) ∈ e.source) ∧ ∀ N ∈ 𝓝 y, N ⊆ N₀ → ∃ O₀ ∈ 𝓝 p,
        ∀ O ⊆ O₀, ∀ E ⊆ G.dev '' O,
          {x | x ∈ N ∧ ∃ q ∈ O, G.dev q ∈ E ∧ uproj 𝔐 x = F 𝔐 G q} =
            {x : unitAreaLocus A | x ∈ N ∧ e (x : X) ∈ ⋃ T ∈ 𝒯, rowMap ι T '' E} ∧
          ∀ T ∈ 𝒯, ∀ v ∈ E, ∃ x ∈ N, e (x : X) = rowMap ι T v := by
  obtain ⟨𝒯, hfin, hgood, hlist⟩ := near_iso H he₀ hx he hy
  rw [nhds_prod_eq] at hlist
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 hlist
  have hsrc : ∀ᶠ x : unitAreaLocus A in 𝓝 y, (x : X) ∈ e.source :=
    continuous_subtypeVal.continuousAt.eventually (e.open_source.mem_nhds hy)
  refine ⟨𝒯, hfin, hgood, _, hQ.and hsrc, fun x hx => hx.2, fun N hN hNs => ?_⟩
  obtain ⟨W, hW, hWN⟩ := mem_nhds_subtype _ _ _ |>.1 hN
  have hpr : Tendsto (fun r : G.Mt => (G.pr r : X)) (𝓝 p) (𝓝 (G.pr p : X)) :=
    (continuous_subtypeVal.comp G.pr_cont).tendsto p
  have h1 : ∀ᶠ q in 𝓝 p, ∀ T ∈ 𝒯, UEquiv 𝔐 (G.pr q : X) (e.symm (pm T (e₀ (G.pr q : X)))) ∧
      e.symm (pm T (e₀ (G.pr q : X))) ∈ W ∧ pm T (e₀ (G.pr q : X)) ∈ e.target := by
    refine (eventually_all_finite hfin).2 fun T hT => ?_
    obtain ⟨t1, t2⟩ := (hgood T hT).tendsto hx hy
    exact (hpr.eventually (hgood T hT).2).and
      ((hpr.eventually (t1.eventually hW)).and (hpr.eventually t2))
  refine ⟨_, (G.pr_cont.continuousAt.eventually hP).and (h1.and hι), fun O hO E hE => ?_⟩
  have key : ∀ T ∈ 𝒯, ∀ q ∈ O, ∃ x ∈ N, e (x : X) = rowMap ι T (G.dev q) ∧
      uproj 𝔐 x = F 𝔐 G q := by
    intro T hT q hq
    obtain ⟨-, a2, a3⟩ := hO hq
    obtain ⟨b1, b2, b3⟩ := a2 T hT
    have h4 : A (e.symm (pm T (e₀ (G.pr q : X)))) = 1 := by
      obtain ⟨σ, hσ⟩ := b1; exact hσ.area (G.pr q).2
    refine ⟨⟨_, h4⟩, hWN b2, ?_, ((uproj_eq_iff 𝔐).2 b1).symm⟩
    rw [rowMap_apply, ← a3]; exact e.right_inv b3
  refine ⟨Set.ext fun x => ⟨?_, ?_⟩, fun T hT v hv => ?_⟩
  · rintro ⟨hxN, q, hq, hqE, h⟩
    obtain ⟨a1, -, a3⟩ := hO hq
    obtain ⟨T, hT, h5⟩ := hPQ a1 (hNs hxN).1 ((uproj_eq_iff 𝔐).1 h.symm)
    refine ⟨hxN, mem_iUnion₂.2 ⟨T, hT, _, hqE, ?_⟩⟩
    rw [rowMap_apply, ← a3]; exact h5.symm
  · rintro ⟨hxN, h⟩
    obtain ⟨T, hT, v, hv, h⟩ := mem_iUnion₂.1 h
    obtain ⟨q, hq, rfl⟩ := hE hv
    obtain ⟨x', hx', h6, h7⟩ := key T hT q hq
    have h8 : x' = x := Subtype.ext (e.injOn (hNs hx').2 (hNs hxN).2 (h6.trans h))
    exact ⟨hxN, q, hq, hv, h8 ▸ h7⟩
  · obtain ⟨q, hq, rfl⟩ := hE hv
    obtain ⟨x', hx', h6, -⟩ := key T hT q hq
    exact ⟨x', hx', h6⟩

/-- **Lebesgue measure on one branch of the images of a set of rows that is invariant under the
local group** -/
theorem haar_union (he₀ : e₀ ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X)
    (hx : (G.pr p : X) ∈ e₀.source) (hy : (y : X) ∈ e.source) (hιi : Function.Injective ι)
    (hι : ∀ᶠ r in 𝓝 p, e₀ (G.pr r : X) = (ι (G.dev r).1, ι (G.dev r).2))
    {𝒯 : Set ((Fin (abelianPeriodDim g m) → ℝ) ≃ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ))}
    (hfin : 𝒯.Finite) (hgood : ∀ T ∈ 𝒯, Good 𝔐 e₀ e (G.pr p : X) (y : X) T)
    {W : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)} (hW : Module.finrank ℝ W = G.V.dV)
    (ρ : Measure (complexifiedSubspace W)) [ρ.IsAddHaarMeasure] :
    ∃ h : ℝ≥0∞, h ≠ ⊤ ∧ ∀ C : Set (PeriodSpace G.V.dV), MeasurableSet C →
      (∀ B ∈ locGroup 𝔐 G p, ∀ v ∈ C, pm B v ∈ C) →
      ρ (Subtype.val ⁻¹' ⋃ T ∈ 𝒯, rowMap ι T '' C) = h * volume C := by
  -- a map that does not carry the row space to `W` gives a null set
  let 𝒯' := {T | T ∈ 𝒯 ∧ ¬ ∀ v, T (ι v) ∈ W}
  let Z : Set (complexifiedSubspace W) :=
    ⋃ T ∈ 𝒯', Subtype.val ⁻¹' (LinearMap.range (rowMap ι T) : Set (PeriodSpace _))
  have hrk : ∀ T : (Fin (abelianPeriodDim g m) → ℝ) ≃ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ),
      Module.finrank ℝ (LinearMap.range (T.toLinearMap ∘ₗ ι)) = Module.finrank ℝ W := fun T => by
    rw [hW, LinearMap.finrank_range_of_inj (injective_comp hιi), Module.finrank_fin_fun]
  have hZ : ρ Z = 0 := by
    refine (measure_biUnion_null_iff
      (hfin.subset (show 𝒯' ⊆ 𝒯 from fun T hT => hT.1)).countable).2 fun T hT => ?_
    have h1 : (LinearMap.range (rowMap ι T)).comap (complexifiedSubspace W).subtype ≠ ⊤ := by
      intro h
      have h2 : W ≤ LinearMap.range (T.toLinearMap ∘ₗ ι) := fun w hw => by
        have h3 : (⟨(w, 0), ⟨hw, W.zero_mem⟩⟩ : complexifiedSubspace W) ∈
            (LinearMap.range (rowMap ι T)).comap (complexifiedSubspace W).subtype := by
          rw [h]; trivial
        obtain ⟨v, hv⟩ := h3
        exact ⟨v.1, congrArg Prod.fst hv⟩
      have h3 := Submodule.eq_of_le_of_finrank_eq h2 (hrk T).symm
      exact hT.2 fun v => by rw [h3]; exact ⟨v, rfl⟩
    exact Measure.addHaar_submodule ρ _ h1
  by_cases h0 : ∃ T₀ ∈ 𝒯, ∀ v, T₀ (ι v) ∈ W
  · obtain ⟨T₀, hT₀, hW₀⟩ := h0
    have h1 : LinearMap.range (T₀.toLinearMap ∘ₗ ι) = W :=
      Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨v, rfl⟩; exact hW₀ v) (hrk T₀)
    have h2 : LinearMap.range (rowMap ι T₀) = complexifiedSubspace W := by
      rw [rowMap, LinearMap.range_prodMap, h1]; rfl
    obtain ⟨h, hh, hC⟩ := haar_image (rowMap_injective hιi T₀) h2 ρ
    refine ⟨h, hh, fun C hCm hCi => ?_⟩
    rw [← hC C hCm]
    refine le_antisymm ?_ (measure_mono (preimage_mono (subset_biUnion_of_mem
      (u := fun T => rowMap ι T '' C) hT₀)))
    refine (measure_mono (t := Subtype.val ⁻¹' (rowMap ι T₀ '' C) ∪ Z) ?_).trans
      ((measure_union_le _ _).trans (by rw [hZ, add_zero]))
    intro w hw
    obtain ⟨T, hT, v, hv, hvw⟩ := mem_iUnion₂.1 hw
    by_cases hTW : ∀ v, T (ι v) ∈ W
    · refine Or.inl ?_
      -- `T₀⁻¹ T` is in the local group
      have hg := (hgood T hT).trans ((hgood T₀ hT₀).symm hx hy) hx hy
      obtain ⟨B, hB, hBι⟩ := exists_locGroup he₀ hx hg hιi hι fun v => by
        have h3 : T (ι v) ∈ LinearMap.range (T₀.toLinearMap ∘ₗ ι) := by rw [h1]; exact hTW v
        obtain ⟨u, hu⟩ := h3
        exact ⟨u, ((T₀.symm_apply_eq).2 hu.symm).symm⟩
      have h4 : ∀ v, T₀ (ι (B v)) = T (ι v) := fun v => by
        rw [hBι]; exact T₀.apply_symm_apply _
      exact ⟨pm B v, hCi B hB v hv, (Prod.ext (h4 _) (h4 _) : rowMap ι T₀ (pm B v) =
        rowMap ι T v).trans hvw⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨T, ⟨hT, hTW⟩, v, hvw⟩)
  · push Not at h0
    refine ⟨0, ENNReal.zero_ne_top, fun C _ _ => ?_⟩
    rw [zero_mul]
    refine measure_mono_null (fun w hw => ?_) hZ
    obtain ⟨T, hT, v, -, hvw⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨T, ⟨hT, fun h => (h0 T hT).elim fun v hv => hv (h v)⟩, v, hvw⟩

end Local

/-- the row space has the dimension of the branches -/
lemma dim_eq [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (hloc : Loc (g := g) (m := m) A μ n) (p : G.Mt) : G.V.dV = n := by
  refine le_antisymm ?_ (dim_le G hn hloc)
  obtain ⟨e, he, hx, k, V, U, c, μW, hk, hfr, hUo, hxU, hUe, hc, himg, hmap⟩ :=
    hloc _ (mem_coneSupp p)
  obtain ⟨ι, hιi, hι⟩ := G.chart p _ he hx
  have hpr : Tendsto (fun r : G.Mt => (G.pr r : X)) (𝓝 p) (𝓝 (G.pr p : X)) :=
    (continuous_subtypeVal.comp G.pr_cont).tendsto p
  obtain ⟨i, hi⟩ := exists_top (G := G) (p := p) (V := fun j => (V j).comap ι) (by
    filter_upwards [hι, hpr.eventually (hUo.mem_nhds hxU)] with r a1 a2
    have h1 : e (G.pr r : X) ∈ e '' (U ∩ radialConeMap A '' (univ ×ˢ μ.support)) :=
      ⟨_, ⟨a2, mem_coneSupp r⟩, rfl⟩
    rw [himg] at h1
    obtain ⟨j, hj⟩ := mem_iUnion.1 h1.2
    rw [a1] at hj
    exact ⟨j, hj.1, hj.2⟩)
  have h2 : LinearMap.range ι ≤ V i := by
    rintro _ ⟨v, rfl⟩
    have h1 : v ∈ (V i).comap ι := by rw [show (V i).comap ι = ⊤ from hi]; trivial
    exact h1
  have h3 := Submodule.finrank_mono h2
  rwa [hfr, LinearMap.finrank_range_of_inj hιi, Module.finrank_fin_fun] at h3

/-- a neighbourhood of `1` contains an interval `a < r ≤ 1` -/
lemma exists_Ioc {I : Set {r : ℝ // 0 < r}} (hI : I ∈ 𝓝 1) :
    ∃ a : {r : ℝ // 0 < r}, (a : ℝ) < 1 ∧ Ioc a 1 ⊆ I := by
  obtain ⟨ε, hε, hεI⟩ := Metric.mem_nhds_iff.1 hI
  have hm1 : 0 < min ε 1 := lt_min hε one_pos
  have hm2 := min_le_right ε 1
  have hm3 := min_le_left ε 1
  refine ⟨⟨1 - min ε 1 / 2, by linarith⟩, by show 1 - min ε 1 / 2 < 1; linarith,
    fun r hr => hεI ?_⟩
  have h2 : 1 - min ε 1 / 2 < (r : ℝ) := hr.1
  have h3 : (r : ℝ) ≤ 1 := hr.2
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
  constructor
  · show -ε < (r : ℝ) - 1; linarith
  · show (r : ℝ) - 1 < ε; linarith

/-- the measure of a set in the domain of a chart, through the measures of the branches -/
lemma cone_eq_sum {d : ℕ} [ChartedSpace (PeriodSpace d) X] {ν : Measure X}
    {e : OpenPartialHomeomorph X (PeriodSpace d)} {k : ℕ}
    {V : Fin k → Submodule ℝ (Fin d → ℝ)} {U : Set X} {c : Fin k → ℝ≥0∞}
    {μV : (j : Fin k) → Measure (complexifiedSubspace (V j))} (hUo : IsOpen U)
    (hUe : U ⊆ e.source) (hmap : Measure.map e (ν.restrict U) =
      ∑ j : Fin k, c j • (Measure.map Subtype.val (μV j)).restrict (e '' U)) {F : Set X}
    (hF : MeasurableSet F) (hFU : F ⊆ U) :
    ν F = ∑ j, c j * μV j (Subtype.val ⁻¹' (e '' F)) := by
  have hFm : MeasurableSet (e '' F) := Sat15.measurableSet_chart_image e hF (hFU.trans hUe)
  have hae : AEMeasurable e (ν.restrict U) :=
    (e.continuousOn.mono hUe).aemeasurable hUo.measurableSet
  have h1 : Measure.map e (ν.restrict U) (e '' F) = ν F := by
    rw [Measure.map_apply_of_aemeasurable hae hFm, Measure.restrict_apply' hUo.measurableSet]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx⟩
      rwa [← e.injOn (hUe (hFU hy)) (hUe hx) hyx]
    · exact fun hx => ⟨⟨x, hx, rfl⟩, hFU hx⟩
  rw [← h1, hmap, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hFm, inter_eq_left.2 (image_mono hFU),
    Measure.map_apply measurable_subtypeVal hFm]

/-- **near `y` the affine measure of the points that are the same surface as a point near `p` with
rows in `E` is a constant multiple of Lebesgue measure of the cone over `E`** (tex 225–227,
749–756).  `E` is invariant under the local group of `M` at `p` -/
theorem local_measure (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (H : 𝔐.CoverGeom) (p : G.Mt) (y : unitAreaLocus A) :
    ∃ b : ℝ≥0∞, b ≠ ⊤ ∧ ∃ N₀ ∈ 𝓝 y, ∀ N ∈ 𝓝 y, IsOpen N → N ⊆ N₀ → ∃ O₀ ∈ 𝓝 p, ∀ O ⊆ O₀,
      ∀ E ⊆ G.dev '' O, MeasurableSet E → (∀ B ∈ locGroup 𝔐 G p, ∀ v ∈ E, pm B v ∈ E) →
        MeasurableSet {x | x ∈ N ∧ ∃ q ∈ O, G.dev q ∈ E ∧ uproj 𝔐 x = F 𝔐 G q} ∧
        μ {x | x ∈ N ∧ ∃ q ∈ O, G.dev q ∈ E ∧ uproj 𝔐 x = F 𝔐 G q} =
          b * volume (coneOn 0 E) := by
  have hP := hS.periodManifold
  have hQ : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have hcs : ContinuousSMul {r : ℝ // 0 < r} X := hQ.continuousSMul
  have hprob := hμ.isProbabilityMeasure
  obtain ⟨-, -, -, -, n, hn, -, hloc⟩ := hμ
  have he₀ := chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) (G.pr p : X)
  have hx := mem_chart_source (PeriodSpace (abelianPeriodDim g m)) (G.pr p : X)
  set e₀ := chartAt (PeriodSpace (abelianPeriodDim g m)) (G.pr p : X)
  obtain ⟨ι, hιi, hι⟩ := G.chart p _ he₀ hx
  -- the set in a chart
  have hmeas : ∀ (e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)))
      (𝒯 : Set ((Fin (abelianPeriodDim g m) → ℝ) ≃ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ))),
      𝒯.Finite → ∀ N : Set (unitAreaLocus A), IsOpen N → (∀ x ∈ N, (x : X) ∈ e.source) →
      ∀ E : Set (PeriodSpace G.V.dV), MeasurableSet E →
      MeasurableSet {x : unitAreaLocus A | x ∈ N ∧ e (x : X) ∈ ⋃ T ∈ 𝒯, rowMap ι T '' E} :=
    fun e 𝒯 hfin N hN hNe E hE => measurableSet_chart (f := fun x : unitAreaLocus A => e (x : X))
      hN (e.continuousOn.comp continuous_subtypeVal.continuousOn hNe)
      (hfin.measurableSet_biUnion fun T _ => measurableSet_rowMap hιi T hE)
  by_cases hys : y ∈ μ.support
  swap
  · -- no mass near `y`
    have he := chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) (y : X)
    have hy := mem_chart_source (PeriodSpace (abelianPeriodDim g m)) (y : X)
    obtain ⟨𝒯, hfin, -, N₀, hN₀, hN₀e, hkey⟩ := near_set H he₀ hx he hy hι
    refine ⟨0, ENNReal.zero_ne_top, N₀ ∩ μ.supportᶜ, Filter.inter_mem hN₀
      (Measure.isClosed_support.isOpen_compl.mem_nhds hys), fun N hN hNo hNs => ?_⟩
    obtain ⟨O₀, hO₀, hO⟩ := hkey N hN fun x hx => (hNs hx).1
    refine ⟨O₀, hO₀, fun O hOO E hE hEm _ => ⟨?_, ?_⟩⟩
    · rw [(hO O hOO E hE).1]
      exact hmeas _ 𝒯 hfin N hNo (fun x hx => hN₀e x (hNs hx).1) E hEm
    · rw [zero_mul]
      exact measure_mono_null (fun x hx => (hNs hx.1).2) Measure.measure_compl_support
  obtain ⟨e, he, hy, k, V, U, c, μW, hk, hfr, hUo, hyU, hUe, hc, himg, hmap⟩ :=
    hloc _ ⟨(1, y), ⟨trivial, hys⟩, one_smul _ _⟩
  have hd := dim_eq hn hloc p
  obtain ⟨𝒯, hfin, hgood, N₀, hN₀, hN₀e, hkey⟩ := near_set H he₀ hx he hy hι
  have hH := fun j => by
    have := (hc j).2.2
    exact haar_union he₀ hx hy hιi hι hfin hgood ((hfr j).trans hd.symm) (μW j)
  choose h hh hhC using hH
  -- scaling near `y`
  have hsc : ∀ᶠ s : {r : ℝ // 0 < r} × unitAreaLocus A in 𝓝 (1, y),
      e (s.1 • (s.2 : X)) = (s.1 : ℝ) • e s.2 ∧ s.1 • (s.2 : X) ∈ U := by
    have t1 : Tendsto (fun s : {r : ℝ // 0 < r} × unitAreaLocus A => (s.1, (s.2 : X)))
        (𝓝 (1, y)) (𝓝 (1, (y : X))) :=
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).tendsto (1, y)
    have t0 : Tendsto (fun s : {r : ℝ // 0 < r} × X => s.1 • s.2)
        (𝓝 (1, (y : X))) (𝓝 (y : X)) := by
      have h := (continuous_smul (M := {r : ℝ // 0 < r}) (X := X)).tendsto (1, (y : X))
      simpa using h
    exact (t1.eventually (Sat7.scale_linear_near hP he hy)).and
      (t1.eventually (t0.eventually (hUo.mem_nhds hyU)))
  rw [nhds_prod_eq] at hsc
  obtain ⟨I, hI, N₁, hN₁, hIN⟩ := Filter.mem_prod_iff.1 hsc
  obtain ⟨a, ha1, haI⟩ := exists_Ioc hI
  obtain ⟨hw0, hwt⟩ := radial_Ioc hn ha1
  set w := radialWeightMeasure n (Ioc a 1) with hw
  set D := Module.finrank ℝ (PeriodSpace G.V.dV)
  refine ⟨w⁻¹ * ((∑ j, c j * h j) * ENNReal.ofReal (1 - (a : ℝ) ^ D)),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hw0) (ENNReal.mul_ne_top
      (ENNReal.sum_ne_top.2 fun j _ => ENNReal.mul_ne_top (hc j).2.1 (hh j)) ENNReal.ofReal_ne_top),
    N₀ ∩ N₁, Filter.inter_mem hN₀ hN₁, fun N hN hNo hNs => ?_⟩
  obtain ⟨O₀, hO₀, hO⟩ := hkey N hN fun x hx => (hNs hx).1
  refine ⟨O₀ ∩ G.dev ⁻¹' closedBall (G.dev p) 1, Filter.inter_mem hO₀
    (G.dev_cont.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ one_pos)),
    fun O hOO E hE hEm hEi => ?_⟩
  obtain ⟨hset, hsurj⟩ := hO O (fun q hq => (hOO hq).1) E hE
  rw [hset]
  set S := {x : unitAreaLocus A | x ∈ N ∧ e (x : X) ∈ ⋃ T ∈ 𝒯, rowMap ι T '' E} with hSd
  have hSm : MeasurableSet S := hmeas e 𝒯 hfin N hNo (fun x hx => hN₀e x (hNs hx).1) E hEm
  refine ⟨hSm, ?_⟩
  have hE1 : E ⊆ {v | G.V.Ωf v.1 v.2 = 1} := fun v hv => by
    obtain ⟨q, -, rfl⟩ := hE hv; exact G.dev_area q
  have hER : E ⊆ closedBall 0 (‖G.dev p‖ + 1) := fun v hv => by
    obtain ⟨q, hq, rfl⟩ := hE hv
    have h1 : dist (G.dev q) (G.dev p) ≤ 1 := (hOO hq).2
    rw [mem_closedBall_zero_iff]
    have h2 := norm_le_norm_add_norm_sub' (G.dev q) (G.dev p)
    rw [dist_eq_norm] at h1
    linarith
  have hvol := volume_coneOn a.2 ha1 hEm hE1 hER
  have hCm := measurableSet_coneOn a.2.le hEm hE1
  have hCi : ∀ B ∈ locGroup 𝔐 G p, ∀ v ∈ coneOn (a : ℝ) E, pm B v ∈ coneOn (a : ℝ) E := by
    rintro B hB _ ⟨r, hr, hr1, v, hv, rfl⟩
    exact ⟨r, hr, hr1, _, hEi B hB v hv, Prod.ext (map_smul B _ _) (map_smul B _ _)⟩
  -- the cone over `S`
  set FS : Set X := radialConeMap A '' (Ioc a 1 ×ˢ S) with hFS
  have hFm : MeasurableSet FS := (radialConeHomeomorph A).toMeasurableEquiv.measurableSet_image.2
    (measurableSet_Ioc.prod hSm)
  have hFU : FS ⊆ U := by
    rintro _ ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩
    exact (hIN (show (r, x) ∈ I ×ˢ N₁ from ⟨haI hr, (hNs hx.1).2⟩)).2
  have h1 : homogeneousConeMeasure A n μ FS = w * μ S := by
    have hcm : Continuous (radialConeMap A) := (radialConeHomeomorph A).continuous
    have h2 : radialConeMap A ⁻¹' FS = Ioc a 1 ×ˢ S :=
      preimage_image_eq _ (radialConeHomeomorph A).injective
    rw [homogeneousConeMeasure, Measure.map_apply hcm.measurable hFm, h2, Measure.prod_prod]
  have h2 : e '' FS = ⋃ T ∈ 𝒯, rowMap ι T '' coneOn (a : ℝ) E := by
    ext v
    constructor
    · rintro ⟨_, ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩, rfl⟩
      obtain ⟨T, hT, v, hv, hvx⟩ := mem_iUnion₂.1 hx.2
      refine mem_iUnion₂.2 ⟨T, hT, (r : ℝ) • v, ⟨r, hr.1, hr.2, v, hv, rfl⟩, ?_⟩
      rw [map_smul, hvx]
      exact (hIN (show (r, x) ∈ I ×ˢ N₁ from ⟨haI hr, (hNs hx.1).2⟩)).1.symm
    · intro h
      obtain ⟨T, hT, _, ⟨r, hr, hr1, v, hv, rfl⟩, rfl⟩ := mem_iUnion₂.1 h
      obtain ⟨x, hx, hxv⟩ := hsurj T hT v hv
      let r' : {r : ℝ // 0 < r} := ⟨r, a.2.trans hr⟩
      have hr' : r' ∈ Ioc a 1 := ⟨hr, hr1⟩
      refine ⟨_, ⟨(r', x), ⟨hr', hx, mem_iUnion₂.2 ⟨T, hT, v, hv, hxv.symm⟩⟩, rfl⟩, ?_⟩
      rw [map_smul, ← hxv]
      exact (hIN (show (r', x) ∈ I ×ˢ N₁ from ⟨haI hr', (hNs hx).2⟩)).1
  have h3 : w * μ S = (∑ j, c j * h j) * volume (coneOn (a : ℝ) E) := by
    rw [← h1, cone_eq_sum hUo hUe hmap hFm hFU, h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hhC j _ hCm hCi, mul_assoc]
  rw [hvol, ← mul_assoc] at h3
  rw [mul_assoc, ← h3, ← mul_assoc, ENNReal.inv_mul_cancel hw0 hwt, one_mul]

end Sat22M
end RationalBilliards
