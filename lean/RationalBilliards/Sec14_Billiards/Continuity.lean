/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.CollapsingCylinders
import RationalBilliards.Sec14_Billiards.QuadraticZeroSets
import RationalBilliards.Sec14_Billiards.CylinderVectorCounting
import RationalBilliards.Sec13_MarkedPoints.ClosedRelation

/-!
# The step "Continuity" of Proposition 14.1 on a stratum

Paper, tex 5344–5405.  For the cylinders `Cylinder (𝔐.α z)` of the surfaces of an ordinary
stratum and an affine measure `μ`:

* `PeriodsLinear`: in a period chart the period of every arc between zeros is a real-linear
  function of the coordinates (tex 758–760: "In a marked chart, a surface is determined by its
  period class in `H¹(S, Σ; ℂ)`"; the coordinates are the periods of a basis of the relative
  homology): the only input about the stratum;
* `ae_tall`: at `μ`-almost every point of `supp μ` the heights of cylinders of bounded
  circumference on nearby surfaces are bounded below ("Its zero set is thus null for the affine
  volume … Countably many charts and pairs of classes suffice");
* `persistAt_cylinders`, `ae_upperAt_cylinders`: the hypotheses `hpers` and `hupp` of `prop141`,
  proved for the cylinders of the paper.
-/

open MeasureTheory Set Filter Topology Metric Dynamics RationalBilliards.PolyNull
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface

section Surface

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α β : TranslationStructure S₀ p₀ κ}

/-- primitives are carried by translation equivalences -/
lemma prim_affine {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α β 1 f) {P : S₀ → ℂ} {x : S₀}
    (hx : x ∉ range p₀) (hP : IsPrimAt β P (f x)) : IsPrimAt α (fun y => P (f y)) x := by
  obtain ⟨L, hL, hLv⟩ := hP
  refine ⟨_, HasMFDerivAt.comp x hL (h.mdifferentiableAt hx).hasMFDerivAt, fun v => ?_⟩
  refine (hLv _).trans ?_
  have h1 := h.form x hx v
  rw [Matrix.one_mulVec] at h1
  exact Complex.ext (congrFun h1 0) (congrFun h1 1)

/-- flat coordinates are carried by translation equivalences -/
lemma sol_affine {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α β 1 f) {𝓛 𝓛' : FlatLoc S₀ (range p₀)}
    (h𝓛 : IsNatural α 𝓛) (h𝓛' : IsNatural β 𝓛') {T : Type*} [TopologicalSpace T] {E : T → S₀}
    {Φ : T → ℂ} {t : T} (hs : Sol 𝓛 E Φ t) : Sol 𝓛' (f ∘ E) Φ t := by
  obtain ⟨P, -, hP⟩ := exists_c1_prim β (f (E t))
  have hreg : ∀ᶠ y in 𝓝 (E t), y ∉ range p₀ :=
    (finite_range p₀).isClosed.isOpen_compl.mem_nhds hs.notMem
  have h1 : ∀ᶠ y in 𝓝 (E t), IsPrimAt α (fun y => P (f y)) y := by
    filter_upwards [f.continuous.continuousAt.eventually hP, hreg] with y h1 h2
    exact prim_affine h h2 h1
  exact sol_of_prim h𝓛' (f.continuous.continuousAt.comp hs.cont) (h.notMem hs.notMem) hP
    (prim_of_sol h𝓛 hs h1)

/-- heights are carried by translation equivalences -/
lemma tall_affine {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α β 1 f) {𝓛 𝓛' : FlatLoc S₀ (range p₀)}
    (h𝓛 : IsNatural α 𝓛) (h𝓛' : IsNatural β 𝓛') {c : Cylinder β} {c' : Cylinder α} {r : ℝ}
    (hr : 0 < r) (hb : c.band = f '' c'.band) (hv : c.vec = c'.vec ∨ c.vec = -c'.vec)
    (hT : Tall 𝓛 c' r) : Tall 𝓛' c r := by
  obtain ⟨E, hE, hon, h0⟩ := hT
  have hE' : Str 𝓛' c'.vec (f ∘ E) (-r) r :=
    ⟨fun z h1 h2 => sol_affine h h𝓛 h𝓛' (hE.sol z h1 h2), fun z h1 h2 =>
        congrArg f (hE.per z h1 h2)⟩
  have hon' : Once (f ∘ E) 0 := fun t ht e => hon t ht (f.injective e)
  have h0' : (f ∘ E) 0 ∈ c.band := by rw [hb]; exact mem_image_of_mem f h0
  rcases hv with hv | hv
  · exact ⟨f ∘ E, by rw [hv]; exact hE', hon', h0'⟩
  · refine ⟨fun z => (f ∘ E) (-z), by rw [hv]; simpa using hE'.reverse, fun t ht e => ?_,
      by simpa using h0'⟩
    have h5 := hE'.per (-(0 + (t : ℂ))) (by simpa using hr) (by simpa using hr)
    rw [show -(0 + (t : ℂ)) + 1 = 0 + ((1 - t : ℝ) : ℂ) by push_cast; ring] at h5
    refine hon' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_
    rw [h5]; simpa using e

/-- cylinders of equivalent structures correspond -/
lemma exists_cyl_equiv (h : α.IsMarkedDiffeoEquiv β) : ∃ e : Cylinder β ≃ Cylinder α,
    (∀ c, c.vec = (e c).vec ∨ c.vec = -(e c).vec) ∧ ∀ {𝓛 𝓛' : FlatLoc S₀ (range p₀)},
      IsNatural α 𝓛 → IsNatural β 𝓛' → ∀ c {r : ℝ}, 0 < r → Tall 𝓛 (e c) r → Tall 𝓛' c r := by
  obtain ⟨f, hf⟩ := IsAffineHomeo.of_markedDiffeo h
  obtain ⟨e, he⟩ := Cylinder.exists_equiv (g := 1) (f := f) (by simpa using hf)
  have hv : ∀ c, c.vec = (e c).vec ∨ c.vec = -(e c).vec := fun c => by
    have := (he c).2; rwa [matAct_one] at this
  exact ⟨e, hv, fun h𝓛 h𝓛' c r hr hT => tall_affine hf h𝓛 h𝓛' hr (he c).1 (hv c) hT⟩

lemma near_pm {u u' w w' : ℂ} {ε : ℝ} (h : Near u w ε) (hu : u' = u ∨ u' = -u)
    (hw : w' = w ∨ w' = -w) : Near u' w' ε := by
  have h1 : Near u w ε ∧ Near (-u) w ε ∧ Near u (-w) ε ∧ Near (-u) (-w) ε := by
    have a1 : ‖-u - w‖ = ‖u + w‖ := by rw [← norm_neg]; congr 1; ring
    have a2 : ‖-u + w‖ = ‖u - w‖ := by rw [← norm_neg]; congr 1; ring
    have a3 : ‖u - -w‖ = ‖u + w‖ := by congr 1; ring
    have a4 : ‖u + -w‖ = ‖u - w‖ := by congr 1
    have a5 : ‖-u - -w‖ = ‖u - w‖ := by rw [← norm_neg]; congr 1; ring
    have a6 : ‖-u + -w‖ = ‖u + w‖ := by rw [← norm_neg]; congr 1; ring
    simp only [Near] at h ⊢
    rw [a1, a2, a3, a4, a5, a6]
    exact ⟨h, h.symm, h.symm, h⟩
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
  exacts [h1.1, h1.2.2.1, h1.2.1, h1.2.2.2]

/-- a closed regular geodesic gives a cylinder -/
lemma nonempty_cylinder_of_geodesic (h : HasClosedGeodesic α) : Nonempty (Cylinder α) := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  obtain ⟨γ, v, hv, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨d, hd, E, hE, -⟩ := tube (𝓛 := 𝓛) hv (sol_of_geo h𝓛 ⟨h1, h3, h4, h5⟩) h2
  obtain ⟨k, hk, hx⟩ := hE.exists_primitive h𝓛 hv (z := 0) (by simpa using hd) (by simpa using hd)
  exact ⟨mkCyl (div_ne_zero hv (by exact_mod_cast hk.ne')) hx⟩

end Surface

section Stratum

open Moduli

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- (G) **periods are linear in period coordinates** (tex 758–760): if the coordinates of a chart
`e` on `U` are the periods of the arcs `γ j` for a continuous family of representatives, then the
period of every arc `δ` between marked points is a fixed real-linear combination of the
coordinates.  (The `2 g + m - 1` arcs `γ j` are a basis of `H₁(S, Σ; ℚ)`, since the coordinates are
independent and the dimension is `2 g + m - 1`.) -/
def PeriodsLinear : Prop :=
  ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, ∀ (U : Set X)
    (β : U → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ) (γ : Fin (abelianPeriodDim g m) → ℝ → 𝔐.S₀),
    IsOpen U → U.Nonempty → U ⊆ e.source → TranslationStructure.IsContinuousFamily β →
      (∀ y : U, (β y).IsMarkedDiffeoEquiv (𝔐.α y)) → (∀ j, IsArc 𝔐.p₀ (γ j)) →
      (∀ y : U, ∀ j, periodSpaceToComplex (abelianPeriodDim g m) (e y) j = (β y).pathPeriod (γ j)) →
        ∀ δ, IsArc 𝔐.p₀ δ → ∃ c : Fin (abelianPeriodDim g m) → ℝ, ∀ y : U,
          (β y).pathPeriod δ = ∑ j, (c j : ℂ) * (β y).pathPeriod (γ j)

/-- (D) the determinant of two linear forms in the periods -/
noncomputable def detForm {d : ℕ} (c' c : Fin d → ℝ) (w : PeriodSpace d) : ℝ :=
  (∑ j, c' j * w.1 j) * (∑ j, c j * w.2 j) - (∑ j, c' j * w.2 j) * ∑ j, c j * w.1 j

lemma detForm_smul {d : ℕ} (c' c : Fin d → ℝ) (r : ℝ) (w : PeriodSpace d) :
    detForm c' c (r • w) = r ^ 2 * detForm c' c w := by
  have h1 : ∀ (c u : Fin d → ℝ), ∑ j, c j * (r • u) j = r * ∑ j, c j * u j := fun c u => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp; ring
  simp only [detForm, Prod.smul_fst, Prod.smul_snd, h1]
  ring

lemma continuous_detForm {d : ℕ} (c' c : Fin d → ℝ) : Continuous (detForm c' c) := by
  unfold detForm; fun_prop

lemma isPolyFun_detForm {d : ℕ} (c' c : Fin d → ℝ) : IsPolyFun (detForm c' c) := by
  let ℓ : (Fin d → ℝ) → (Fin d → ℝ) →ₗ[ℝ] ℝ := fun c => ∑ j, c j • LinearMap.proj j
  have hℓ : ∀ c u, ℓ c u = ∑ j, c j * u j := fun c u => by simp [ℓ]
  refine ⟨4, LinearMap.pi ![(ℓ c').comp (LinearMap.fst ℝ _ _), (ℓ c).comp (LinearMap.snd ℝ _ _),
    (ℓ c').comp (LinearMap.snd ℝ _ _), (ℓ c).comp (LinearMap.fst ℝ _ _)],
    MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 3, fun w => ?_⟩
  simp [detForm, hℓ]

lemma cross_eq_detForm {d : ℕ} (c' c : Fin d → ℝ) (w : PeriodSpace d) :
    cross (∑ j, (c' j : ℂ) * periodSpaceToComplex d w j)
      (∑ j, (c j : ℂ) * periodSpaceToComplex d w j) = detForm c' c w := by
  simp [cross, detForm, Complex.re_sum, Complex.im_sum]

/-- the surfaces near a point of the stratum, along a sequence, on the fixed surface -/
lemma exists_seq_family {U : Set X} (hU : IsOpen U) {β : U → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    (hβ : TranslationStructure.IsContinuousFamily β) {y : ℕ → X} {y₀ : X} (hy₀ : y₀ ∈ U)
    (h : Tendsto y atTop (𝓝 y₀)) : ∃ t : ℕ → U, Conv (fun n => β (t n)) (β ⟨y₀, hy₀⟩) ∧
      ∀ᶠ n in atTop, (t n : X) = y n := by
  classical
  let t : ℕ → U := fun n => if h : y n ∈ U then ⟨y n, h⟩ else ⟨y₀, hy₀⟩
  have hU' : ∀ᶠ n in atTop, y n ∈ U := h.eventually (hU.mem_nhds hy₀)
  have h2 : ∀ᶠ n in atTop, (t n : X) = y n := by
    filter_upwards [hU'] with n hn
    simp only [t, hn, ↓reduceDIte]
  have ht : Tendsto t atTop (𝓝 ⟨y₀, hy₀⟩) :=
    tendsto_subtype_rng.2 (h.congr' (h2.mono fun n hn => hn.symm))
  exact ⟨t, Conv.of_family hβ ht, h2⟩

/-- **almost nowhere do heights of cylinders of bounded circumference tend to zero**
(tex 5354–5373) -/
theorem ae_tall [Nonempty (Fin m)] (hper : PeriodsLinear 𝔐) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) :
    ∀ᵐ z ∂μ, z ∈ μ.support → ∀ B : ℝ, ∃ r > 0,
      ∀ᶠ y : unitAreaLocus A in 𝓝[μ.support] z, ∀ 𝓛, IsNatural (𝔐.α (y : X)) 𝓛 →
        ∀ c : Cylinder (𝔐.α (y : X)), ‖c.vec‖ ≤ B → Tall 𝓛 c r := by
  classical
  obtain ⟨𝒟, h𝒟c, h𝒟a, h𝒟r⟩ := exists_countable_arcs (p₀ := 𝔐.p₀) (κ := κ)
  -- the charts
  have hdata : ∀ z : unitAreaLocus A,
      ∃ (e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))) (U : Set X)
      (β : U → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ), e ∈ atlas (PeriodSpace (abelianPeriodDim g m))
          X ∧ IsOpen U ∧
      (z : X) ∈ U ∧ U ⊆ e.source ∧ TranslationStructure.IsContinuousFamily β ∧
      (∀ y : U, (β y).IsMarkedDiffeoEquiv (𝔐.α y)) ∧ ∀ δ, IsArc 𝔐.p₀ δ →
          ∃ c : Fin (abelianPeriodDim g m) → ℝ, ∀ y : U,
        (β y).pathPeriod δ = ∑ j, (c j : ℂ) * periodSpaceToComplex (abelianPeriodDim g m) (e y)
            j := fun z => by
    obtain ⟨U, β, γ, P, h1, h2, h3, h4, h5, h6, h7⟩ := 𝔐.spec.2.2.2.2.1
      (chartAt (PeriodSpace (abelianPeriodDim g m)) (z : X)) (chart_mem_atlas _ _)
          z (mem_chart_source _ _)
    refine ⟨_, U, β, chart_mem_atlas _ _, h1, h2, h3, h4, h5, fun δ hδ => ?_⟩
    obtain ⟨c, hc⟩ := hper _ (chart_mem_atlas _ _) U β γ h1 ⟨z, h2⟩ h3 h4 h5
      (fun j => ⟨(h6 j).1, (h6 j).2.1, (h6 j).2.2⟩) (fun y => (h7 y).1) δ hδ
    exact ⟨c, fun y => (hc y).trans (Finset.sum_congr rfl fun j _ => by rw [(h7 y).1 j])⟩
  choose e U β he hU hzU hUe hβ hβα hlin using hdata
  choose! c hc using hlin
  -- countably many charts
  obtain ⟨T₀, hT₀c, hT₀⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : unitAreaLocus A => (Subtype.val ⁻¹' U z : Set (unitAreaLocus A)))
    fun z => (hU z).preimage continuous_subtypeVal
  -- the exceptional set
  let N : unitAreaLocus A → (ℝ → 𝔐.S₀) → (ℝ → 𝔐.S₀) → Set (unitAreaLocus A) := fun t δ δ' =>
    {z | z ∈ μ.support ∧ (z : X) ∈ U t ∧ detForm (c t δ') (c t δ) (e t z) = 0 ∧
      z ∈ closure {y | y ∈ μ.support ∧ (y : X) ∈ U t ∧ detForm (c t δ') (c t δ) (e t y) ≠ 0}}
  have hN : μ (⋃ t ∈ T₀, ⋃ δ ∈ 𝒟, ⋃ δ' ∈ 𝒟, N t δ δ') = 0 := by
    refine (measure_biUnion_null_iff hT₀c).2 fun t _ => (measure_biUnion_null_iff h𝒟c).2 fun δ _ =>
      (measure_biUnion_null_iff h𝒟c).2 fun δ' _ => ?_
    exact chart_polyZero_null (hP := hS.periodManifold) μ hμ (he t) (hU t) (hUe t)
      (isPolyFun_detForm _ _) (detForm_smul _ _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with z hz hzM B
  by_contra hcon
  push Not at hcon
  -- a sequence of surfaces with collapsing cylinders
  obtain ⟨W, hW⟩ := (𝓝[μ.support] z).exists_antitone_basis
  have hseq : ∀ n : ℕ, ∃ y ∈ W n, y ∈ μ.support ∧ ∃ 𝓛, IsNatural (𝔐.α (y : X)) 𝓛 ∧
      ∃ c : Cylinder (𝔐.α (y : X)), ‖c.vec‖ ≤ B ∧ ¬ Tall 𝓛 c (1 / ((n : ℝ) + 1)) := fun n => by
    have h0 : ∀ᶠ y : unitAreaLocus A in 𝓝[μ.support] z, y ∈ W n := hW.1.mem_of_mem trivial
    have h1 := (hcon (1 / ((n : ℝ) + 1)) (by positivity)).and_eventually
      (h0.and self_mem_nhdsWithin)
    obtain ⟨y, h2, h3, h4⟩ := h1.exists
    exact ⟨y, h3, h4, h2⟩
  choose y hyW hyM 𝓛' h𝓛' C' hC'B hC'T using hseq
  have hyz : Tendsto y atTop (𝓝 z) := (hW.tendsto hyW).mono_right nhdsWithin_le_nhds
  -- a chart
  obtain ⟨t, ht, hzt⟩ : ∃ t ∈ T₀, (z : X) ∈ U t := by
    have : z ∈ ⋃ z : unitAreaLocus A, (Subtype.val ⁻¹' U z : Set (unitAreaLocus A)) :=
      mem_iUnion.2 ⟨z, hzU z⟩
    rw [← hT₀] at this
    simpa using this
  obtain ⟨s, hs, hsy⟩ := exists_seq_family 𝔐 (hU t) (hβ t) hzt
    ((continuous_subtypeVal.tendsto z).comp hyz)
  set a : ℕ → TranslationStructure 𝔐.S₀ 𝔐.p₀ κ := fun n => β t (s n) with ha
  choose 𝓛 h𝓛 using fun n => exists_natural (a n)
  have hC : ∀ᶠ n in atTop, ∃ C : Cylinder (a n), ‖C.vec‖ ≤ B ∧
      ¬ Tall (𝓛 n) C (1 / ((n : ℝ) + 1)) := by
    filter_upwards [hsy] with n hn
    have h1 : (a n).IsMarkedDiffeoEquiv (𝔐.α (y n : X)) := by
      have := hβα t (s n)
      rwa [hn] at this
    obtain ⟨E, hE, hET⟩ := exists_cyl_equiv h1
    refine ⟨E (C' n), ?_, fun hT => hC'T n (hET (h𝓛 n) (h𝓛' n) (C' n) (by positivity) hT)⟩
    have h2 : ‖(C' n).vec‖ = ‖(E (C' n)).vec‖ := by
      rcases hE (C' n) with h | h <;> rw [h]; rw [norm_neg]
    rw [← h2]; exact hC'B n
  -- their strips
  have hstrip : ∀ n, ∃ q : ℂ × (ℂ → 𝔐.S₀) × ℝ × ℝ,
      (∃ C : Cylinder (a n), ‖C.vec‖ ≤ B ∧ ¬ Tall (𝓛 n) C (1 / ((n : ℝ) + 1))) →
      (q.1 ≠ 0 ∧ ‖q.1‖ ≤ B ∧ q.2.2.1 < q.2.2.2 ∧ Str (𝓛 n) q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        (∃ t y C ρ, BadTop (𝓛 n) q.1 q.2.1 q.2.2.2 t y C ρ) ∧
        ∃ t y C ρ, BadTop (𝓛 n) (-q.1) (fun z => q.2.1 (-z)) (-q.2.2.1) t y C ρ) ∧
        q.2.2.2 - q.2.2.1 < 2 * (1 / ((n : ℝ) + 1)) := fun n => by
    by_cases hn : ∃ C : Cylinder (a n), ‖C.vec‖ ≤ B ∧ ¬ Tall (𝓛 n) C (1 / ((n : ℝ) + 1))
    · obtain ⟨C, hCB, hCT⟩ := hn
      obtain ⟨E, a₁, b₁, hab, hE, hon, hmem, -, htop, hbot⟩ := C.exists_param (h𝓛 n)
      refine ⟨(C.vec, E, a₁, b₁), fun _ => ⟨⟨C.vec_ne, hCB, hab, hE, htop, hbot⟩, ?_⟩⟩
      by_contra hle
      have hle' : 2 * (1 / ((n : ℝ) + 1)) ≤ b₁ - a₁ := not_lt.1 hle
      set w : ℂ := (((a₁ + b₁) / 2 : ℝ) : ℂ) * Complex.I with hw
      have hwi : w.im = (a₁ + b₁) / 2 := by rw [hw]; simp
      refine hCT ⟨fun z => E (z + w), (hE.translate w).mono (by rw [hwi]; linarith)
        (by rw [hwi]; linarith), fun τ hτ e => ?_, ?_⟩
      · refine hon w (by rw [hwi]; linarith) (by rw [hwi]; linarith) τ hτ ?_
        have e' : E (0 + τ + w) = E (0 + w) := e
        rw [zero_add, zero_add, add_comm] at e'; exact e'
      · show E (0 + w) ∈ C.band
        rw [zero_add]
        exact hmem w (by rw [hwi]; linarith) (by rw [hwi]; linarith)
    · exact ⟨(0, fun _ => 𝔐.p₀ (Classical.arbitrary _), 0, 0), fun h => absurd h hn⟩
  choose q hq using hstrip
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hq' := (hC.filter_mono hl).mono fun n hn => hq n hn
  have hh0 : Tendsto (fun n => (q n).2.2.2 - (q n).2.2.1) l (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) l (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      rw [mul_zero] at this
      exact this.mono_left hl
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [hq'] with n hn
      exact (sub_pos.2 hn.1.2.2.1).le
    · filter_upwards [hq'] with n hn using hn.2.le
  obtain ⟨δ, hδ, δ', hδ', hne, hlim⟩ := hs.collapse h𝓛 l hl h𝒟r (hq'.mono fun n hn => hn.1) hh0
  -- the determinant in the chart
  have hQ : ∀ n, cross ((a n).pathPeriod δ') ((a n).pathPeriod δ) =
      detForm (c t δ') (c t δ) (e t (s n)) := fun n => by
    rw [ha]; simp only
    rw [hc t δ' (h𝒟a δ' hδ') (s n), hc t δ (h𝒟a δ hδ) (s n), cross_eq_detForm]
  simp_rw [hQ] at hne hlim
  have hQc : Tendsto (fun n => detForm (c t δ') (c t δ) (e t (y n))) atTop
      (𝓝 (detForm (c t δ') (c t δ) (e t z))) :=
    ((continuous_detForm _ _).tendsto _).comp
      (((e t).continuousAt (hUe t hzt)).tendsto.comp ((continuous_subtypeVal.tendsto z).comp hyz))
  have h0 : detForm (c t δ') (c t δ) (e t z) = 0 := by
    refine tendsto_nhds_unique ((hQc.mono_left hl).congr' ?_) hlim
    filter_upwards [hl hsy] with n hn
    rw [hn]; rfl
  refine hz (mem_biUnion ht (mem_biUnion hδ (mem_biUnion hδ' ⟨hzM, hzt, h0, ?_⟩)))
  refine mem_closure_of_frequently_of_tendsto (b := (l : Filter ℕ)) (f := y) ?_ (hyz.mono_left hl)
  refine Eventually.frequently ?_
  filter_upwards [hne, hl hsy] with n h1 h2
  have h3 : (s n : X) = (y n : X) := h2
  rw [h3] at h1
  exact ⟨hyM n, h3 ▸ (s n).2, h1⟩

/-- **cylinders persist, distinctly**, along a sequence (tex 5375–5391) -/
theorem exists_lower_seq [Nonempty (Fin m)] {y : ℕ → unitAreaLocus A} {z : unitAreaLocus A}
    (hyz : Tendsto y atTop (𝓝 z)) (hne : ∀ᶠ n in atTop, Nonempty (Cylinder (𝔐.α (y n : X))))
    (F : Finset (Cylinder (𝔐.α (z : X)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∃ j : Cylinder (𝔐.α (z : X)) → Cylinder (𝔐.α (y n : X)), InjOn j F ∧
      ∀ i ∈ F, Near (j i).vec i.vec ε := by
  obtain ⟨b, b₀, hb, hbn, hb₀⟩ := exists_conv 𝔐 ((continuous_subtypeVal.tendsto z).comp hyz)
  classical
  obtain ⟨e₀, he₀, -⟩ := exists_cyl_equiv hb₀
  have hnb : ∀ᶠ n in atTop, Nonempty (Cylinder (b n)) := by
    filter_upwards [hne, hbn] with n ⟨c⟩ h2
    obtain ⟨e, -⟩ := exists_cyl_equiv h2
    exact ⟨e c⟩
  obtain ⟨n, ⟨j, hj, hjn⟩, hn⟩ := ((hb.lower hnb (F.image e₀) hε).and hbn).exists
  obtain ⟨e, he, -⟩ := exists_cyl_equiv hn
  refine ⟨n, fun c => e.symm (j (e₀ c)), fun c hc c' hc' hcc => ?_, fun c hc => ?_⟩
  · refine e₀.injective (hj ?_ ?_ (e.symm.injective hcc))
    · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hc))
    · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hc'))
  · have h1 := hjn (e₀ c) (Finset.mem_image_of_mem _ hc)
    have h2 : Near (j (e₀ c)).vec (e₀ c).vec ε := h1.imp_right fun h => by
      rw [← norm_neg]; convert h using 2; ring
    have h3 := he (e.symm (j (e₀ c)))
    rw [e.apply_symm_apply] at h3
    exact near_pm h2 h3 (he₀ c)

/-- **cylinders persist, distinctly** (tex 5375–5391): `hpers` of `prop141` -/
theorem persistAt_cylinders [Nonempty (Fin m)] {M : Set (unitAreaLocus A)}
    (hne : ∀ z ∈ M, Nonempty (Cylinder (𝔐.α (z : X)))) (z : unitAreaLocus A) :
    PersistAt M (fun z : unitAreaLocus A => Cylinder.vec (α := 𝔐.α (z : X))) z := by
  intro F ε hε
  by_contra hcon
  obtain ⟨y, hy, hyP⟩ := Filter.exists_seq_forall_of_frequently (not_eventually.1 hcon)
  obtain ⟨n, h⟩ := exists_lower_seq 𝔐 (tendsto_nhdsWithin_iff.1 hy).1
    ((tendsto_nhdsWithin_iff.1 hy).2.mono fun n hn => hne _ hn) F hε
  exact hyP n h

/-- **cylinders of bounded circumference converge, different ones to different ones**, along a
sequence without collapse (tex 5394–5405) -/
theorem exists_upper_seq [Nonempty (Fin m)] {y : ℕ → unitAreaLocus A} {z : unitAreaLocus A}
    (hyz : Tendsto y atTop (𝓝 z)) (hne : Nonempty (Cylinder (𝔐.α (z : X)))) {B r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) (hyT : ∀ᶠ n in atTop, ∀ 𝓛, IsNatural (𝔐.α (y n : X)) 𝓛 →
      ∀ c : Cylinder (𝔐.α (y n : X)), ‖c.vec‖ ≤ B → Tall 𝓛 c r) :
    ∃ n, ∃ j : Cylinder (𝔐.α (y n : X)) → Cylinder (𝔐.α (z : X)), InjOn j {c | ‖c.vec‖ ≤ B} ∧
      ∀ c, ‖c.vec‖ ≤ B → Near c.vec (j c).vec ε := by
  have hyz' : Tendsto (fun n => (y n : X)) atTop (𝓝 (z : X)) :=
    (continuous_subtypeVal.tendsto z).comp hyz
  obtain ⟨b, b₀, hb, hbn, hb₀⟩ := exists_conv 𝔐 hyz'
  obtain ⟨e₀, he₀, -⟩ := exists_cyl_equiv hb₀
  have : Nonempty (Cylinder b₀) := hne.map e₀
  obtain ⟨𝓛₀, h𝓛₀⟩ := exists_natural b₀
  choose 𝓛 h𝓛 using fun n => exists_natural (b n)
  -- saddle connections are bounded below
  obtain ⟨η, hη, hlb⟩ := Sat10Top.exists_nhds_saddle_lb 𝔐 (z : X)
  have hth : ∀ᶠ n in atTop, Thick (b n) η := by
    filter_upwards [hyz'.eventually hlb, hbn] with n h1 h2
    exact Thick.congr h1 (TranslationStructure.IsMarkedDiffeoEquiv.symm h2)
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hT' : ∀ᶠ n in l, ∀ c : Cylinder (b n), ‖c.vec‖ ≤ B → Tall (𝓛 n) c r := by
    filter_upwards [hl hyT, hl hbn] with n h1 h2 c hc
    obtain ⟨𝓛', h𝓛'⟩ := exists_natural (𝔐.α (y n : X))
    obtain ⟨e, he, heT⟩ := exists_cyl_equiv (TranslationStructure.IsMarkedDiffeoEquiv.symm h2)
    refine heT h𝓛' (h𝓛 n) c hr (h1 𝓛' h𝓛' (e c) ?_)
    have h3 : ‖c.vec‖ = ‖(e c).vec‖ := by rcases he c with h | h <;> rw [h]; rw [norm_neg]
    rw [← h3]; exact hc
  obtain ⟨n, ⟨j, hj, hjn⟩, hn⟩ := ((hb.upper h𝓛₀ h𝓛 l hl hη hth hr hT' hε).and (hl hbn)).exists
  obtain ⟨e, he, -⟩ := exists_cyl_equiv hn
  have hen : ∀ c, ‖(e c).vec‖ = ‖c.vec‖ := fun c => by
    rcases he c with h | h <;> rw [h]; rw [norm_neg]
  refine ⟨n, fun c => e₀.symm (j (e c)), fun c hc c' hc' hcc => ?_, fun c hc => ?_⟩
  · exact e.injective (hj ((hen c).trans_le hc) ((hen c').trans_le hc') (e₀.symm.injective hcc))
  · have h1 := hjn (e c) ((hen c).trans_le hc)
    have h2 : Near (e c).vec (j (e c)).vec ε := h1.imp_right fun h => by
      rw [← norm_neg]; convert h using 2; ring
    have h3 := he₀ (e₀.symm (j (e c)))
    rw [e₀.apply_symm_apply] at h3
    exact near_pm h2 (he c) h3

/-- **cylinders of bounded circumference converge, different ones to different ones, at almost
every point** (tex 5394–5405): `hupp` of `prop141` -/
theorem ae_upperAt_cylinders [Nonempty (Fin m)] (hper : PeriodsLinear 𝔐)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hne : ∀ z ∈ μ.support, Nonempty (Cylinder (𝔐.α (z : X)))) :
    ∀ᵐ z ∂μ, z ∈ μ.support →
      UpperAt μ.support (fun z : unitAreaLocus A => Cylinder.vec (α := 𝔐.α (z : X))) z := by
  filter_upwards [ae_tall 𝔐 hper μ hμ] with z hz hzM B ε hε
  obtain ⟨r, hr, hT⟩ := hz hzM B
  by_contra hcon
  obtain ⟨y, hy, hyP⟩ := Filter.exists_seq_forall_of_frequently (not_eventually.1 hcon)
  obtain ⟨n, h⟩ := exists_upper_seq 𝔐 (tendsto_nhdsWithin_iff.1 hy).1 (hne z hzM) hr hε
    (hy.eventually hT)
  exact hyP n h

/-- every surface has a cylinder ([Vo03, Theorem 1.3], tex 5436–5439) -/
lemma nonempty_cylinder (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (z : unitAreaLocus A) :
    Nonempty (Cylinder (𝔐.α (z : X))) :=
  nonempty_cylinder_of_geodesic (Vo03.exists_closed_geodesic hg hκ 𝔐 z)

end Stratum

end Sat18Cnt
end RationalBilliards
