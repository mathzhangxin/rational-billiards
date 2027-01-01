/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.LebesgueOnLeaves
import RationalBilliards.Lyapunov.CocycleInCover

/-!
# The Lyapunov spectrum of the Kontsevich–Zorich cocycle, constructed

`Sat15.nonempty_spectrum`: the spectrum of the Kontsevich–Zorich cocycle on `𝒱_a` exists (tex
488–492) for an ergodic affine measure with a marked cover that is proper modulo the deck group.
The multiplicative ergodic theorem gives the rates on the cover, and the comparison of charts at a
point where the support has one branch (`exists_compare`) gives them in period charts along
returns.
-/

open MeasureTheory Set Filter Matrix Topology
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat15

open Dynamics Moduli Ruelle79 Thm18 Sat7

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- both rows read in a chart near a single-branch point lie in the developed row space, for the
points of the cone over `M` (`Sat7.eventually_cone_mem_range` for both rows) -/
theorem eventually_cone_mem (G : Cover (g := g) (κ := κ) μ) (hG : ProperMod G) (p : G.Mt)
    (hp : G.pr p ∈ G.Ωs) {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hxe : (G.pr p : X) ∈ e.source)
    {ι : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}
    (hι : ∀ᶠ q in 𝓝 p, e (G.pr q : X) = (ι (G.dev q).1, ι (G.dev q).2)) :
    ∀ᶠ z in 𝓝 (G.pr p : X), z ∈ radialConeMap A '' (univ ×ˢ μ.support) →
      e z ∈ complexifiedSubspace (LinearMap.range ι) := by
  have hP := hS.periodManifold
  have hQ : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have h1 := eventually_lift G hG p hp hι
  let H := radialConeHomeomorph A
  have hH : ∀ q, H q = q.1 • (q.2 : X) := fun _ => rfl
  have hHx : H.symm (G.pr p : X) = (1, G.pr p) := by
    rw [Homeomorph.symm_apply_eq, hH, one_smul]
  have h2 : Tendsto H.symm (𝓝 (G.pr p : X)) (𝓝 (1, G.pr p)) := by
    have := H.symm.continuous.tendsto (G.pr p : X); rwa [hHx] at this
  have h3 : Tendsto (fun q : {r : ℝ // 0 < r} × unitAreaLocus A => (q.1, (q.2 : X)))
      (𝓝 (1, G.pr p)) (𝓝 (1, (G.pr p : X))) :=
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).tendsto (1, G.pr p)
  have h4 : Tendsto (fun q : {r : ℝ // 0 < r} × unitAreaLocus A => q.2)
      (𝓝 (1, G.pr p)) (𝓝 (G.pr p)) := continuous_snd.tendsto (1, G.pr p)
  filter_upwards [(h3.comp h2).eventually (scale_linear_near hP he hxe),
    (h4.comp h2).eventually h1] with z hz1 hz2 hz
  obtain ⟨⟨r, y⟩, ⟨-, hy⟩, rfl⟩ := hz
  have h5 : H.symm (radialConeMap A (r, y)) = (r, y) := H.symm_apply_apply (r, y)
  simp only [Function.comp_apply, h5] at hz1 hz2
  obtain ⟨q, hq, rfl⟩ := hz2 hy
  rw [radialConeMap_apply, hz1, hq]
  exact Submodule.smul_mem _ _ ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- **points near `x` whose two rows lie in the developed row space lie on the cone over `M`**
("so that `M` is locally the set of pairs of rows in `V`", tex 766–769): the developed rows are open
in the area-one locus of `V × V`, and scaling is linear in the chart -/
theorem eventually_mem_cone (G : Cover (g := g) (κ := κ) μ) (p : G.Mt)
    {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hxe : (G.pr p : X) ∈ e.source)
    {ι : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)} (hinj : Function.Injective ι)
    (hι : ∀ᶠ q in 𝓝 p, e (G.pr q : X) = (ι (G.dev q).1, ι (G.dev q).2)) :
    ∀ᶠ z in 𝓝 (G.pr p : X), e z ∈ complexifiedSubspace (LinearMap.range ι) →
      z ∈ radialConeMap A '' (univ ×ˢ μ.support) := by
  have hP := hS.periodManifold
  have hQ : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have hcs : ContinuousSMul {r : ℝ // 0 < r} X := hQ.continuousSMul
  let W := {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) // G.V.Ωf q.1 q.2 = 1}
  let F : G.Mt → W := fun q => ⟨G.dev q, G.dev_area q⟩
  have hF : IsOpenMap F := G.dev_local.isOpenMap
  have hcpr : Continuous fun q : G.Mt => (G.pr q : X) := continuous_subtypeVal.comp G.pr_cont
  -- the good pairs `(r, q)`
  have h1 : ∀ᶠ y : {r : ℝ // 0 < r} × G.Mt in 𝓝 (1, p),
      e (y.1 • (G.pr y.2 : X)) = (y.1 : ℝ) • (ι (G.dev y.2).1, ι (G.dev y.2).2) ∧
        y.1 • (G.pr y.2 : X) ∈ e.source := by
    have t1 : Tendsto (fun y : {r : ℝ // 0 < r} × G.Mt => (y.1, (G.pr y.2 : X))) (𝓝 (1, p))
        (𝓝 (1, (G.pr p : X))) :=
      (continuous_fst.prodMk (hcpr.comp continuous_snd)).tendsto (1, p)
    have t2 : Tendsto (fun y : {r : ℝ // 0 < r} × G.Mt => y.2) (𝓝 (1, p)) (𝓝 p) :=
      continuous_snd.tendsto (1, p)
    have t3 : Tendsto (fun y : {r : ℝ // 0 < r} × G.Mt => y.1 • (G.pr y.2 : X)) (𝓝 (1, p))
        (𝓝 (G.pr p : X)) := by
      have h1 : Continuous fun y : {r : ℝ // 0 < r} × G.Mt => y.1 • (G.pr y.2 : X) :=
        continuous_fst.smul (hcpr.comp continuous_snd)
      have h2 : Tendsto (fun y : {r : ℝ // 0 < r} × G.Mt => y.1 • (G.pr y.2 : X)) (𝓝 (1, p))
        (𝓝 ((1 : {r : ℝ // 0 < r}) • (G.pr p : X))) := h1.tendsto (1, p)
      rwa [one_smul] at h2
    filter_upwards [t1.eventually (scale_linear_near hP he hxe), t2.eventually hι,
      t3.eventually (e.open_source.mem_nhds hxe)] with y e1 e2 e3
    exact ⟨by rw [e1, e2], e3⟩
  -- their image is a neighbourhood
  have h2 := (IsOpenMap.id.prodMap hF).image_mem_nhds h1
  have hind : IsInducing (Prod.map (Subtype.val : {r : ℝ // 0 < r} → ℝ) (Subtype.val : W → _)) :=
    IsEmbedding.subtypeVal.isInducing.prodMap IsEmbedding.subtypeVal.isInducing
  rw [hind.nhds_eq_comap] at h2
  obtain ⟨T, hT, hTs⟩ := Filter.mem_comap.1 h2
  -- the coordinates of a point near `x`
  obtain ⟨ιl, hιl⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  have hl : ∀ w, ιl (ι w) = w := fun w => by
    rw [← LinearMap.comp_apply ιl ι, hιl, LinearMap.id_apply]
  have hlc : Continuous ιl := ιl.continuous_of_finiteDimensional
  let ab : X → (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) := fun z => (ιl (e z).1, ιl (e z).2)
  have hex : ab (G.pr p) = G.dev p := by
    simp only [ab, hι.self_of_nhds, hl]
  have hec : ContinuousAt (fun z : X => e z) (G.pr p : X) := e.continuousAt hxe
  have habc : ContinuousAt ab (G.pr p : X) :=
    (hlc.continuousAt.comp (continuous_fst.continuousAt.comp hec)).prodMk
      (hlc.continuousAt.comp (continuous_snd.continuousAt.comp hec))
  let s : X → ℝ := fun z => G.V.Ωf (ab z).1 (ab z).2
  have hsx : s (G.pr p) = 1 := by simp only [s, hex]; exact G.dev_area p
  have hsc : ContinuousAt s (G.pr p : X) := (continuous_Ωf G.V).continuousAt.comp habc
  have hrc : ContinuousAt (fun z => √(s z)) (G.pr p : X) :=
    Real.continuous_sqrt.continuousAt.comp hsc
  have hr1 : √(s (G.pr p)) = 1 := by rw [hsx, Real.sqrt_one]
  have hric : ContinuousAt (fun z => (√(s z))⁻¹) (G.pr p : X) :=
    hrc.inv₀ (by rw [hr1]; exact one_ne_zero)
  have hθ : Tendsto (fun z => (√(s z), (√(s z))⁻¹ • ab z)) (𝓝 (G.pr p : X))
      (𝓝 ((1 : ℝ), G.dev p)) := by
    have := (hrc.prodMk (hric.smul habc)).tendsto
    have h1 : ((fun z => (√(s z))⁻¹) • ab) (G.pr p : X) = G.dev p := by
      show (√(s (G.pr p)))⁻¹ • ab (G.pr p) = _
      rw [hr1, hex, inv_one, one_smul]
    rw [h1, hr1] at this
    exact this
  have hpos : ∀ᶠ z in 𝓝 (G.pr p : X), 0 < s z :=
    hsc.eventually (lt_mem_nhds (by rw [hsx]; exact one_pos))
  filter_upwards [hθ.eventually hT, hpos, e.open_source.mem_nhds hxe] with z hz hsz hze hzV
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hzV
  have hab : ab z = (a, b) := by simp only [ab, ← ha, ← hb, hl]
  set r : ℝ := √(s z) with hr
  have hrp : 0 < r := Real.sqrt_pos.2 hsz
  have hrr : r * r = G.V.Ωf a b := by
    rw [hr, Real.mul_self_sqrt hsz.le]; simp only [s, hab]
  have hw : G.V.Ωf (r⁻¹ • a) (r⁻¹ • b) = 1 := by
    rw [map_smul, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul, ← hrr]
    field_simp
  have hmem : ((⟨r, hrp⟩, ⟨(r⁻¹ • a, r⁻¹ • b), hw⟩) : {r : ℝ // 0 < r} × W) ∈
      Prod.map id F '' {y : {r : ℝ // 0 < r} × G.Mt | e (y.1 • (G.pr y.2 : X)) =
        (y.1 : ℝ) • (ι (G.dev y.2).1, ι (G.dev y.2).2) ∧ y.1 • (G.pr y.2 : X) ∈ e.source} := by
    apply hTs
    show (r, (r⁻¹ • a, r⁻¹ • b)) ∈ T
    rw [hab] at hz
    exact hz
  obtain ⟨⟨r', q⟩, ⟨hq1, hq2⟩, hq⟩ := hmem
  have hr' : r' = ⟨r, hrp⟩ := congrArg Prod.fst hq
  have hdq : G.dev q = (r⁻¹ • a, r⁻¹ • b) := congrArg (fun y => (y.2 : W).1) hq
  subst hr'
  refine ⟨(⟨r, hrp⟩, G.pr q), ⟨trivial, G.pr_mem q⟩, ?_⟩
  rw [radialConeMap_apply]
  refine e.injOn hq2 hze ?_
  simp only [] at hq1
  rw [hq1, hdq]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_mk, map_smul, smul_smul, mul_inv_cancel₀ hrp.ne', one_smul, ha]
  · simp only [Prod.smul_mk, map_smul, smul_smul, mul_inv_cancel₀ hrp.ne', one_smul, hb]

/-- **The tangent space of `M` in a chart is the developed row space** (tex 766–769, 1006–1012), at
every single-branch point -/
theorem isTangentSpace_range (G : Cover (g := g) (κ := κ) μ) (hG : ProperMod G) (p : G.Mt)
    (hp : G.pr p ∈ G.Ωs) {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hxe : (G.pr p : X) ∈ e.source)
    {ι : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)} (hinj : Function.Injective ι)
    (hι : ∀ᶠ q in 𝓝 p, e (G.pr q : X) = (ι (G.dev q).1, ι (G.dev q).2)) :
    KZ.IsTangentSpace A μ.support e (G.pr p : X) (LinearMap.range ι) := by
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 ((eventually_cone_mem G hG p hp he hxe hι).and
    ((eventually_mem_cone G p he hxe hinj hι).and (e.open_source.mem_nhds hxe)))
  refine ⟨hxe, U, hUo, hxU, fun z hz => (hU hz).2.2, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, ⟨hzU, hzC⟩, rfl⟩
    exact ⟨⟨z, hzU, rfl⟩, (hU hzU).1 hzC⟩
  · rintro _ ⟨⟨z, hzU, rfl⟩, hzV⟩
    exact ⟨z, ⟨hzU, (hU hzU).2.1 hzV⟩, rfl⟩

/-! ### Hodge norms along the orbit -/

section Norms

variable (G : Cover (g := g) (κ := κ) μ)

/-- the Hodge norm at `a_t p` of the class with frame coordinates `c` at `p` -/
noncomputable def orbN (p : G.Mt) (t : ℝ) (c : Fin (2 + (G.V.N - 2)) → ℝ) : ℝ :=
  √(G.frameL p c ⬝ᵥ (G.hodgeG (SL2.aSL t • p) *ᵥ G.frameL p c))

/-- [Fo02] between two times (tex 809–810) -/
lemma orbN_le (p : G.Mt) (s t : ℝ) (c : Fin (2 + (G.V.N - 2)) → ℝ) :
    orbN G p s c ≤ Real.exp |s - t| * orbN G p t c := by
  have h := G.forni (s - t) (SL2.aSL t • p) (G.V.incl (G.frameL p c))
  rw [smul_smul, SL2.aSL_mul, sub_add_cancel] at h
  simp only [VModel.quad, G.V.absP_incl] at h
  have h2 := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_mul (Real.exp_pos _).le, show 2 * |s - t| = |s - t| + |s - t| by ring,
    Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le] at h2

lemma orbN_zero (hRS : L57R.RowSplit G) (p : G.Mt) (c : Fin (2 + (G.V.N - 2)) → ℝ) :
    orbN G p 0 c = Ruelle79.eucl c := by
  rw [orbN, SL2.aSL_zero, one_smul, G.frame_quad hRS p, Ruelle79.eucl]

lemma orbN_pos (hRS : L57R.RowSplit G) (p : G.Mt) (t : ℝ) {c : Fin (2 + (G.V.N - 2)) → ℝ}
    (hc : c ≠ 0) : 0 < orbN G p t c := by
  have h := orbN_le G p 0 t c
  rw [orbN_zero G hRS] at h
  have h1 := eucl_pos hc
  by_contra h2
  have : Real.exp |0 - t| * orbN G p t c ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_lt.1 h2)
  linarith

lemma eucl_iter_eq (hRS : L57R.RowSplit G) {x : unitAreaLocus A} (hx : x ∈ G.good) (k : ℕ)
    (c : Fin (2 + (G.V.N - 2)) → ℝ) :
    Ruelle79.eucl (iter (fun y => SL2.aSL 1 • y) G.blockT k x *ᵥ c) = orbN G (G.sec x) k c := by
  rw [Ruelle79.eucl, G.iter_dot_self hRS hx, orbN]

end Norms

/-- **The chart comparison at one single-branch point, for all real return times** (tex 766–773,
812; `Cover.chartComparison_of` has it at integral times and for the tangent space of a given
`KZ.Spectrum`). -/
theorem exists_compare (G : Cover (g := g) (κ := κ) μ) (hG : ProperMod G)
    (hRS : L57R.RowSplit G) {x : unitAreaLocus A} (hx : x ∈ G.good)
    {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hxe : (x : X) ∈ e.source) :
    ∃ (V : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ))
      (π : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (2 + (G.V.N - 2)) → ℝ)) (U : Set X)
      (Cc : ℝ), KZ.IsTangentSpace A μ.support e (x : X) V ∧
      IsOpen U ∧ (x : X) ∈ U ∧ V.map π = ⊤ ∧
      (∀ v ∈ V, π v = 0 ↔ v ∈ KZ.relDirections A e (x : X)) ∧
      ∀ t : ℝ, SL2.aSL t • (x : X) ∈ U →
        ∀ M, KZ.IsCocycleMatrix e e (SL2.aSL t) (x : X) M → ∀ v ∈ V,
          orbN G (G.sec x) t (π v) ≤
            Cc * Metric.infDist (M.mulVec v) (KZ.relDirections A e (x : X) : Set _) ∧
          Metric.infDist (M.mulVec v) (KZ.relDirections A e (x : X) : Set _) ≤
            Cc * orbN G (G.sec x) t (π v) := by
  obtain ⟨hΩ, hsupp⟩ := hx
  have hpx : G.pr (G.sec x) = x := G.pr_sec x hsupp
  obtain ⟨ι, hι, hev, hK⟩ := G.chart (G.sec x) e he (by rw [hpx]; exact hxe)
  have htan := isTangentSpace_range G hG (G.sec x) (by rw [hpx]; exact hΩ) he
    (by rw [hpx]; exact hxe) hι hev
  rw [hpx] at hK htan
  set p := G.sec x with hp
  set W := KZ.relDirections A e (x : X) with hW
  have hcpr : Continuous fun q : G.Mt => (G.pr q : X) := continuous_subtypeVal.comp G.pr_cont
  have htpr : Tendsto (fun q : G.Mt => (G.pr q : X)) (𝓝 p) (𝓝 (x : X)) := by
    have := hcpr.tendsto p
    simp only [hpx] at this
    exact this
  -- the frame at `p` is a linear isomorphism
  have hFinj : Function.Injective (G.frameL p) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h := G.frame_quad hRS p c
    rw [hc, zero_dotProduct] at h
    exact dotProduct_self_eq_zero.1 h.symm
  have hdim : 2 + (G.V.N - 2) = G.V.N := by
    have := LinearMap.finrank_le_finrank_of_injective hFinj
    simp only [Module.finrank_fin_fun] at this
    omega
  have hFsurj : Function.Surjective (G.frameL p) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp only [Module.finrank_fin_fun, hdim])).1 hFinj
  set FE := LinearEquiv.ofBijective (G.frameL p) ⟨hFinj, hFsurj⟩ with hFEdef
  have hFE : ∀ a, G.frameL p (FE.symm a) = a := fun a => FE.apply_symm_apply a
  -- the map `π`
  obtain ⟨ιl, hιl⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)
  set π := FE.symm.toLinearMap ∘ₗ G.V.absP ∘ₗ ιl with hπdef
  have hπι : ∀ w, π (ι w) = FE.symm (G.V.absP w) := fun w => by
    have : ιl (ι w) = w := by rw [← LinearMap.comp_apply ιl ι, hιl, LinearMap.id_apply]
    simp only [hπdef, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this]
  -- the two norms on `𝒱_a` at `p`
  have hQnn : ∀ (q : G.Mt) (b : Fin G.V.N → ℝ), 0 ≤ b ⬝ᵥ (G.hodgeG q *ᵥ b) := fun q b => by
    rw [L57R.dot_hodgeG]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hQpos : ∀ b : Fin G.V.N → ℝ, b ≠ 0 → 0 < b ⬝ᵥ (G.hodgeG p *ᵥ b) := fun b hb => by
    rw [← hFE b, G.frame_quad hRS p]
    have hc : FE.symm b ≠ 0 := fun h => hb (by rw [← hFE b, h, map_zero])
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) ?_
    exact fun h => hc (dotProduct_self_eq_zero.1 h.symm)
  have hWc : IsClosed (W : Set (Fin (abelianPeriodDim g m) → ℝ)) :=
    Submodule.isClosed_of_finiteDimensional W
  obtain ⟨c₁, C₁, hc₁, hC₁, hb₁⟩ := ChartCmp.homog_bounds
    (fun b : Fin G.V.N → ℝ => Real.sqrt (b ⬝ᵥ (G.hodgeG p *ᵥ b)))
    (Real.continuous_sqrt.comp (continuous_id.dotProduct
      (continuous_const.matrix_mulVec continuous_id)))
    (by simp)
    (fun t ht b => by
      have : (t • b) ⬝ᵥ (G.hodgeG p *ᵥ (t • b)) = (t * t) * (b ⬝ᵥ (G.hodgeG p *ᵥ b)) := by
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [this, Real.sqrt_mul (mul_self_nonneg t), Real.sqrt_mul_self ht.le])
    (fun b hb => Real.sqrt_pos.2 (hQpos b hb))
  obtain ⟨c₂, C₂, hc₂, hC₂, hb₂⟩ := ChartCmp.homog_bounds
    (fun b : Fin G.V.N → ℝ => Metric.infDist (ι (G.V.incl b)) (W : Set _))
    (by
      have := (Metric.continuous_infDist_pt (W : Set (Fin (abelianPeriodDim g m) → ℝ))).comp
        (ι ∘ₗ G.V.incl).continuous_of_finiteDimensional
      exact this)
    (by simp only [map_zero]; exact Metric.infDist_zero_of_mem W.zero_mem)
    (fun t ht b => by
      simp only [map_smul]
      exact ChartCmp.infDist_smul_pos W ht _)
    (fun b hb => by
      refine lt_of_le_of_ne Metric.infDist_nonneg fun h => hb ?_
      have hmem : ι (G.V.incl b) ∈ W := (hWc.mem_iff_infDist_zero ⟨0, W.zero_mem⟩).2 h.symm
      have : ι (G.V.incl b) ∈ G.V.K.map ι := by
        rw [hK]; exact ⟨LinearMap.mem_range_self ι _, hmem⟩
      obtain ⟨w', hw'K, hw'⟩ := Submodule.mem_map.1 this
      rw [hι hw'] at hw'K
      have h0 : G.V.absP (G.V.incl b) = 0 := hw'K
      rwa [G.V.absP_incl] at h0)
  have hlow : ∀ b : Fin G.V.N → ℝ, c₁ ^ 2 * ‖b‖ ^ 2 ≤ b ⬝ᵥ (G.hodgeG p *ᵥ b) := fun b => by
    have h := (hb₁ b).1
    have h0 : 0 ≤ c₁ * ‖b‖ := by positivity
    have := mul_self_le_mul_self h0 h
    rw [Real.mul_self_sqrt (hQnn p b)] at this
    nlinarith
  -- a neighbourhood of `p` with the chart reading and comparable Hodge norms
  set O₀ := interior {q : G.Mt | e (G.pr q : X) = (ι (G.dev q).1, ι (G.dev q).2)} with hO₀def
  have hO₀ : IsOpen O₀ := isOpen_interior
  have hpO₀ : p ∈ O₀ := mem_interior_iff_mem_nhds.2 hev
  set O₁ := O₀ ∩ {q : G.Mt | ∀ b : Fin G.V.N → ℝ,
      b ⬝ᵥ (G.hodgeG q *ᵥ b) ≤ 2 * (b ⬝ᵥ (G.hodgeG p *ᵥ b)) ∧
        b ⬝ᵥ (G.hodgeG p *ᵥ b) ≤ 2 * (b ⬝ᵥ (G.hodgeG q *ᵥ b))} with hO₁def
  have hO₁ : O₁ ∈ 𝓝 p :=
    Filter.inter_mem (hO₀.mem_nhds hpO₀) (G.eventually_quad_le p (pow_pos hc₁ 2) hlow)
  have h3 := eventually_lift G hG p (by rw [hpx]; exact hΩ) hO₁
  rw [hpx] at h3
  obtain ⟨S', hS', hVs⟩ := mem_nhds_subtype _ _ _ |>.1 h3
  obtain ⟨U', hUV, hU', hxU'⟩ := mem_nhds_iff.1 hS'
  refine ⟨LinearMap.range ι, π, U' ∩ e.source, 2 * C₁ / c₂ + 2 * C₂ / c₁, htan,
    hU'.inter e.open_source, ⟨hxU', hxe⟩,
    ?_, ?_, ?_⟩
  · -- `π` maps `V` onto the frame coordinates
    rw [eq_top_iff]
    rintro c -
    refine Submodule.mem_map.2 ⟨ι (G.V.incl (G.frameL p c)), LinearMap.mem_range_self ι _, ?_⟩
    rw [hπι, G.V.absP_incl]
    exact FE.symm_apply_apply c
  · -- its kernel on `V` is `V ∩ W`
    intro v hv
    obtain ⟨w, rfl⟩ := hv
    rw [hπι, LinearEquiv.map_eq_zero_iff]
    constructor
    · intro hw
      have : ι w ∈ G.V.K.map ι := Submodule.mem_map_of_mem (LinearMap.mem_ker.2 hw)
      rw [hK] at this
      exact this.2
    · intro hw
      have : ι w ∈ G.V.K.map ι := by rw [hK]; exact ⟨LinearMap.mem_range_self ι w, hw⟩
      obtain ⟨w', hw'K, hw'⟩ := Submodule.mem_map.1 this
      rw [hι hw'] at hw'K
      exact hw'K
  · intro t hk M hM v hv
    obtain ⟨w, rfl⟩ := hv
    -- (d) the return lifts to a deck translate near `p`
    have hkx : SL2.aSL t • x ∈ μ.support := G.smul_mem_support _ hsupp
    obtain ⟨q, hqO₁, hqpr⟩ := hVs (hUV (by rw [coe_smul]; exact hk.1) :
      ((SL2.aSL t • x : unitAreaLocus A) : X) ∈ S') hkx
    obtain ⟨γ, hγ⟩ := G.fiber (SL2.aSL t • p) q (by rw [G.pr_smul, hpx, hqpr])
      (by rw [G.pr_smul, hpx]; exact G.smul_Ωs _ _ hΩ)
    -- (b) the cocycle matrix is the deck transport on `ι V`
    have hMι : ∀ u, M *ᵥ ι u = ι (G.ρ γ u) := by
      have hL := G.linearMap_eq_of_eventually p (M.mulVecLin ∘ₗ ι)
        (ι ∘ₗ (G.ρ γ).toLinearMap) (by
          have h1 : ∀ᶠ q' in 𝓝 p, γ • SL2.aSL t • q' ∈ O₀ := by
            have hc : Continuous fun q' : G.Mt => γ • SL2.aSL t • q' :=
              (G.deck_cont γ).comp (G.continuous_smul_const _)
            exact hc.continuousAt.preimage_mem_nhds (hO₀.mem_nhds (by rw [hγ]; exact hqO₁.1))
          have h2 := htpr.eventually hM.2.2
          filter_upwards [h1, h2, hev] with q' hq1 hq2 hq3
          have hA : e (G.pr (γ • SL2.aSL t • q') : X) =
              (ι (G.dev (γ • SL2.aSL t • q')).1,
                ι (G.dev (γ • SL2.aSL t • q')).2) := interior_subset hq1
          rw [G.pr_deck, G.pr_smul, coe_smul, hq2, hq3, G.dev_deck, G.dev_aSL] at hA
          have h1st := congrArg Prod.fst hA
          simp [SL2.aSL, SL2.a] at h1st
          simpa using h1st)
      intro u
      exact LinearMap.congr_fun hL u
    -- (c) the Hodge norm and the chart distance
    set b := G.ρabs γ *ᵥ G.V.absP w with hbdef
    have hT : orbN G p t (π (ι w)) = √(b ⬝ᵥ (G.hodgeG q *ᵥ b)) := by
      rw [orbN, hπι, hFE, ← hγ, hbdef, G.quad_deck γ]
    have hD : Metric.infDist (M *ᵥ ι w) (W : Set _) =
        Metric.infDist (ι (G.V.incl b)) (W : Set _) := by
      rw [hMι]
      have hb : b = G.V.absP (G.ρ γ w) := (G.absP_ρ γ w).symm
      have hsplit : ι (G.ρ γ w) = ι (G.V.incl b) + ι (G.ρ γ w - G.V.incl b) := by
        rw [← map_add, add_sub_cancel]
      rw [hsplit, ChartCmp.infDist_add_mem W _ _ ?_]
      have := Submodule.mem_map_of_mem (f := ι) (G.V.sub_incl_mem_K (G.ρ γ w))
      rw [hK, ← hb] at this
      exact this.2
    obtain ⟨hqq1, hqq2⟩ := hqO₁.2 b
    set s := Real.sqrt (b ⬝ᵥ (G.hodgeG q *ᵥ b)) with hsdef
    set r := Real.sqrt (b ⬝ᵥ (G.hodgeG p *ᵥ b)) with hrdef
    set d := Metric.infDist (ι (G.V.incl b)) (W : Set _) with hddef
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hd0 : 0 ≤ d := Metric.infDist_nonneg
    have hs2 : s * s = b ⬝ᵥ (G.hodgeG q *ᵥ b) := Real.mul_self_sqrt (hQnn q b)
    have hr2 : r * r = b ⬝ᵥ (G.hodgeG p *ᵥ b) := Real.mul_self_sqrt (hQnn p b)
    have hsr : s ≤ 2 * r := by nlinarith
    have hrs : r ≤ 2 * s := by nlinarith
    obtain ⟨hr1, hr1'⟩ := hb₁ b
    obtain ⟨hd1, hd1'⟩ := hb₂ b
    have hnb_d : ‖b‖ ≤ d / c₂ := by rw [le_div_iff₀ hc₂]; linarith
    have hnb_r : ‖b‖ ≤ r / c₁ := by rw [le_div_iff₀ hc₁]; linarith
    rw [hT, hD]
    have hk1 : 0 ≤ 2 * C₂ / c₁ * d := by positivity
    have hk2 : 0 ≤ 2 * C₁ / c₂ * s := by positivity
    constructor
    · calc s ≤ 2 * r := hsr
        _ ≤ 2 * (C₁ * ‖b‖) := by linarith
        _ ≤ 2 * (C₁ * (d / c₂)) := by gcongr
        _ = 2 * C₁ / c₂ * d := by ring
        _ ≤ (2 * C₁ / c₂ + 2 * C₂ / c₁) * d := by
          rw [add_mul]; linarith
    · calc d ≤ C₂ * ‖b‖ := hd1'
        _ ≤ C₂ * (r / c₁) := by gcongr
        _ ≤ C₂ * (2 * s / c₁) := by gcongr
        _ = 2 * C₂ / c₁ * s := by ring
        _ ≤ (2 * C₁ / c₂ + 2 * C₂ / c₁) * s := by
          rw [add_mul]; linarith

/-- a class with forward rate `lam` along the integers has forward exponent `lam` along all real
return times, read in the chart (tex 488–492, 812) -/
theorem hasForwardExponent (G : Cover (g := g) (κ := κ) μ) (hRS : L57R.RowSplit G)
    {x : unitAreaLocus A} (hx : x ∈ G.good)
    {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))} {U : Set X}
    (hU : IsOpen U) (hxU : (x : X) ∈ U) {Cc : ℝ} {v : Fin (abelianPeriodDim g m) → ℝ}
    {c : Fin (2 + (G.V.N - 2)) → ℝ} (hc : c ≠ 0)
    (hcmp : ∀ t : ℝ, SL2.aSL t • (x : X) ∈ U →
      ∀ M, KZ.IsCocycleMatrix e e (SL2.aSL t) (x : X) M →
        orbN G (G.sec x) t c ≤
          Cc * Metric.infDist (M.mulVec v) (KZ.relDirections A e (x : X) : Set _) ∧
        Metric.infDist (M.mulVec v) (KZ.relDirections A e (x : X) : Set _) ≤
          Cc * orbN G (G.sec x) t c) {lam : ℝ}
    (hrate : HasRate (fun y => SL2.aSL 1 • y) G.blockT x c lam) :
    KZ.HasForwardExponent A e (x : X) v lam := by
  intro t M ht hret hM
  set p := G.sec x
  have hfl : Tendsto (fun k => ⌊t k⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp ht
  have h1 : Tendsto (fun k => Real.log (orbN G p (⌊t k⌋₊ : ℝ) c) / (⌊t k⌋₊ : ℝ)) atTop (𝓝 lam) := by
    refine (hrate.comp hfl).congr fun k => ?_
    simp only [Function.comp_apply, eucl_iter_eq G hRS hx]
    rfl
  have h2 : Tendsto (fun k => (⌊t k⌋₊ : ℝ) / t k) atTop (𝓝 1) :=
    (tendsto_nat_floor_div_atTop (R := ℝ)).comp ht
  have h3 := h1.mul h2
  rw [mul_one] at h3
  have hdiff : Tendsto (fun k => (Real.log (Metric.infDist ((M k).mulVec v)
      (KZ.relDirections A e (x : X) : Set _)) - Real.log (orbN G p (⌊t k⌋₊ : ℝ) c)) / t k)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => (|Real.log Cc| + 1) / t k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [ht.eventually_gt_atTop 0, hret.eventually (hU.mem_nhds hxU), hM]
      with k hk hkU hkM
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hk]
    refine div_le_div_of_nonneg_right ?_ hk.le
    obtain ⟨c1, c2⟩ := hcmp (t k) hkU (M k) hkM
    have hp1 : 0 < orbN G p (t k) c := orbN_pos G hRS p _ hc
    have hp2 : 0 < orbN G p (⌊t k⌋₊ : ℝ) c := orbN_pos G hRS p _ hc
    set d := Metric.infDist ((M k).mulVec v) (KZ.relDirections A e (x : X) : Set _)
    have hd0 : 0 ≤ d := Metric.infDist_nonneg
    have hCd : 0 < Cc * d := hp1.trans_le c1
    have hd : 0 < d := lt_of_le_of_ne hd0 fun h => by
      rw [← h, mul_zero] at hCd; exact lt_irrefl _ hCd
    have hC : 0 < Cc := (pos_iff_pos_of_mul_pos hCd).2 hd
    have l1 : Real.log (orbN G p (t k) c) ≤ Real.log Cc + Real.log d := by
      rw [← Real.log_mul hC.ne' hd.ne']; exact Real.log_le_log hp1 c1
    have l2 : Real.log d ≤ Real.log Cc + Real.log (orbN G p (t k) c) := by
      rw [← Real.log_mul hC.ne' hp1.ne']; exact Real.log_le_log hd c2
    have hfl1 : |t k - (⌊t k⌋₊ : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Nat.floor_le hk.le, Nat.lt_floor_add_one (t k)]
    have l3 : Real.log (orbN G p (t k) c) ≤ 1 + Real.log (orbN G p (⌊t k⌋₊ : ℝ) c) := by
      have h := Real.log_le_log hp1 (orbN_le G p (t k) (⌊t k⌋₊ : ℝ) c)
      rw [Real.log_mul (Real.exp_pos _).ne' hp2.ne', Real.log_exp] at h
      linarith
    have l4 : Real.log (orbN G p (⌊t k⌋₊ : ℝ) c) ≤ 1 + Real.log (orbN G p (t k) c) := by
      have h := Real.log_le_log hp2 (orbN_le G p (⌊t k⌋₊ : ℝ) (t k) c)
      rw [Real.log_mul (Real.exp_pos _).ne' hp1.ne', Real.log_exp, abs_sub_comm] at h
      linarith
    rw [abs_le]
    constructor <;> linarith [le_abs_self (Real.log Cc)]
  have h4 := hdiff.add h3
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0, hfl.eventually_gt_atTop 0] with k hk hk'
  have hk'' : (⌊t k⌋₊ : ℝ) ≠ 0 := by exact_mod_cast hk'.ne'
  field_simp
  ring

private lemma eucl_mulVec_le_of_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {b : ℝ}
    (hb : ∀ i j, |M i j| ≤ b) (c : Fin n → ℝ) :
    Ruelle79.eucl (M *ᵥ c) ≤ Real.sqrt n * (n * b) * Ruelle79.eucl c := by
  have hb0 : ∀ i j, 0 ≤ b := fun i j => (abs_nonneg _).trans (hb i j)
  have hrow : ‖M *ᵥ c‖ ≤ n * b * Ruelle79.eucl c := by
    refine (pi_norm_le_iff_of_nonneg (by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · have := hb0 ⟨0, h⟩ ⟨0, h⟩; have := Ruelle79.eucl_nonneg c; positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    calc |(M *ᵥ c) i| = |∑ j, M i j * c j| := rfl
      _ ≤ ∑ j, |M i j * c j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, b * Ruelle79.eucl c := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hb i j) (Ruelle79.abs_le_eucl c j) (abs_nonneg _) (hb0 i j)
      _ = n * b * Ruelle79.eucl c := by simp [Finset.sum_const, Finset.card_univ]; ring
  calc Ruelle79.eucl (M *ᵥ c) ≤ Real.sqrt n * ‖M *ᵥ c‖ := eucl_le_norm' _
    _ ≤ Real.sqrt n * (n * b * Ruelle79.eucl c) :=
      mul_le_mul_of_nonneg_left hrow (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- **The Kontsevich–Zorich spectrum of `μ` exists** (tex 488–492): from the multiplicative ergodic
theorem [Ru79], ergodicity, the marked cover (proper modulo deck transformations) and the Hodge row
split. -/
theorem nonempty_spectrum (hMET : METStatement)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (G : Cover (g := g) (κ := κ) μ)
    (hG : ProperMod G) (hRS : L57R.RowSplit G) :
    Nonempty (KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.2.1
  let τ : unitAreaLocus A ≃ᵐ unitAreaLocus A := MeasurableEquiv.smul (SL2.aSL 1)
  have hτ : MeasurePreserving τ μ μ :=
    ⟨τ.measurable, Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ _⟩
  have hbd : ∀ x c, Ruelle79.eucl (G.blockT x *ᵥ c) ≤
      Real.sqrt (2 + (G.V.N - 2) : ℕ) * ((2 + (G.V.N - 2) : ℕ) * Real.exp 1) * Ruelle79.eucl c :=
    fun y c => eucl_mulVec_le_of_entry _ (G.abs_blockT_le y) c
  have hbdi : ∀ x c, Ruelle79.eucl ((G.blockT x)⁻¹ *ᵥ c) ≤
      Real.sqrt (2 + (G.V.N - 2) : ℕ) * ((2 + (G.V.N - 2) : ℕ) * Real.exp 1) * Ruelle79.eucl c :=
    fun y c => by
      rw [G.blockT_inv]; exact eucl_mulVec_le_of_entry _ (G.abs_blockTinv_le y) c
  obtain ⟨D⟩ := hMET (unitAreaLocus A) μ τ hτ _ G.blockT G.measurable_blockT
    (fun y => Matrix.isUnit_det_of_left_inverse (G.blockTinv_mul y))
    (integrable_logPlusNorm G.measurable_blockT hbd)
    (integrable_logPlusNorm (measurable_inv_comp G.measurable_blockT) hbdi)
  have hΔ : ∀ᵐ x ∂μ, x ∈ D.Δ := by rw [ae_iff]; exact D.null_compl
  have hpol := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hτerg : Ergodic τ μ := ergodic_aSL_one μ
  obtain ⟨s₀, lam₀, m₀, hconst⟩ := D.ergodic_const hτerg
  have hne : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨x₀, hx₀, hs₀, hl₀⟩ := (hΔ.and hconst).exists
  -- the statement at one point and one chart
  let P : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) →
      Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) →
      (Fin (s₀ + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)) → Prop := fun x e V E =>
    KZ.IsTangentSpace A μ.support e (x : X) V ∧
      E 0 = V ⊓ KZ.relDirections A e (x : X) ∧ E (Fin.last s₀) = V ∧ Monotone E ∧
      (∀ j : Fin s₀, Module.finrank ℝ (E j.succ) = Module.finrank ℝ (E j.castSucc) + m₀ j) ∧
      ∀ (j : Fin s₀) (v : Fin (abelianPeriodDim g m) → ℝ), v ∈ E j.succ → v ∉ E j.castSucc →
        KZ.HasForwardExponent A e (x : X) v (lam₀ j)
  have hP : ∀ᵐ (x : unitAreaLocus A) ∂μ,
      ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, (x : X) ∈ e.source →
      ∃ VE : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) ×
        (Fin (s₀ + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)), P x e VE.1 VE.2 := by
    filter_upwards [G.ae_Ωs, Measure.support_mem_ae (μ := μ), hΔ, hconst] with x hxΩ hxs hxΔ hxc
    have hx : x ∈ G.good := ⟨hxΩ, hxs⟩
    intro e he hxe
    obtain ⟨hs, hl⟩ := hxc
    obtain ⟨V, π, U, Cc, htan, hU, hxU, hπV, hπK, hcmp⟩ := exists_compare G hG hRS hx he hxe
    have hπK' : ∀ v ∈ V, π v = 0 ↔ v ∈ V ⊓ KZ.relDirections A e (x : X) := fun v hv =>
      ⟨fun h => ⟨hv, (hπK v hv).1 h⟩, fun h => (hπK v hv).2 h.2⟩
    have hdim := finrank_inf_comap V (V ⊓ KZ.relDirections A e (x : X)) π hπV hπK' inf_le_left
    refine ⟨(V, fun j => V ⊓ (D.fwd x j).comap π), htan, ?_, ?_, ?_, ?_, ?_⟩
    · show V ⊓ (D.fwd x 0).comap π = _
      rw [D.fwd_zero]
      ext v
      constructor
      · rintro ⟨h1, h2⟩; exact (hπK' v h1).1 h2
      · intro h; exact ⟨h.1, (hπK' v h.1).2 h⟩
    · show V ⊓ (D.fwd x (Fin.last s₀ : ℕ)).comap π = _
      rw [Fin.val_last, ← hs, D.fwd_top hxΔ, Submodule.comap_top, inf_top_eq]
    · intro a b hab
      exact inf_le_inf_left _ (Submodule.comap_mono (D.fwd_mono x hab))
    · intro j
      have hj : (j : ℕ) < D.s x := by rw [hs]; exact j.2
      show Module.finrank ℝ (V ⊓ (D.fwd x (j.succ : ℕ)).comap π : Submodule ℝ _) =
        Module.finrank ℝ (V ⊓ (D.fwd x (j.castSucc : ℕ)).comap π : Submodule ℝ _) + _
      rw [hdim, hdim, Fin.val_succ, Fin.val_castSucc, D.finrank_fwd_succ hxΔ hj, (hl j j.2).2,
        add_assoc]
    · intro j v hv1 hv0
      have hj : (j : ℕ) < D.s x := by rw [hs]; exact j.2
      have hv : v ∈ V := hv1.1
      have h1 : π v ∈ D.fwd x ((j : ℕ) + 1) := hv1.2
      have h0 : π v ∉ D.fwd x (j : ℕ) := fun h => hv0 ⟨hv, h⟩
      have hπv : π v ≠ 0 := fun h => h0 (by rw [h]; exact Submodule.zero_mem _)
      rw [← (hl j j.2).1]
      refine hasForwardExponent G hRS hx hU hxU hπv (fun t ht M hM => hcmp t ht M hM v hv) ?_
      refine D.fwd_rate x hxΔ j hj (π v) ?_ h0
      rw [iSup_le_eq_lt_succ]
      exact h1
  let Vf : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) →
      Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) := fun x e =>
    if h : ∃ VE : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) ×
      (Fin (s₀ + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)), P x e VE.1 VE.2
      then h.choose.1 else ⊥
  let Ef : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) →
      Fin (s₀ + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) := fun x e =>
    if h : ∃ VE : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) ×
      (Fin (s₀ + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)), P x e VE.1 VE.2
      then h.choose.2 else fun _ => ⊥
  refine ⟨{ p := s₀, χ := fun i => lam₀ (Fin.rev i), k := fun i => m₀ (Fin.rev i)
            V := Vf, E := Ef,
            χ_anti := ?_, k_pos := ?_, filtration := ?_ }⟩
  · intro i j hij
    have h1 : ((Fin.rev j : Fin s₀) : ℕ) < (Fin.rev i : Fin s₀) := Fin.rev_lt_rev.2 hij
    show lam₀ (Fin.rev j : Fin s₀) < lam₀ (Fin.rev i : Fin s₀)
    rw [← (hl₀ _ (Fin.rev j).2).1, ← (hl₀ _ (Fin.rev i).2).1]
    exact D.lam_strictMono x₀ hx₀ _ _ h1 (by rw [hs₀]; exact (Fin.rev i).2)
  · intro i
    show 1 ≤ m₀ (Fin.rev i : Fin s₀)
    rw [← (hl₀ _ (Fin.rev i).2).2]
    exact Nat.one_le_iff_ne_zero.2 fun h =>
      D.W_ne_bot hx₀ (by rw [hs₀]; exact (Fin.rev i).2) (Submodule.finrank_eq_zero.1 h)
  · filter_upwards [hP] with x hx
    intro e he hxe
    have h := hx e he hxe
    have key : P x e (Vf x e) (Ef x e) := by
      simp only [Vf, Ef, dite_eq_left h]
      exact h.choose_spec
    simp only [Fin.rev_rev]
    exact key

end Sat15
end RationalBilliards
