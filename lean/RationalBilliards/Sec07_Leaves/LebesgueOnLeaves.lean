/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L717_CriticalSet

/-!
# The affine measure is Lebesgue on the flat leaves

`Sat6L717.LeafLebesgue` (tex 2818-2822, "Fubini's theorem within the row and then across rows") is
derived here from the definition of an affine invariant measure (tex 766-770: in period charts the
cone measure is Lebesgue measure on `V × V`) and from one local fact about components.

* `LocPlaque G`: near every point of the marked cover, two points with the same second row lie in
  the same component. "Recall that a *component* is a connected component of a fiber of the second
  row" (tex 2203-2204).
* `null_of_slices`: a Borel set of a vector space which meets every translate of a parametrized
  subspace in a null set is null.
* `volume_cone_null`: the cone over a set of the cover which is null in every complete leaf is null
  in `V × V`.
* **`leafLebesgue_of_affine`**: `LeafLebesgue I`.

Proper orbit closures and points on several branches are allowed: the local form of the affine
measure is a finite sum over the branches through the point, and a branch other than the one of the
sheet meets it in a proper subspace.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Thm18
namespace Sat7

open Dynamics Moduli StratumInputs

/-- **Fubini along the translates of a parametrized subspace** -/
theorem null_of_slices {E F : Type*} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
    [MeasurableSpace F] (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant] (ν : Measure F)
    [SFinite ν] (hν : ν ≠ 0) {κ : F → E} (hκ : Measurable κ) {S : Set E} (hS : MeasurableSet S)
    (h : ∀ v, ν {w | v + κ w ∈ S} = 0) : μ S = 0 := by
  set P : Set (E × F) := {x | x.1 + κ x.2 ∈ S} with hP
  have hPm : MeasurableSet P := (measurable_fst.add (hκ.comp measurable_snd)) hS
  have h1 : μ.prod ν P = 0 :=
    (Measure.measure_prod_null hPm).2 (Eventually.of_forall fun v => h v)
  rw [Measure.prod_apply_symm hPm] at h1
  have h2 : ∀ w, μ ((fun v => (v, w)) ⁻¹' P) = μ S := fun w => measure_preimage_add_right μ (κ w) S
  simp only [h2, lintegral_const, mul_eq_zero, Measure.measure_univ_eq_zero] at h1
  exact h1.resolve_right hν

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **Components are locally the plaques of the second row** (D, tex 2203-2204 with 768-769). -/
def LocPlaque (G : Cover (g := g) (κ := κ) μ) : Prop :=
  ∀ p : G.Mt, ∃ O ∈ 𝓝 p, ∀ q ∈ O, ∀ q' ∈ O, (G.dev q).2 = (G.dev q').2 → G.comp q = G.comp q'

/-- **`LocPlaque` from the definition of a component**: if two points of one connected component of
a fibre of the second row have the same component index ("a component is a connected component of a
fiber of the second row", tex 2203-2204), then components are locally plaques. The developed rows
are local coordinates (`Cover.dev_local`, tex 768-769), and `{x : Ω(x, y) = 1}` meets a ball in a
convex set. -/
theorem locPlaque_of_connected (G : Cover (g := g) (κ := κ) μ)
    (h : ∀ p q : G.Mt, q ∈ connectedComponentIn {q | (G.dev q).2 = (G.dev p).2} p →
      G.comp q = G.comp p) : LocPlaque G := by
  intro p
  obtain ⟨E, hpE, hfE⟩ := G.dev_local p
  obtain ⟨B, hB, hBt⟩ := isOpen_induced_iff.1 E.open_target
  have hpB : G.dev p ∈ B := by
    have h1 : E p ∈ Subtype.val ⁻¹' B := by rw [hBt]; exact E.map_source hpE
    rw [← hfE] at h1
    exact h1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hB _ hpB
  have hEd : ∀ q, (E q).1 = G.dev q := fun q => by rw [← hfE]
  refine ⟨E.source ∩ G.dev ⁻¹' Metric.ball (G.dev p) ε, inter_mem (E.open_source.mem_nhds hpE)
    (G.dev_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)), ?_⟩
  rintro q ⟨hq, hqb⟩ q' ⟨hq', hqb'⟩ hy
  -- the plaque in the chart
  set y := (G.dev q').2 with hyd
  set Pl : Set (Fin G.V.dV → ℝ) := {x | (x, y) ∈ Metric.ball (G.dev p) ε ∧ G.V.Ωf x y = 1} with hPl
  have hconv : Convex ℝ Pl := by
    have h1 : Pl = Metric.ball (G.dev p).1 ε ∩ {x | y ∈ Metric.ball (G.dev p).2 ε} ∩
        {x | G.V.Ωf.flip y x = 1} := by
      ext x
      have hb : (x, y) ∈ Metric.ball (G.dev p) ε ↔
          x ∈ Metric.ball (G.dev p).1 ε ∧ y ∈ Metric.ball (G.dev p).2 ε := by
        simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp only [hPl, hb, mem_inter_iff, mem_ofPred_eq, LinearMap.flip_apply]
    rw [h1]
    refine ((convex_ball _ _).inter ?_).inter (convex_hyperplane (LinearMap.isLinear _) 1)
    by_cases h2 : y ∈ Metric.ball (G.dev p).2 ε
    · simp only [h2, Set.ofPred_true]; exact convex_univ
    · simp only [h2, Set.ofPred_false]; exact convex_empty
  let σ : Pl → {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) // G.V.Ωf q.1 q.2 = 1} :=
    fun x => ⟨(x.1, y), x.2.2⟩
  have hσ : Continuous σ := (continuous_subtypeVal.prodMk continuous_const).subtype_mk _
  have hσt : ∀ x, σ x ∈ E.target := fun x => by
    rw [← hBt]
    exact hball x.2.1
  have hc : Continuous fun x : Pl => E.symm (σ x) :=
    E.continuousOn_symm.comp_continuous hσ hσt
  have hpre : IsPreconnected (range fun x : Pl => E.symm (σ x)) := by
    have : PreconnectedSpace Pl := Subtype.preconnectedSpace hconv.isPreconnected
    exact isPreconnected_range hc
  have hsub : (range fun x : Pl => E.symm (σ x)) ⊆ {r | (G.dev r).2 = (G.dev q').2} := by
    rintro _ ⟨x, rfl⟩
    show (G.dev (E.symm (σ x))).2 = _
    rw [← hEd, E.right_inv (hσt x)]
  have hmem : ∀ r, r ∈ E.source → G.dev r ∈ Metric.ball (G.dev p) ε → (G.dev r).2 = y →
      r ∈ range fun x : Pl => E.symm (σ x) := by
    intro r hr hrb hry
    have e1 : ((G.dev r).1, y) = G.dev r := Prod.ext rfl hry.symm
    refine ⟨⟨(G.dev r).1, by rw [e1]; exact hrb, by rw [← hry]; exact G.dev_area r⟩, ?_⟩
    show E.symm (σ _) = r
    have e2 : σ ⟨(G.dev r).1, by rw [e1]; exact hrb, by rw [← hry]; exact G.dev_area r⟩ = E r :=
      Subtype.ext (by rw [hEd]; exact e1)
    rw [e2, E.left_inv hr]
  exact h q' q (hpre.subset_connectedComponentIn (hmem q' hq' hqb' rfl) hsub (hmem q hq hqb hy))

lemma continuous_Ωf (V : VModel) :
    Continuous fun z : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) => V.Ωf z.1 z.2 := by
  have habs : Continuous V.absP := LinearMap.continuous_of_finiteDimensional _
  simp only [VModel.Ωf_apply]
  exact (habs.comp continuous_fst).dotProduct
    (Continuous.matrix_mulVec continuous_const (habs.comp continuous_snd))

/-- the cone coordinates `(r, q) ↦ (r y_q, r x_q)` -/
def coneF (G : Cover (g := g) (κ := κ) μ) (x : ℝ × G.Mt) :
    (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) := (x.1 • (G.dev x.2).2, x.1 • (G.dev x.2).1)

lemma continuous_coneF (G : Cover (g := g) (κ := κ) μ) : Continuous (coneF G) :=
  (continuous_fst.smul (G.dev_cont.comp continuous_snd).snd).prodMk
    (continuous_fst.smul (G.dev_cont.comp continuous_snd).fst)

lemma Ωf_coneF (G : Cover (g := g) (κ := κ) μ) (x : ℝ × G.Mt) :
    G.V.Ωf (coneF G x).2 (coneF G x).1 = x.1 ^ 2 := by
  simp only [coneF, map_smul, LinearMap.smul_apply, G.dev_area, smul_eq_mul]
  ring

/-- **The cone over a leafwise null set is null in `V × V`** (tex 2818-2822). -/
theorem volume_cone_null (G : Cover (g := g) (κ := κ) μ) [PolishSpace G.Mt] {O N : Set G.Mt}
    (hO : ∀ q ∈ O, ∀ q' ∈ O, (G.dev q).2 = (G.dev q').2 → G.comp q = G.comp q')
    (hinj : InjOn G.dev O) (hOm : MeasurableSet O) (hN : MeasurableSet N)
    (hNc : N ⊆ G.comp ⁻¹' G.completeC)
    (h0 : ∀ b ∈ G.completeC, (volume : Measure (Fin (G.V.dV - 1) → ℝ)) (G.Φ b ⁻¹' N) = 0)
    {J : Set ℝ} (hJm : MeasurableSet J) (hJ : ∀ r ∈ J, 0 < r) :
    volume (coneF G '' (J ×ˢ (N ∩ O))) = 0 := by
  have hsq : ∀ x x' : ℝ × G.Mt, 0 < x.1 → 0 < x'.1 →
      G.V.Ωf (coneF G x).2 (coneF G x).1 = G.V.Ωf (coneF G x').2 (coneF G x').1 → x.1 = x'.1 := by
    intro x x' h1 h2 h
    rw [Ωf_coneF, Ωf_coneF] at h
    exact (sq_eq_sq₀ h1.le h2.le).1 h
  have hin : InjOn (coneF G) (J ×ˢ (N ∩ O)) := by
    rintro ⟨r, q⟩ ⟨hr, -, hq⟩ ⟨r', q'⟩ ⟨hr', -, hq'⟩ h
    have e : r = r' := hsq (r, q) (r', q') (hJ r hr) (hJ r' hr') (by rw [h])
    subst e
    have h1 := smul_right_injective _ (hJ r hr).ne' (congrArg Prod.fst h)
    have h2 := smul_right_injective _ (hJ r hr).ne' (congrArg Prod.snd h)
    exact Prod.ext rfl (hinj hq hq' (Prod.ext h2 h1))
  have hZ : MeasurableSet (coneF G '' (J ×ˢ (N ∩ O))) :=
    (hJm.prod (hN.inter hOm)).image_of_continuousOn_injOn (continuous_coneF G).continuousOn hin
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hZ]
  refine Eventually.of_forall fun y => ?_
  simp only [Pi.zero_apply]
  by_cases hne : (Prod.mk y ⁻¹' (coneF G '' (J ×ˢ (N ∩ O)))).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne, measure_empty]
  obtain ⟨_, ⟨r₀, q₀⟩, ⟨hr₀, hq₀N, hq₀⟩, he₀⟩ := hne
  have hy₀ : r₀ • (G.dev q₀).2 = y := congrArg Prod.fst he₀
  obtain ⟨x0, y0, ι0, hι0, hxy0, hιy0, hd0⟩ := G.dev_Φ _ (hNc hq₀N)
  obtain ⟨w₀, hw₀⟩ := G.surj_Φ _ (hNc hq₀N) q₀ rfl
  have hy0 : (G.dev q₀).2 = y0 := by rw [← hw₀, hd0]
  have hκy : ∀ w, G.V.Ωf (ι0 w) y = 0 := fun w => by
    rw [← hy₀, hy0, map_smul, hιy0, smul_zero]
  refine null_of_slices volume (volume : Measure (Fin (G.V.dV - 1) → ℝ))
    (NeZero.ne _) (κ := ι0)
    (LinearMap.continuous_of_finiteDimensional ι0).measurable (measurable_prodMk_left hZ)
    fun v => ?_
  by_cases hne1 : {w | v + ι0 w ∈ Prod.mk y ⁻¹' (coneF G '' (J ×ˢ (N ∩ O)))}.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne1, measure_empty]
  obtain ⟨u₁, ⟨r₁, q₁⟩, ⟨hr₁, hq₁N, hq₁⟩, he₁⟩ := hne1
  have hy₁ : r₁ • (G.dev q₁).2 = y := congrArg Prod.fst he₁
  have hx₁ : r₁ • (G.dev q₁).1 = v + ι0 u₁ := congrArg Prod.snd he₁
  have hr₁0 := hJ r₁ hr₁
  obtain ⟨x1, y1, ι1, hι1, hxy1, hιy1, hd1⟩ := G.dev_Φ _ (hNc hq₁N)
  obtain ⟨w₁, hw₁⟩ := G.surj_Φ _ (hNc hq₁N) q₁ rfl
  have hy1 : (G.dev q₁).2 = y1 := by rw [← hw₁, hd1]
  -- the two parametrizations of `y^⊥`
  have hrange : ∀ u, ∃ u', (r₁⁻¹ • ι0) u = ι1 u' := fun u => by
    have h : ι0 u ∈ LinearMap.range ι1 := by
      rw [G.range_ι_eq hι1 hxy1 hιy1]
      show G.V.Ωf (ι0 u) y1 = 0
      have h1 := hκy u
      rw [← hy₁, hy1, map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left hr₁0.ne'
    obtain ⟨u', hu'⟩ := h
    exact ⟨r₁⁻¹ • u', by rw [map_smul, hu']; rfl⟩
  obtain ⟨T, hT⟩ := Stage717.exists_mat_of_forall _ _ hrange
  have hTinj : Function.Injective T.mulVecLin := by
    intro u u' h
    have h1 : ι1 (T *ᵥ u) = ι1 (T *ᵥ u') := congrArg ι1 h
    rw [← hT, ← hT] at h1
    exact hι0 (smul_right_injective _ (inv_ne_zero hr₁0.ne') h1)
  have hdet : LinearMap.det T.mulVecLin ≠ 0 := by
    have h := (LinearEquiv.det (LinearEquiv.ofInjectiveEndo _ hTinj)).ne_zero
    rwa [LinearEquiv.coe_det] at h
  set c := w₁ - T *ᵥ u₁ with hc
  have hsub : {w | v + ι0 w ∈ Prod.mk y ⁻¹' (coneF G '' (J ×ˢ (N ∩ O)))} ⊆
      T.mulVecLin ⁻¹' ((fun w => w + c) ⁻¹' (G.Φ (G.comp q₁) ⁻¹' N)) := by
    rintro w ⟨⟨r, q⟩, ⟨hr, hqN, hq⟩, he⟩
    have hy : r • (G.dev q).2 = y := congrArg Prod.fst he
    have hx : r • (G.dev q).1 = v + ι0 w := congrArg Prod.snd he
    have hrr : r = r₁ := hsq (r, q) (r₁, q₁) (hJ r hr) hr₁0 (by
      rw [he, he₁]
      simp only [map_add, LinearMap.add_apply, hκy])
    subst hrr
    have hyy : (G.dev q).2 = (G.dev q₁).2 :=
      smul_right_injective _ hr₁0.ne' (hy.trans hy₁.symm)
    have hcc := hO q hq q₁ hq₁ hyy
    obtain ⟨w', hw'⟩ := G.surj_Φ _ (hNc hq₁N) q hcc
    have e1 : (G.dev q).1 = x1 + ι1 w' := by rw [← hw', hd1]
    have e2 : (G.dev q₁).1 = x1 + ι1 w₁ := by rw [← hw₁, hd1]
    have e3 : ι1 w' = ι1 (T *ᵥ w + c) := by
      rw [hc, map_add, map_sub, ← hT, ← hT]
      simp only [LinearMap.smul_apply]
      have h1 : r • ι1 w' - r • ι1 w₁ = ι0 w - ι0 u₁ := by
        have h2 := hx
        have h3 := hx₁
        rw [e1, smul_add] at h2
        rw [e2, smul_add] at h3
        have h4 := congrArg₂ (· - ·) h2 h3
        simp only [add_sub_add_left_eq_sub] at h4
        exact h4
      have h2 : ι1 w' - ι1 w₁ = r⁻¹ • (ι0 w - ι0 u₁) := by
        rw [← h1, ← smul_sub, inv_smul_smul₀ hr₁0.ne']
      rw [eq_add_of_sub_eq h2, smul_sub]
      abel
    show G.Φ (G.comp q₁) (T *ᵥ w + c) ∈ N
    rw [← hι1 e3, hw']
    exact hqN
  refine measure_mono_null hsub ?_
  rw [Measure.addHaar_preimage_linearMap _ hdet, measure_preimage_add_right, h0 _ (hNc hq₁N),
    mul_zero]

/-- **One of the branches of the affine measure is the branch of the sheet** (tex 768-770): an open
set of the area-one locus of `V × V` whose image lies in finitely many `V_i × V_i` has `V ⊆ V_i` for
one `i`. -/
theorem exists_branch (V : VModel) {d k : ℕ} (ι : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (Vi : Fin k → Submodule ℝ (Fin d → ℝ))
    (O : Set {q : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) // V.Ωf q.1 q.2 = 1}) (hO : IsOpen O)
    (hne : O.Nonempty) (h : ∀ q ∈ O, ∃ i, ι q.1.1 ∈ Vi i ∧ ι q.1.2 ∈ Vi i) :
    ∃ i, LinearMap.range ι ≤ Vi i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨B, hB, rfl⟩ := isOpen_induced_iff.1 hO
  set P : Set ((Fin V.dV → ℝ) × (Fin V.dV → ℝ)) := {z | 0 < V.Ωf z.1 z.2} with hP
  have hPo : IsOpen P := isOpen_lt continuous_const (continuous_Ωf V)
  set n : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) → (Fin V.dV → ℝ) × (Fin V.dV → ℝ) :=
    fun z => (√(V.Ωf z.1 z.2))⁻¹ • z with hn
  have hc1 : Continuous fun z : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) => √(V.Ωf z.1 z.2) :=
    Real.continuous_sqrt.comp (continuous_Ωf V)
  have hc2 : ContinuousOn
      (fun z : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) => (√(V.Ωf z.1 z.2))⁻¹) P :=
    hc1.continuousOn.inv₀ fun z hz => (Real.sqrt_pos.2 (show 0 < V.Ωf z.1 z.2 from hz)).ne'
  have hnc : ContinuousOn n P := hc2.smul continuousOn_id
  have hDo : IsOpen (P ∩ n ⁻¹' B) := hnc.isOpen_inter_preimage hPo hB
  obtain ⟨⟨z₀, hz₀⟩, hz₀B⟩ := hne
  have hDne : (P ∩ n ⁻¹' B).Nonempty := ⟨z₀, by simp [hP, hz₀], by
    show n z₀ ∈ B
    simp only [hn, hz₀, Real.sqrt_one, inv_one, one_smul]
    exact hz₀B⟩
  have hsub : P ∩ n ⁻¹' B ⊆ ⋃ i, (((Vi i).comap ι).prod ((Vi i).comap ι) :
      Set ((Fin V.dV → ℝ) × (Fin V.dV → ℝ))) := by
    rintro z ⟨hz, hzB⟩
    have hz1 : 0 < V.Ωf z.1 z.2 := hz
    have hs : 0 < √(V.Ωf z.1 z.2) := Real.sqrt_pos.2 hz1
    have hΩ : V.Ωf (n z).1 (n z).2 = 1 := by
      simp only [hn, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hz1.le]
      exact inv_mul_cancel₀ hz1.ne'
    obtain ⟨i, h1, h2⟩ := h ⟨n z, hΩ⟩ hzB
    have hz' : z = √(V.Ωf z.1 z.2) • n z := by simp only [hn]; rw [smul_inv_smul₀ hs.ne']
    refine mem_iUnion.2 ⟨i, ?_⟩
    rw [hz']
    exact Submodule.smul_mem _ _ ⟨h1, h2⟩
  have h0 : volume (P ∩ n ⁻¹' B) = 0 := by
    refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    have hH : (volume : Measure ((Fin V.dV → ℝ) × (Fin V.dV → ℝ))).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure _ _
    refine Measure.addHaar_submodule _ _ fun htop => hcon i ?_
    rintro _ ⟨u, rfl⟩
    have : (u, (0 : Fin V.dV → ℝ)) ∈ ((Vi i).comap ι).prod ((Vi i).comap ι) := by
      rw [htop]; trivial
    exact this.1
  exact (hDo.measure_pos volume hDne).ne' h0

/-- the radial weight charges every neighbourhood of `1` -/
lemma radialWeight_pos {m' : ℕ} (hm : 1 ≤ m') {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    radialWeightMeasure m' {r : {r : ℝ // 0 < r} | |(r : ℝ) - 1| < ε} ≠ 0 := by
  intro h0
  set a : {r : ℝ // 0 < r} := ⟨1 - ε / 2, by linarith⟩ with ha
  have hsub : Iic (1 : {r : ℝ // 0 < r}) ⊆ Iic a ∪ {r : {r : ℝ // 0 < r} | |(r : ℝ) - 1| < ε} := by
    intro r hr
    have hr1 : (r : ℝ) ≤ 1 := hr
    by_cases h : (r : ℝ) ≤ 1 - ε / 2
    · exact Or.inl h
    · refine Or.inr ?_
      push Not at h
      show |(r : ℝ) - 1| < ε
      rw [abs_lt]
      constructor <;> linarith
  have h1 := (measure_mono hsub).trans (measure_union_le (μ := radialWeightMeasure m') _ _)
  rw [h0, add_zero, radialWeightMeasure_apply_Iic hm, radialWeightMeasure_apply_Iic hm] at h1
  have h2 : (1 - ε / 2 : ℝ) ^ (2 * m') < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have h3 : ((1 : {r : ℝ // 0 < r}) : ℝ) ^ (2 * m') = 1 := by
    rw [show ((1 : {r : ℝ // 0 < r}) : ℝ) = 1 from rfl, one_pow]
  rw [h3] at h1
  exact absurd ((ENNReal.ofReal_le_ofReal_iff (pow_nonneg a.2.le _)).1 h1) (not_le.2 h2)

/-- **A linear image of a null set of `V × V` is null for a Haar measure on `W × W`, `W = ι V`** -/
lemma haar_null_of_null (V : VModel) {d : ℕ} {ι : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    (hι : Function.Injective ι) {W : Submodule ℝ (Fin d → ℝ)} (hW : W = LinearMap.range ι)
    (ν : Measure (complexifiedSubspace W)) [ν.IsAddHaarMeasure]
    {Z : Set ((Fin V.dV → ℝ) × (Fin V.dV → ℝ))} (hZ : volume Z = 0) :
    ν {c | ∃ z ∈ Z, (c : PeriodSpace d) = (ι z.2, ι z.1)} = 0 := by
  let L : ((Fin V.dV → ℝ) × (Fin V.dV → ℝ)) →ₗ[ℝ] complexifiedSubspace W :=
    ((ι ∘ₗ LinearMap.snd ℝ _ _).prod (ι ∘ₗ LinearMap.fst ℝ _ _)).codRestrict _ fun z =>
      ⟨hW ▸ ⟨z.2, rfl⟩, hW ▸ ⟨z.1, rfl⟩⟩
  have hL : ∀ z, (L z : PeriodSpace d) = (ι z.2, ι z.1) := fun z => rfl
  have hbij : Function.Bijective L := by
    constructor
    · intro z z' h
      have h1 : (ι z.2, ι z.1) = (ι z'.2, ι z'.1) := by rw [← hL, ← hL, h]
      exact Prod.ext (hι (congrArg Prod.snd h1)) (hι (congrArg Prod.fst h1))
    · rintro ⟨⟨a, b⟩, ha, hb⟩
      have ha' : a ∈ LinearMap.range ι := hW ▸ ha
      have hb' : b ∈ LinearMap.range ι := hW ▸ hb
      obtain ⟨x, rfl⟩ := ha'
      obtain ⟨y, rfl⟩ := hb'
      exact ⟨(y, x), Subtype.ext rfl⟩
  let Ψ : ((Fin V.dV → ℝ) × (Fin V.dV → ℝ)) ≃L[ℝ] complexifiedSubspace W :=
    (LinearEquiv.ofBijective L hbij).toContinuousLinearEquiv
  have hH : (volume : Measure ((Fin V.dV → ℝ) × (Fin V.dV → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hH2 : (volume.map Ψ).IsAddHaarMeasure := Ψ.isAddHaarMeasure_map volume
  refine Measure.absolutelyContinuous_isAddHaarMeasure ν (volume.map Ψ) ?_
  have hm : volume.map Ψ {c | ∃ z ∈ Z, (c : PeriodSpace d) = (ι z.2, ι z.1)} =
      volume (Ψ ⁻¹' {c | ∃ z ∈ Z, (c : PeriodSpace d) = (ι z.2, ι z.1)}) :=
    Ψ.toHomeomorph.toMeasurableEquiv.map_apply (μ := volume) _
  rw [hm]
  refine measure_mono_null ?_ hZ
  rintro z ⟨z', hz', h⟩
  have h1 : L z = L z' := Subtype.ext h
  rw [hbij.1 h1]
  exact hz'

/-- **The affine measure is Lebesgue on the flat leaves**: `LeafLebesgue` from the definition of an
affine invariant measure (tex 766-770) and the local form of the components (tex 2203-2204). -/
theorem leafLebesgue_of_affine {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
    [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
    {I : StratumInputs 𝔐 μ} [PolishSpace I.G.Mt]
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (hloc : LocPlaque I.G) :
    Sat6L717.LeafLebesgue I := by
  intro N hN hNull
  have hPM : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := inferInstance
  have hQ : IsQuadraticConeScaling A :=
    IsIntegralPeriodManifold.isQuadraticConeScaling (d := abelianPeriodDim g m) (A := A)
  have hcs : ContinuousSMul {r : ℝ // 0 < r} X := hQ.continuousSMul
  obtain ⟨-, hprob, -, -, m', hm1, -, haff⟩ := hμ
  set N' := N ∩ I.G.comp ⁻¹' I.G.completeC with hN'
  have hN'm : MeasurableSet N' := hN.inter (I.G.measurable_comp I.G.measurableSet_completeC)
  have hN'0 : ∀ b ∈ I.G.completeC,
      (volume : Measure (Fin (I.G.V.dV - 1) → ℝ)) (I.G.Φ b ⁻¹' N') = 0 := fun b hb =>
    measure_mono_null (preimage_mono inter_subset_left) (hNull b hb)
  refine measure_null_of_locally_null _ fun p _ => ?_
  -- the charts at `p`
  set x₀ : X := (I.G.pr p : X) with hx₀
  have hone : ∀ x : X, (1 : {r : ℝ // 0 < r}) • x = x := one_smul _
  have hCone : ∀ q : I.G.Mt, (I.G.pr q : X) ∈ radialConeMap A '' (univ ×ˢ μ.support) := fun q =>
    ⟨(1, I.G.pr q), ⟨trivial, I.G.pr_mem q⟩, hone _⟩
  obtain ⟨e, he, hx0e, k, V, U, c, μV, -, hdim, hUo, hx0U, hUe, hc, hbranch, hmap⟩ :=
    haff x₀ (hCone p)
  obtain ⟨ι, hι, hev, -⟩ := I.G.chart p e he hx0e
  obtain ⟨E₀, hpE, hfE⟩ := I.G.dev_local p
  obtain ⟨O₁, hO₁, hO₁c⟩ := hloc p
  have hprX : Continuous fun q : I.G.Mt => (I.G.pr q : X) := continuous_subtypeVal.comp I.G.pr_cont
  have hOn : ({q | e (I.G.pr q : X) = (ι (I.G.dev q).1, ι (I.G.dev q).2)} ∩ O₁) ∩
      ((fun q : I.G.Mt => (I.G.pr q : X)) ⁻¹' U ∩ E₀.source) ∈ 𝓝 p :=
    inter_mem (inter_mem hev hO₁) (inter_mem (hprX.continuousAt.preimage_mem_nhds
      (hUo.mem_nhds hx0U)) (E₀.open_source.mem_nhds hpE))
  obtain ⟨O, hOsub, hOo, hpO⟩ := mem_nhds_iff.1 hOn
  have hOe : ∀ q ∈ O, e (I.G.pr q : X) = (ι (I.G.dev q).1, ι (I.G.dev q).2) := fun q hq =>
    (hOsub hq).1.1
  have hOc : ∀ q ∈ O, ∀ q' ∈ O, (I.G.dev q).2 = (I.G.dev q').2 → I.G.comp q = I.G.comp q' :=
    fun q hq q' hq' => hO₁c q (hOsub hq).1.2 q' (hOsub hq').1.2
  have hOU : ∀ q ∈ O, (I.G.pr q : X) ∈ U := fun q hq => (hOsub hq).2.1
  have hOE : O ⊆ E₀.source := fun q hq => (hOsub hq).2.2
  have hinj : InjOn I.G.dev O := fun q hq q' hq' h => by
    refine E₀.injOn (hOE hq) (hOE hq') ?_
    rw [← hfE]
    exact Subtype.ext h
  refine ⟨N' ∩ O, mem_nhdsWithin.2 ⟨O, hOo, hpO, fun q hq => ⟨hq.2, hq.1⟩⟩, ?_⟩
  -- the branch of the sheet
  have hbr : ∀ q ∈ O, ∃ i, ι (I.G.dev q).1 ∈ V i ∧ ι (I.G.dev q).2 ∈ V i := fun q hq => by
    have h1 : e (I.G.pr q : X) ∈ e '' (U ∩ radialConeMap A '' (univ ×ˢ μ.support)) :=
      ⟨_, ⟨hOU q hq, hCone q⟩, rfl⟩
    rw [hbranch] at h1
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1.2
    rw [hOe q hq] at hi
    exact ⟨i, hi.1, hi.2⟩
  obtain ⟨i₀, hi₀⟩ := exists_branch I.G.V ι V (E₀ '' O) (E₀.isOpen_image_of_subset_source hOo hOE)
    ⟨_, p, hpO, rfl⟩ (by
      rintro _ ⟨q, hq, rfl⟩
      rw [← hfE]
      exact hbr q hq)
  have hrank : Module.finrank ℝ (LinearMap.range ι) ≤ m' :=
    (Submodule.finrank_mono hi₀).trans (hdim i₀).le
  -- the pieces with a uniform radial interval
  set J : ℕ → Set {r : ℝ // 0 < r} := fun n => {r | |(r : ℝ) - 1| < 1 / ((n : ℝ) + 1)} with hJ
  set T : ℕ → Set (unitAreaLocus A) := fun n => {t | (∃ q ∈ N' ∩ O, I.G.pr q = t) ∧ ∀ r ∈ J n,
    r • (t : X) ∈ U ∧ e (r • (t : X)) = ((r : ℝ) • (e (t : X)).1, (r : ℝ) • (e (t : X)).2)} with hT
  have hTcov : ∀ q ∈ N' ∩ O, ∃ n, I.G.pr q ∈ T n := by
    intro q hq
    have hqU := hOU q hq.2
    have h1 : ∀ᶠ r : {r : ℝ // 0 < r} in 𝓝 1, r • (I.G.pr q : X) ∈ U := by
      have hcont : Continuous fun r : {r : ℝ // 0 < r} => r • (I.G.pr q : X) :=
        continuous_id.smul continuous_const
      exact hcont.continuousAt.preimage_mem_nhds (hUo.mem_nhds (by rw [hone]; exact hqU))
    have h2 := h1.and (hPM.local_posReal_linear e he _ (hUe hqU))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h2
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨n, ⟨q, hq, rfl⟩, fun r hr => ?_⟩
    have h3 := hball (show dist r 1 < ε from (show |(r : ℝ) - 1| < _ from hr).trans hn)
    exact ⟨h3.1, h3.2.2⟩
  have hT0 : ∀ n, μ (T n) = 0 := by
    intro n
    set En : Set X := radialConeMap A '' (J n ×ˢ T n) with hEn
    have hEU : En ⊆ U := by
      rintro _ ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
      exact (ht.2 r hr).1
    set Jr : Set ℝ := {r | 0 < r ∧ |r - 1| < 1 / ((n : ℝ) + 1)} with hJr
    have hJrm : MeasurableSet Jr := (measurableSet_lt (f := fun _ : ℝ => (0 : ℝ))
      (g := fun r : ℝ => r) measurable_const measurable_id).inter
      (measurableSet_lt (f := fun r : ℝ => |r - 1|)
        (g := fun _ : ℝ => 1 / ((n : ℝ) + 1))
        (continuous_abs.measurable.comp (measurable_id.sub_const 1)) measurable_const)
    set Z := coneF I.G '' (Jr ×ˢ (N' ∩ O)) with hZ
    have hZ0 : volume Z = 0 := volume_cone_null I.G hOc hinj hOo.measurableSet hN'm
      inter_subset_right hN'0 hJrm fun r hr => hr.1
    have heE : e '' En ⊆ {c | ∃ z ∈ Z, c = (ι z.2, ι z.1)} := by
      rintro _ ⟨_, ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩, rfl⟩
      obtain ⟨q, hq, rfl⟩ := ht.1
      refine ⟨coneF I.G ((r : ℝ), q), ⟨((r : ℝ), q), ⟨⟨r.2, hr⟩, hq⟩, rfl⟩, ?_⟩
      show e (r • (I.G.pr q : X)) = _
      rw [(ht.2 r hr).2, hOe q hq.2]
      simp only [coneF, map_smul]
    have hnull : ∀ j, μV j (Subtype.val ⁻¹' (e '' En)) = 0 := by
      intro j
      have : (μV j).IsAddHaarMeasure := (hc j).2.2
      by_cases hle : V j ≤ LinearMap.range ι
      · have hVj : V j = LinearMap.range ι :=
          Submodule.eq_of_le_of_finrank_le hle (by rw [hdim j]; exact hrank)
        refine measure_mono_null (fun x hx => ?_) (haar_null_of_null I.G.V hι hVj (μV j) hZ0)
        exact heE hx
      · have hne : ((LinearMap.range ι).prod (LinearMap.range ι)).comap
            (complexifiedSubspace (V j)).subtype ≠ ⊤ := by
          intro htop
          refine hle fun x hx => ?_
          have h1 : (⟨(x, 0), hx, Submodule.zero_mem _⟩ : complexifiedSubspace (V j)) ∈
              ((LinearMap.range ι).prod (LinearMap.range ι)).comap
                (complexifiedSubspace (V j)).subtype := by rw [htop]; trivial
          exact h1.1
        refine measure_mono_null (fun x hx => ?_) (Measure.addHaar_submodule (μV j) _ hne)
        obtain ⟨z, -, hz⟩ := heE hx
        show (x : PeriodSpace _) ∈ (LinearMap.range ι).prod (LinearMap.range ι)
        rw [hz]
        exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    set νc := homogeneousConeMeasure A m' μ with hνc
    have hae : AEMeasurable e (νc.restrict U) :=
      (e.continuousOn.mono hUe).aemeasurable hUo.measurableSet
    have h1 : νc En ≤ (νc.restrict U) En := by
      have := Measure.le_restrict_apply (μ := νc) U En
      rwa [inter_eq_left.2 hEU] at this
    have h2 : (νc.restrict U) En ≤ Measure.map e (νc.restrict U) (e '' En) :=
      (measure_mono (subset_preimage_image _ _)).trans (Measure.le_map_apply hae _)
    have h3 : Measure.map e (νc.restrict U) (e '' En) = 0 := by
      rw [hmap]
      refine Finset.sum_induction _ (fun ρ : Measure (PeriodSpace _) => ρ (e '' En) = 0)
        (fun a b ha hb => by simp [ha, hb]) (by simp) fun j _ => ?_
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine mul_eq_zero_of_right _ (nonpos_iff_eq_zero.1 ((Measure.restrict_le_self _).trans
        (le_of_eq ?_)))
      have hemb : MeasurableEmbedding (Subtype.val : complexifiedSubspace (V j) → PeriodSpace _) :=
        MeasurableEmbedding.subtypeVal (Submodule.isClosed_of_finiteDimensional
          (complexifiedSubspace (V j))).measurableSet
      rw [hemb.map_apply]
      exact hnull j
    have h4 : νc En = 0 := le_antisymm (h1.trans (h2.trans h3.le)) bot_le
    have hcm : Measurable (radialConeMap A) := (radialConeHomeomorph A).continuous.measurable
    have h5 : ((radialWeightMeasure m').prod μ) (J n ×ˢ T n) ≤ νc En := by
      refine (measure_mono (subset_preimage_image (radialConeMap A) _)).trans ?_
      exact Measure.le_map_apply hcm.aemeasurable _
    rw [h4, nonpos_iff_eq_zero, Measure.prod_prod, mul_eq_zero] at h5
    refine h5.resolve_left (radialWeight_pos hm1 (by positivity) ?_)
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hTT : μ (⋃ n, T n) = 0 := measure_iUnion_null hT0
  rw [I.G.lift_apply μ _ (hN'm.inter hOo.measurableSet)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hTT] with x hx
  have hemp : I.G.pr ⁻¹' {x} ∩ (N' ∩ O) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro q ⟨hq, hqN⟩
    obtain ⟨n, hn⟩ := hTcov q hqN
    exact hx (mem_iUnion.2 ⟨n, by rw [← show I.G.pr q = x from hq]; exact hn⟩)
  simp [hemp]

end Sat7
end Thm18
end RationalBilliards
