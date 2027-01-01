/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Lyapunov.MarkedCoverSpectrum
import RationalBilliards.Hodge.StarReduction

/-!
# The Hodge star of `𝒱_a` is flat: [Fi16a, Theorem 1.3] on the marked cover

**`Sat19St.star_flat`**: for an ergodic affine measure in genus at least two, `𝒱_a` is invariant
under the Hodge star at every point of the marked cover (`CovDat.StarFlat`; the property used at
tex 801–804). Proof: the second variation of `log det` of the Hodge norm along the flow has
integral zero (`Hodge/SecondVariationZero.lean`); a defect of the invariance would give classes with
constant
Hodge norm (`Hodge/StarAlongFlow.lean`), so zero exponents (`Lyapunov/MarkedCoverSpectrum.lean`),
which the axiom [Fi17,
Corollary 1.3 (i)] excludes. `Sat19St.pos_image`: the image in `M` of a nonempty open set of the
marked cover has positive measure.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards

namespace Sat19Br

open Dynamics Moduli Thm18 Sat7 Sat15 Sat18Com Sat13

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **the image of a neighbourhood in the marked cover is not null** -/
theorem pos_image (G : MarkedCover (g := g) (κ := κ) μ)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (p : G.Mt) {O : Set G.Mt}
    (hO : O ∈ 𝓝 p) : μ (G.pr '' O) ≠ 0 := by
  have hP := hS.periodManifold
  have hA : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have hprob := hμ.isProbabilityMeasure
  have hsng := ae_sng G hμ
  obtain ⟨-, -, -, -, n, hn, -, hbr⟩ := hμ
  set Cone : Set X := radialConeMap A '' (univ ×ˢ μ.support) with hCone
  have hMC : ∀ x : unitAreaLocus A, x ∈ μ.support → (x : X) ∈ Cone := fun x hx =>
    ⟨(1, x), ⟨trivial, hx⟩, one_smul _ _⟩
  -- the branches lie in the row space at a point with one branch
  have hdim : n ≤ G.V₀.dV := by
    have hne : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
    obtain ⟨x, hx⟩ := hsng.exists
    obtain ⟨q, rfl⟩ := G.pr_surj x hx.1
    obtain ⟨e, he, hxe, k, W, U, c, μW, hk, hfr, hUo, hxU, hUe, hc, himg, hmap⟩ :=
      hbr _ (hMC _ hx.1)
    obtain ⟨ι, hι, hev, -⟩ := G.chart q e he hxe
    obtain ⟨-, U', hU'o, hxU', hU'e, h'⟩ := hx.tangent he hxe hι hev
    have h1 : e (G.pr q : X) ∈ ⋃ j, (complexifiedSubspace (W j) :
        Set (PeriodSpace (abelianPeriodDim g m))) := by
      have h2 : e (G.pr q : X) ∈ e '' (U ∩ Cone) := ⟨_, ⟨hxU, hMC _ hx.1⟩, rfl⟩
      rw [himg] at h2; exact h2.2
    obtain ⟨j, hj⟩ := mem_iUnion.1 h1
    have hO' : IsOpen (e '' (U ∩ U')) :=
      e.isOpen_image_of_subset_source (hUo.inter hU'o) fun z hz => hUe hz.1
    obtain ⟨-, h3⟩ := exists_le_of_nhds (complexifiedSubspace (W j))
      (fun _ : Unit => complexifiedSubspace (LinearMap.range ι)) hO' ⟨_, ⟨hxU, hxU'⟩, rfl⟩ hj (by
        rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩ hzV
        have h4 : e z ∈ e '' (U ∩ Cone) := by
          rw [himg]; exact ⟨⟨z, hz, rfl⟩, mem_iUnion.2 ⟨j, hzV⟩⟩
        obtain ⟨z₂, ⟨hz₂, hC⟩, hzz⟩ := h4
        have h5 : z₂ = z := e.injOn (hUe hz₂) (hUe hz) hzz
        rw [h5] at hC
        have h6 : e z ∈ e '' (U' ∩ Cone) := ⟨z, ⟨hz', hC⟩, rfl⟩
        rw [h'] at h6
        exact ⟨(), h6.2⟩)
    have h4 : W j ≤ LinearMap.range ι := fun v hv =>
      (h3 (show ((v, 0) : PeriodSpace (abelianPeriodDim g m)) ∈ complexifiedSubspace (W j) from
        ⟨hv, Submodule.zero_mem _⟩)).1
    have h5 := Submodule.finrank_mono h4
    rwa [hfr, LinearMap.finrank_range_of_inj hι, Module.finrank_fin_fun] at h5
  intro h0
  obtain ⟨e, he, hxe, k, W, U, c, μW, hk, hfr, hUo, hxU, hUe, hc, himg, hmap⟩ :=
    hbr _ (hMC _ (G.pr_mem p))
  obtain ⟨ι, hι, hev, -⟩ := G.chart p e he hxe
  have hsh := mem_sheet_near (κ := κ) G.pr_cont (area G) (locHom G) p he hxe hι hev hO
  obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.1 (Filter.inter_mem hsh (hUo.mem_nhds hxU))
  have hNe : N ⊆ e.source := fun z hz => hUe (hN hz).2
  have hxι : e (G.pr p : X) ∈ complexifiedSubspace (LinearMap.range ι) := by
    rw [hev.self_of_nhds]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hO' : IsOpen (e '' N) := e.isOpen_image_of_subset_source hNo hNe
  -- the row space at `p` is one of the branches
  obtain ⟨j, hj⟩ := exists_le_of_nhds (complexifiedSubspace (LinearMap.range ι))
    (fun j => complexifiedSubspace (W j)) hO' ⟨_, hxN, rfl⟩ hxι (by
      rintro _ ⟨z, hz, rfl⟩ hzV
      obtain ⟨r, q, -, hzq⟩ := (hN hz).1 hzV
      have h4 : e z ∈ e '' (U ∩ Cone) :=
        ⟨z, ⟨(hN hz).2, ⟨(r, G.pr q), ⟨trivial, G.pr_mem q⟩, hzq.symm⟩⟩, rfl⟩
      rw [himg] at h4
      exact mem_iUnion.1 h4.2)
  have hle : LinearMap.range ι ≤ W j := fun v hv =>
    (hj (show ((v, 0) : PeriodSpace (abelianPeriodDim g m)) ∈
      complexifiedSubspace (LinearMap.range ι) from ⟨hv, Submodule.zero_mem _⟩)).1
  have hEq : LinearMap.range ι = W j := Submodule.eq_of_le_of_finrank_le hle (by
    rw [hfr, LinearMap.finrank_range_of_inj hι, Module.finrank_fin_fun]; exact hdim)
  let QC : Set (PeriodSpace (abelianPeriodDim g m)) := complexifiedSubspace (LinearMap.range ι)
  have hQc : IsClosed QC := Submodule.isClosed_of_finiteDimensional _
  let F : Set X := {z | z ∈ N ∧ e z ∈ QC}
  have hFm : MeasurableSet F := by
    have h1 : IsOpen (e.source ∩ e ⁻¹' QCᶜ) := e.isOpen_inter_preimage hQc.isOpen_compl
    have h2 : F = N \ (e.source ∩ e ⁻¹' QCᶜ) := by
      ext z
      constructor
      · rintro ⟨h, h'⟩; exact ⟨h, fun h'' => h''.2 h'⟩
      · rintro ⟨h, h'⟩; exact ⟨h, by_contra fun h'' => h' ⟨hNe h, h''⟩⟩
    rw [h2]; exact hNo.measurableSet.diff h1.measurableSet
  have hF0 : homogeneousConeMeasure A n μ F = 0 := by
    have hcm : Continuous (radialConeMap A) := (radialConeHomeomorph A).continuous
    rw [homogeneousConeMeasure, Measure.map_apply hcm.measurable hFm]
    refine measure_mono_null (t := univ ×ˢ (G.pr '' O)) ?_ ?_
    · rintro ⟨r, x⟩ hx
      have hx' : radialConeMap A (r, x) ∈ F := hx
      obtain ⟨r', q, hq, hzq⟩ := (hN hx'.1).1 hx'.2
      have h3 : radialConeHomeomorph A (r, x) = radialConeHomeomorph A (r', G.pr q) := hzq
      have h4 := (radialConeHomeomorph A).injective h3
      exact ⟨trivial, ⟨q, hq, (congrArg Prod.snd h4).symm⟩⟩
    · rw [Measure.prod_prod, h0, mul_zero]
  rw [cone_null_iff hUo hUe (fun j => (hc j).1) hmap hFm fun z hz => (hN hz.1).2] at hF0
  have hh := (hc j).2.2
  have h1 : IsOpen (Subtype.val ⁻¹' (e '' N) : Set (complexifiedSubspace (W j))) :=
    hO'.preimage continuous_subtypeVal
  have h2 : (Subtype.val ⁻¹' (e '' N) : Set (complexifiedSubspace (W j))).Nonempty :=
    ⟨⟨e (G.pr p : X), by rw [← hEq]; exact hxι⟩, ⟨_, hxN, rfl⟩⟩
  refine (h1.measure_pos (μW j) h2).ne' (measure_mono_null ?_ (hF0 j))
  rintro ⟨v, hv⟩ ⟨z, hz, hzv⟩
  refine ⟨z, ⟨hz, ?_⟩, hzv⟩
  have h3 : v ∈ complexifiedSubspace (W j) := hv
  rw [← hEq] at h3
  rw [hzv]; exact h3

end Sat19Br

namespace Sat19St

open Dynamics Moduli Thm18 Sat11Top Sec13 Sat13 Cx TauCeti.RiemannSurface Sat19Com Sat17

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

variable {μ : Measure (unitAreaLocus A)} (C : CovDat (mkData 𝔐) μ)

/-- a property of almost every point holds at almost every time of almost every orbit -/
lemma ae_time (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    {Q : unitAreaLocus A → Prop} (h : ∀ᵐ x ∂μ, Q x) :
    ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, Q (SL2.aSL t • x) := by
  have hprob := hμ.isProbabilityMeasure
  have hc : Continuous fun z : unitAreaLocus A × ℝ => SL2.aSL z.2 • z.1 :=
    (SL2.continuous_aSL.comp continuous_snd).smul continuous_fst
  have hq : QuasiMeasurePreserving (fun z : unitAreaLocus A × ℝ => SL2.aSL z.2 • z.1)
      (μ.prod volume) μ :=
    QuasiMeasurePreserving.prod_of_left hc.measurable.aemeasurable (Eventually.of_forall fun t =>
      (⟨(continuous_const_smul (SL2.aSL t)).measurable,
        hinvR_of_affine (g := g) (κ := κ) μ hμ _⟩ : MeasurePreserving (fun x => SL2.aSL t • x) μ μ)
          |>.quasiMeasurePreserving)
  exact Measure.ae_ae_of_ae_prod (hq.ae h)

/-- the star at `p` keeps `𝒱_a`, up to coboundaries -/
def Str (p : C.mc.Mt) : Prop :=
  ∀ a, st C (Va C a) p ∈ LinearMap.range (Va C) ⊔ LinearMap.range C.kap

lemma str_closed : IsClosed {p | Str C p} := by
  have : {p | Str C p} = ⋂ a, st C (Va C a) ⁻¹'
      ((LinearMap.range (Va C) ⊔ LinearMap.range C.kap : Submodule ℝ (Wd g m)) :
        Set (Wd g m)) := by ext p; simp [Str]
  rw [this]
  exact isClosed_iInter fun a =>
    (Submodule.isClosed_of_finiteDimensional _).preimage (st_cont C (Va C a))

/-- **the star keeps `𝒱_a` over almost every point** -/
theorem ae_str (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) :
    ∀ᵐ x ∂μ, ∀ p, C.mc.pr p = x → Str C p := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_sg C.mc
  filter_upwards [Sat19Br.ae_sng C.mc hμ, no_const C hg hκ hμ herg hσ hσ',
    ae_time (g := g) (κ := κ) hμ (ae_flat C hμ)] with x hx h1 h2 p hp a
  obtain ⟨γ, hγ⟩ := hx.fib (hσ' x hx.1) hp
  have h3 : ∀ᵐ t : ℝ, Flt C (SL2.aSL t • p) := h2.mono fun t ht => ht _ (by
    rw [C.mc.pr_smul, hp])
  obtain ⟨b, hb⟩ := star_at C h3 (fun a ha => by
    have hd : a = rA C γ (rA C γ⁻¹ a) := by
      rw [rA_mul, mul_inv_cancel]
      show a = C.mc.V₀.absP (C.mc.ρ 1 (C.mc.V₀.vec a 0))
      rw [map_one]; exact (C.mc.V₀.absP_vec a 0).symm
    have h4 : rA C γ⁻¹ a = 0 := h1 _ fun t => by
      have h5 := ha t
      rw [hd, ← hγ, ← C.mc.deck_comm] at h5
      have h6 := Va_deck C γ (SL2.aSL t • σ x) (rA C γ⁻¹ a)
      have h7 := Va_deck C γ (σ x) (rA C γ⁻¹ a)
      rw [h6, h7] at h5; exact h5
    rw [hd, h4, map_zero]) a
  have h4 : FL C p (st C (Va C a) p + Va C b) = 0 := by
    rw [map_add, FL_st, ← hb, neg_smul, neg_add_cancel]
  obtain ⟨f, hf⟩ := (FL_ker C p _).1 h4
  rw [eq_sub_of_add_eq hf]
  exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨f, rfl⟩) (Submodule.mem_sup_left ⟨b, rfl⟩)

/-- **the star keeps `𝒱_a` at every point of the marked cover** -/
theorem str (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (p : C.mc.Mt) : Str C p := by
  by_contra hp
  refine Sat19Br.pos_image C.mc hμ p ((str_closed C).isOpen_compl.mem_nhds hp) ?_
  refine measure_mono_null ?_ (ae_iff.1 (ae_str C hg hκ hμ herg))
  rintro _ ⟨q, hq, rfl⟩ h
  exact hq (h q rfl)

/-- the class of the imaginary part of a holomorphic form with the class of the real part in `𝒱_a`
-/
theorem im_class {p : C.mc.Mt} (hs : Str C p) {ϑ : OneForm (Cx (al C p))}
    (hϑ : ∀ x, ϑ.HolomorphicAt x) {a : Fin C.mc.V₀.N → ℝ} {f : Fin m → ℝ}
    (hf : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
      C.ev p γ (Va C a + C.kap f) = (formPeriod (al C p) ϑ γ).re) :
    ∃ b f', ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
      C.ev p γ (Va C b + C.kap f') = (formPeriod (al C p) ϑ γ).im := by
  have hr : IsRep C p (Va C a) ϑ := ⟨hϑ, f, hf⟩
  have hη : ∀ x, ((-Complex.I) • ϑ : OneForm (Cx (al C p))).HolomorphicAt x :=
    fun x => (hϑ x).const_smul _
  obtain ⟨u, _, hu⟩ := ex_class C p hη
  have hu1 : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
      C.ev p γ u = (formPeriod (al C p) ϑ γ).im := fun i j γ hγ => by
    rw [(hu i j γ hγ).1]
    have e : formPeriod (al C p) ((-Complex.I) • ϑ) γ = _ := fp_smul (-Complex.I) ϑ γ
    rw [e]; simp
  have hr' : IsRep C p u ((-Complex.I) • ϑ) := ⟨hη, 0, fun i j γ hγ => by
    rw [map_zero, add_zero]; exact (hu i j γ hγ).1⟩
  have h1 : FL C p (u - st C (Va C a) p) = 0 := by
    rw [map_sub, FL_st, FL_eq C hr, FL_eq C hr', FF1_smul (nu_spec C p) _ hϑ hη, sub_self]
  obtain ⟨f₁, hf₁⟩ := (FL_ker C p _).1 h1
  obtain ⟨_, ⟨b, rfl⟩, _, ⟨f₂, rfl⟩, h2⟩ := Submodule.mem_sup.1 (hs a)
  refine ⟨b, f₁ + f₂, fun i j γ hγ => ?_⟩
  rw [← hu1 i j γ hγ]
  have h3 : u = Va C b + C.kap (f₁ + f₂) := by
    rw [map_add, ← hf₁, ← h2]; abel
  rw [← h3]

/-- **[Fi16a, Theorem 1.3] on the constructed marked cover** (tex 801–804): the image of `𝒱_a`
under the Hodge star is flat -/
theorem star_flat (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) : C.StarFlat := by
  refine C.starFlat_of_inv fun p a ϑ hϑ hcl => ?_
  obtain ⟨f, hf⟩ := hcl
  obtain ⟨b, f', h⟩ := im_class C (str C hg hκ hμ herg p) (ϑ := ϑ) hϑ (a := a) (f := f)
    fun i j γ hγ => (hf i j γ hγ).symm
  exact ⟨b, f', fun i j γ hγ => (h i j γ hγ).symm⟩

end Sat19St
end RationalBilliards
