/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.Identifications
import RationalBilliards.MarkedCover.DeckGroups
import RationalBilliards.MarkedCover.DeckMapsAffine

/-!
# Isomorphisms between near surfaces are linear in the period charts

Paper, tex 752–756, 985–990.  `Ψ` is a continuous map of a stratum near a point `x` such that
`z`
and `Ψ z` are the same surface.  Then `Ψ` is linear in period charts near `x` (`iso_linear`): the
coordinates of `Ψ z` are the periods along the images of the paths of the chart under an isomorphism
(`Sec13.twist`), so they are one of finitely many linear functions of the coordinates of `z`
(`Sec13.finite_twist`), and by continuity it is the same one near `x`, as proper complex subspaces
do
not separate a ball (`Sec13.ball_subset_of_clopen`).

`CoverGeom₁.toCoverGeom₀`.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups Matrix

namespace RationalBilliards
namespace Sat19Com

open Sec13 Sat11Top Sat12Com Cx Sat13 Moduli

set_option linter.unusedSectionVars false

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- finitely many matrices describe the isomorphisms of two structures -/
lemma finite_iso (a b : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ) {d N : ℕ} {θ : Fin d → FF 𝔐.S₀}
    (hθ : ∀ i, θ i ∈ VF 𝔐.p₀) {γ : Fin N → ℝ → 𝔐.S₀} (hγ : ∀ j, Adm 𝔐.p₀ (γ j)) :
    {M : Fin N → Fin d → ℂ | ∃ f : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo b a 1 f ∧
      M = fun j i => fP (θ i) fun t => f (γ j t)}.Finite := by
  by_cases h : ∃ f₀ : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo b a 1 f₀
  · obtain ⟨f₀, hf₀⟩ := h
    refine (finite_twist b (η := fun i => pul f₀ (θ i)) (fun i => pul_mem hf₀ (hθ i)) hγ).subset ?_
    rintro M ⟨f, hf, rfl⟩
    refine ⟨f.trans f₀.symm, aff_trans hf (aff_symm hf₀), ?_⟩
    funext j i
    have hc := (Adm.comp (hγ j) (aff_trans hf (aff_symm hf₀))).1
    rw [fP_pul (aff_c1 hf₀).1 hc]
    congr 1
    exact funext fun t => (f₀.apply_symm_apply _).symm
  · refine Set.finite_empty.subset ?_
    rintro M ⟨f, hf, -⟩
    exact (h ⟨f, hf⟩).elim

/-- the periods of a structure along an admissible path in the basis of a chart -/
lemma period_adm {x : X} {C : PCh 𝔐 x} {θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀}
    (hθ : Dual C θ) (q : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ) {δ : ℝ → 𝔐.S₀} (hδ : Adm 𝔐.p₀ δ) :
    q.pathPeriod δ = ∑ k, q.pathPeriod (C.γ k) * fP (θ k) δ := by
  obtain ⟨ξ, hξ, hP⟩ := exists_cut 𝔐.spec.1 (isCl_cv q)
  have h1 : fP ξ δ = fP (lin θ fun k => fP ξ (C.γ k)) δ :=
    dep_eq C hξ (lin_mem hθ.mem _) (fun j => by
      rw [fP_lin (fun k => (hθ.mem k).1) _ (C.adm j).1]; simp [hθ.dual]) hδ
  rw [← fP_cv, ← hP δ hδ, h1, fP_lin (fun k => (hθ.mem k).1) _ hδ.1]
  exact Finset.sum_congr rfl fun k _ => by rw [hP _ (C.adm k), fP_cv]

/-- **a continuous map that preserves the surface is linear in period charts** -/
theorem iso_linear {x : X} (C : PCh 𝔐 x) {Ψ : X → X} (C' : PCh 𝔐 (Ψ x))
    (hc : ∀ᶠ z in 𝓝 x, ContinuousAt Ψ z)
    (hiso : ∀ᶠ z in 𝓝 x, (𝔐.α (Ψ z)).IsMarkedDiffeoEquiv (𝔐.α z)) :
    ∃ T : (Fin (abelianPeriodDim g m) → ℝ) ≃ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ),
      ∀ᶠ z in 𝓝 x, C'.e (Ψ z) = (T (C.e z).1, T (C.e z).2) := by
  classical
  obtain ⟨θ, hθ⟩ := exists_dual' C
  set 𝒩 := {M : Fin (abelianPeriodDim g m) → Fin (abelianPeriodDim g m) → ℂ |
    ∃ f : 𝔐.S₀ ≃ₜ 𝔐.S₀, IsAffineHomeo (C'.β (Ψ x)) (C.β x) 1 f ∧
      M = fun j i => fP (θ i) fun t => f (C'.γ j t)} with h𝒩
  have hfin : 𝒩.Finite := finite_iso (C.β x) (C'.β (Ψ x)) hθ.mem C'.adm
  obtain ⟨ε, B, hB⟩ := exists_linFam 𝔐.spec.1 (C.β x) hθ.mem
  have hZ : Tendsto C.Z (𝓝 0) (𝓝 x) := by
    have := C.Z_near.self_of_nhds.1.tendsto
    rwa [C.Z_zero] at this
  have hs0 : ∀ {r : ℝ}, 0 < r → ∀ᶠ v in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), ‖v‖ < r :=
    fun hr => by
      filter_upwards [ball_mem_nhds (0 : Fin (abelianPeriodDim g m) → ℂ) hr] with v hv
      exact mem_ball_zero_iff.1 hv
  -- every near point has one of the matrices
  have hone : ∀ᶠ v in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), ∃ M ∈ 𝒩,
      C'.E (Ψ (C.Z v)) = C'.E (Ψ x) + mL M v := by
    by_contra hcon
    have h1 := (not_eventually.1 hcon).and_eventually ((rep_dual C hθ.mem hθ.dual hB).and
      ((hZ.eventually hiso).and (hs0 hB.pos)))
    obtain ⟨v, hv, hP⟩ := exists_seq_forall_of_frequently h1
    have hx : Tendsto (fun n => Ψ (C.Z (v n))) atTop (𝓝 (Ψ x)) :=
      hc.self_of_nhds.tendsto.comp (hZ.comp hv)
    obtain ⟨n, f, hf, hmem, hper⟩ := (twist C' C'.mem hx
      (hB.conv_zero (fun n => (hP n).2.2.2) hv)
      (Eventually.of_forall fun n => (hP n).2.2.1.trans (hP n).2.1).frequently).exists
    refine (hP n).1 ⟨_, ⟨f, hf, rfl⟩, funext fun j => ?_⟩
    rw [hper j, hB.period (hP n).2.2.2 ((C'.adm j).comp hf).1, period_aff hf (C'.adm j).1,
      Pi.add_apply, C'.E_eq C'.mem]
    rfl
  -- a ball on which all is defined
  have hgood : ∀ᶠ v in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ),
      (∃ M ∈ 𝒩, C'.E (Ψ (C.Z v)) = C'.E (Ψ x) + mL M v) ∧
        ContinuousAt (fun v => C'.E (Ψ (C.Z v))) v := by
    have h1 : ∀ᶠ z in 𝓝 x, Ψ z ∈ C'.U := hc.self_of_nhds.eventually (C'.isOpen.mem_nhds C'.mem)
    filter_upwards [hone, C.Z_near, hZ.eventually hc, hZ.eventually h1] with v a1 a2 a3 a4
    exact ⟨a1, ContinuousAt.comp (g := C'.E) (C'.E_cont a4)
      (ContinuousAt.comp (g := Ψ) a3 a2.1)⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  -- a generic point
  set 𝓛₀ := ((fun p : (_ × _) => mL p.1 - mL p.2) '' (𝒩 ×ˢ 𝒩)) \ {0} with h𝓛₀
  have hf₀ : 𝓛₀.Finite := ((hfin.prod hfin).image _).subset sdiff_subset
  obtain ⟨u, hu⟩ := exists_generic hf₀ fun L hL => hL.2
  obtain ⟨v₁, hv₁, hg₁⟩ : ∃ v₁ ∈ ball (0 : Fin (abelianPeriodDim g m) → ℂ) r,
      ∀ L ∈ 𝓛₀, L v₁ ≠ 0 := by
    have h1 : Tendsto (fun s : ℝ => (s : ℂ) • u) (𝓝 0) (𝓝 0) := by
      have h2 : Continuous fun s : ℝ => (s : ℂ) • u := by fun_prop
      have h3 := h2.tendsto 0
      rwa [Complex.ofReal_zero, zero_smul] at h3
    obtain ⟨s, hs, hs0⟩ := (((h1.eventually (ball_mem_nhds _ hr)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
    refine ⟨_, hs, fun L hL => ?_⟩
    rw [map_smul]
    exact smul_ne_zero (Complex.ofReal_ne_zero.2 hs0) (hu L hL)
  obtain ⟨M₁, hM₁, hE₁⟩ := (hball v₁ hv₁).1
  set 𝓛 := ((fun M => mL M - mL M₁) '' 𝒩) \ {0} with h𝓛
  have hsub : 𝓛 ⊆ 𝓛₀ := by
    rintro _ ⟨⟨M, hM, rfl⟩, h0⟩
    exact ⟨⟨(M, M₁), ⟨hM, hM₁⟩, rfl⟩, h0⟩
  have hall := ball_subset_of_clopen (hf₀.subset hsub) (fun L hL => hL.2) (r := r)
    (G := {v | C'.E (Ψ (C.Z v)) = C'.E (Ψ x) + mL M₁ v}) (fun v hv hfr => by
      have h1 := (hball v hv).2.sub ((continuous_const (y := C'.E (Ψ x))).add
        (mL_cont M₁)).continuousAt
      have h2 : ∃ᶠ w in 𝓝 v, (fun v => C'.E (Ψ (C.Z v)) - (C'.E (Ψ x) + mL M₁ v)) w ∈
          ({0} : Set (Fin (abelianPeriodDim g m) → ℂ)) := hfr.mono fun w hw => sub_eq_zero.2 hw
      have h3 := isClosed_singleton.mem_of_frequently_of_tendsto h2 h1.tendsto
      exact sub_eq_zero.1 h3) (fun v hv hvG hvL => by
      have h1 : ∀ M ∈ 𝒩, mL M ≠ mL M₁ → ∀ᶠ w in 𝓝 v,
          C'.E (Ψ (C.Z w)) ≠ C'.E (Ψ x) + mL M w := fun M hM hne => by
        have h2 : C'.E (Ψ (C.Z v)) ≠ C'.E (Ψ x) + mL M v := fun h3 => by
          have h4 : mL M₁ v = mL M v := add_left_cancel ((show _ = _ from hvG).symm.trans h3)
          refine hvL (mL M - mL M₁) ⟨⟨M, hM, rfl⟩, fun h => hne (sub_eq_zero.1 h)⟩ ?_
          rw [LinearMap.sub_apply, h4, sub_self]
        have h5 := (hball v hv).2.sub ((continuous_const (y := C'.E (Ψ x))).add
          (mL_cont M)).continuousAt
        exact (h5.eventually_ne (sub_ne_zero.2 h2)).mono fun w hw => sub_ne_zero.1 hw
      have h2 : ∀ᶠ w in 𝓝 v, ∀ M ∈ 𝒩, mL M ≠ mL M₁ → C'.E (Ψ (C.Z w)) ≠ C'.E (Ψ x) + mL M w :=
        (Filter.eventually_all_finite hfin).2 fun M hM => by
          by_cases hne : mL M = mL M₁
          · exact Eventually.of_forall fun _ h => absurd hne h
          · exact (h1 M hM hne).mono fun _ h _ => h
      filter_upwards [h2, isOpen_ball.mem_nhds hv] with w h3 h4
      obtain ⟨M, hM, hE⟩ := (hball w h4).1
      by_cases hne : mL M = mL M₁
      · show _ = _
        rw [hE, hne]
      · exact absurd hE (h3 M hM hne)) hv₁ hE₁ fun L hL => hg₁ L (hsub hL)
  obtain ⟨f, hf, rfl⟩ := hM₁
  set M := fun (j i : Fin (abelianPeriodDim g m)) => fP (θ i) fun t => f (C'.γ j t) with hM
  have hre : ∀ j i, M j i = ((M j i).re : ℂ) := fun j i => hθ.im i _
  -- the centre
  have hcen : C'.E (Ψ x) = mL M (C.E x) := funext fun j => by
    have h1 := period_adm hθ (C.β x) ((C'.adm j).comp hf)
    rw [period_aff hf (C'.adm j).1] at h1
    rw [C'.E_eq C'.mem, h1]
    exact Finset.sum_congr rfl fun k _ => by rw [C.E_eq C.mem]
  -- the real map
  let L : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) :=
    Matrix.mulVecLin (Matrix.of fun j i => (M j i).re)
  have hL : ∀ u j, L u j = ∑ i, (M j i).re * u i := fun u j => rfl
  have hLc : ∀ u : Fin (abelianPeriodDim g m) → ℝ, ∀ j,
      mL M (fun i => (u i : ℂ)) j = ((L u j : ℝ) : ℂ) := fun u j => by
    show ∑ i, (u i : ℂ) * M j i = _
    rw [hL, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hre j i, Complex.ofReal_mul, mul_comm]; rfl
  have hinj : Function.Injective L := (injective_iff_map_eq_zero _).2 fun u hu => by
    have hξ := lin_mem hθ.mem fun i => (u i : ℂ)
    have h1 : ∀ δ, Adm 𝔐.p₀ δ → fP (pul f (lin θ fun i => (u i : ℂ))) δ = 0 := fun δ hδ =>
      dep C' (pul_mem hf hξ) (fun j => by
        rw [fP_pul (aff_c1 hf).1 (C'.adm j).1,
          fP_lin (fun i => (hθ.mem i).1) _ ((C'.adm j).comp hf).1]
        have h2 := hLc u j
        rw [hu] at h2
        exact h2.trans (by simp)) hδ
    funext j
    have h2 := h1 _ ((C.adm j).comp (aff_symm hf))
    rw [fP_pul (aff_c1 hf).1 ((C.adm j).comp (aff_symm hf)).1] at h2
    simp only [Homeomorph.apply_symm_apply] at h2
    have h3 := fP_lin (fun i => (hθ.mem i).1) (fun i => (u i : ℂ)) (C.adm j).1
    rw [show (fun t => C.γ j t) = C.γ j from rfl] at h2
    rw [h2] at h3
    simp only [hθ.dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h3
    exact_mod_cast h3.symm
  refine ⟨LinearEquiv.ofInjectiveEndo L hinj, ?_⟩
  have hEx : Tendsto (fun z => C.E z - C.E x) (𝓝 x) (𝓝 0) := by
    have := (C.E_cont C.mem).tendsto.sub_const (C.E x)
    rwa [sub_self] at this
  filter_upwards [C.Z_E, hEx.eventually (ball_mem_nhds _ hr)] with z h1 h2
  have h3 : C'.E (Ψ (C.Z (C.E z - C.E x))) = C'.E (Ψ x) + mL M (C.E z - C.E x) := hall h2
  rw [h1, hcen, ← map_add, add_sub_cancel] at h3
  refine (pcH _).injective (h3.trans (funext fun j => ?_))
  have h4 : C.E z = (fun i => (((C.e z).1 i : ℝ) : ℂ)) +
      Complex.I • fun i => (((C.e z).2 i : ℝ) : ℂ) := funext fun i => by
    show (((C.e z).1 i : ℝ) : ℂ) + (((C.e z).2 i : ℝ) : ℂ) * Complex.I = _
    simp [mul_comm]
  rw [h4, map_add, map_smul, Pi.add_apply, Pi.smul_apply, hLc, hLc, smul_eq_mul, mul_comm]
  rfl

/-- scaling by a positive number, as an affine homeomorphism -/
lemma exists_scale (r : {r : ℝ // 0 < r}) (x : X) : ∃ f : 𝔐.S₀ ≃ₜ 𝔐.S₀,
    IsAffineHomeo (𝔐.α x) (𝔐.α (r • x)) ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) f := by
  obtain ⟨β, h1, h2⟩ := 𝔐.spec.2.2.2.1 r x
  obtain ⟨f, hf⟩ := IsAffineHomeo.of_markedDiffeo h2.symm
  have h3 := (IsAffineHomeo.of_isLinearlyDeformedBy h1).trans hf
  rw [Matrix.one_mul] at h3
  exact ⟨_, h3⟩

/-- scaling descends to isomorphism classes -/
lemma equiv_scale {x y : X} (h : 𝔐.Equiv x y) (r : {r : ℝ // 0 < r}) :
    𝔐.Equiv (r • x) (r • y) := by
  obtain ⟨fx, hx⟩ := exists_scale (𝔐 := 𝔐) r x
  obtain ⟨fy, hy⟩ := exists_scale (𝔐 := 𝔐) r y
  obtain ⟨f, hf⟩ := IsAffineHomeo.of_markedDiffeo h
  have hB : IsUnit ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ r.2.ne').isUnit
  have h1 := ((hx.symm hB).trans hf).trans hy
  rw [Matrix.one_mul, Matrix.mul_nonsing_inv _ hB] at h1
  exact h1.isMarkedDiffeoEquiv

/-- **A map of the unit area locus that preserves the surface is linear in period charts**, after
extension to the cone by scaling: the field `deck_linear` of `Sat15.CoverGeom₀` -/
theorem deck_linear (φ : unitAreaLocus A ≃ₜ unitAreaLocus A)
    (hφ : ∀ x, 𝔐.Equiv ((φ x : unitAreaLocus A) : X) (x : X)) (r : {r : ℝ // 0 < r})
    (x : unitAreaLocus A) {e e' : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X)
    (he' : e' ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) (hx : r • (x : X) ∈ e.source)
    (hx' : r • ((φ x : unitAreaLocus A) : X) ∈ e'.source) :
    ∃ T : (Fin (abelianPeriodDim g m) → ℝ) ≃ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ),
      ∀ᶠ q : {r : ℝ // 0 < r} × unitAreaLocus A in 𝓝 (r, x),
        e' (q.1 • ((φ q.2 : unitAreaLocus A) : X)) =
          (T (e (q.1 • (q.2 : X))).1, T (e (q.1 • (q.2 : X))).2) := by
  have := hS.periodManifold.isQuadraticConeScaling
  set Ψ := Sat18Com.coneExt A φ with hΨ
  have hΨs : ∀ (r : {r : ℝ // 0 < r}) (x : unitAreaLocus A), Ψ (r • (x : X)) = r • (φ x : X) :=
    fun r x => Sat18Com.coneExt_smul φ r x
  obtain ⟨C, hC⟩ := exists_pCh 𝔐 he hx
  obtain ⟨C', hC'⟩ := exists_pCh 𝔐 he' (x₀ := Ψ (r • (x : X))) (by rw [hΨs]; exact hx')
  obtain ⟨T, hT⟩ := iso_linear C C' (Eventually.of_forall fun z => Ψ.continuous.continuousAt)
    (Eventually.of_forall fun z => by
      obtain ⟨⟨s, w⟩, rfl⟩ := (radialConeHomeomorph A).surjective z
      show 𝔐.Equiv (Ψ (s • (w : X))) (s • (w : X))
      rw [hΨs]
      exact equiv_scale (hφ w) s)
  refine ⟨T, ?_⟩
  have h1 : Tendsto (radialConeHomeomorph A) (𝓝 (r, x)) (𝓝 (r • (x : X))) :=
    (radialConeHomeomorph A).continuous.tendsto (r, x)
  filter_upwards [h1.eventually hT] with q hq
  rw [hC, hC'] at hq
  have h2 : e' (Ψ (q.1 • (q.2 : X))) = _ := hq
  rw [← hΨs, h2]
  rfl

/-- **The level cover is a finite normal cover with labelled zeros** (tex 752–756, 985–990):
`Sat15.CoverGeom₀` without the field `deck_linear`, which is proved.  What is asked: a finite group
of homeomorphisms of the unit area locus whose orbits are the isomorphism classes of surfaces -/
structure CoverGeom₁ (𝔐 : SurfaceModel g κ A) where
  /-- (D) the deck group, finite ("a finite manifold cover of `M`", tex 752–753) -/
  Γ : Type
  [instGroup : Group Γ]
  [instFintype : Fintype Γ]
  [instAction : MulAction Γ (unitAreaLocus A)]
  /-- (D) deck transformations are homeomorphisms -/
  continuous_deck : ∀ γ : Γ, Continuous fun x : unitAreaLocus A => γ • x
  /-- (G) the cover is normal (tex 753, 985): two points are the same surface if and only if they
  differ by a deck transformation -/
  equiv_iff : ∀ x y : unitAreaLocus A, 𝔐.Equiv (x : X) (y : X) ↔ ∃ γ : Γ, γ • x = y

attribute [instance] CoverGeom₁.instGroup CoverGeom₁.instFintype CoverGeom₁.instAction

/-- the level cover of `Sat15` -/
def CoverGeom₁.toCoverGeom₀ (G : CoverGeom₁ 𝔐) : Sat15.CoverGeom₀ 𝔐 where
  Γ := G.Γ
  continuous_deck := G.continuous_deck
  equiv_iff := G.equiv_iff
  deck_linear γ r x e he e' he' hx hx' := by
    let φ : unitAreaLocus A ≃ₜ unitAreaLocus A :=
      { toFun := fun x => γ • x
        invFun := fun x => γ⁻¹ • x
        left_inv := fun x => inv_smul_smul γ x
        right_inv := fun x => smul_inv_smul γ x
        continuous_toFun := G.continuous_deck γ
        continuous_invFun := G.continuous_deck γ⁻¹ }
    exact deck_linear φ (fun x => ((G.equiv_iff _ _).2 ⟨γ, rfl⟩).symm) r x he he' hx hx'

end Sat19Com
end RationalBilliards
