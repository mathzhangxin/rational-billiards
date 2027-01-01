/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Checks.SettingWithBalancedPart
import RationalBilliards.Checks.StatementsNotEmpty
import RationalBilliards.Statements.Sec05_Lemma58_Moment_Increments

/-!
# Check: a setting with `n ≥ 1` and a kernel `K` of positive dimension

`Checks/SettingWithBalancedPart.lean` has settings with `dim B ≥ 2` in `H(2)`, where `K = 0` is not
excluded.  Here:

* `exists_setting_r`: in every stratum whose marked points are its zeros there is a `Setting` with
  `2 g - 2 ≤ dim B` and `m - 1 ≤ dim K` (a dense orbit);
* **`inst_r`**: genus three, two zeros of order two: `n ≥ 1`, `dim K ≥ 1`, the affine measure `μ`
  satisfies the hypotheses of Theorem 1.10 and has a canonical flag.  So the statements on the
  relative directions (second row of Lemma 5.8, (5.7)) are not empty.

No theorem of the project depends on this file.  No axiom of its own.
-/

open MeasureTheory Set Filter Topology Dynamics Function Matrix
open scoped ENNReal NNReal MatrixGroups Real Manifold
namespace RationalBilliards
namespace KernelCheck
open Moduli Sat19 BalancedCheck

theorem r_ge {g m : ℕ} {κ : Fin m → ℕ} (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (P : StratumPt g κ) {μ : Measure (unitAreaLocus P.A)}
    (h1 : IsAffineInvariantMeasure (abelianPeriodDim g m) P.A μ)
    (h2 : ErgodicSMul SL(2, ℝ) (unitAreaLocus P.A) μ) (h3 : μ.support = univ)
    (C : Sat19Com.CovDat (Sat19Com.mkData P.𝔐) μ) : m ≤ C.mc.V₀.r + 1 := by
  have hH := Sat19St.star_flat C hg hκ h1 h2
  have hprob := h1.isProbabilityMeasure
  -- the dimension of the support is that of the stratum
  have hcu : radialConeMap P.A '' (univ ×ˢ μ.support) = univ := by
    have := P.str.periodManifold.isQuadraticConeScaling
    rw [h3, univ_prod_univ, image_univ, ← radialConeHomeomorph_def]
    exact (radialConeHomeomorph P.A).surjective.range_eq
  obtain ⟨x⟩ : Nonempty (unitAreaLocus P.A) := ⟨Sat19Com.prM C.p₀⟩
  obtain ⟨e, he, hxe, k, V, U, hk, hV, hU, hxU, hUe, heq⟩ := C.H.loc (x : P.X)
      (by rw [hcu]; trivial)
  rw [hcu, inter_univ] at heq
  obtain ⟨j, hj⟩ := top_of_open (e.isOpen_image_of_subset_source hU hUe) ⟨_, _, hxU, rfl⟩
    (by rw [heq]; exact inter_subset_right.trans' (by rw [← heq]) )
  have hn : C.n = abelianPeriodDim g m := by rw [← hV j, hj, finrank_top, Module.finrank_fin_fun]
  have hW : C.W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [C.hW, hn, Module.finrank_fin_fun])
  have hdV : C.L.dV = abelianPeriodDim g m := by
    have h : Function.Bijective C.L.inc := ⟨fun a b h => by rw [← C.L.linv_inc a, h, C.L.linv_inc],
      fun w => ⟨C.L.linv w, C.L.inc_linv w (by rw [hW]; trivial)⟩⟩
    have := (LinearEquiv.ofBijective C.L.inc h).finrank_eq
    rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at this
  have hNr : C.L.dV = C.L.N + C.L.r := by
    have := C.L.adapt.finrank_eq
    rwa [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at this
  -- `N ≤ 2 g`: the pairing only sees `2 g` coordinates
  have hm : 1 ≤ m := P.admissible.2.1
  have hN : C.L.N ≤ g + g := by
    let f : (Fin C.L.N → ℝ) →ₗ[ℝ] (Fin g → ℝ) × (Fin g → ℝ) :=
      ((LinearMap.funLeft ℝ ℝ (Sat19Com.iA hm)).prod (LinearMap.funLeft ℝ ℝ (Sat19Com.iB hm))) ∘ₗ
        C.L.inc ∘ₗ
        C.L.adapt.symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have hA : ∀ k, C.L.inc (C.L.adapt.symm (a, 0)) (Sat19Com.iA hm k) = 0 := fun k =>
        congrFun (congrArg Prod.fst ha) k
      have hB : ∀ k, C.L.inc (C.L.adapt.symm (a, 0)) (Sat19Com.iB hm k) = 0 := fun k =>
        congrFun (congrArg Prod.snd ha) k
      refine C.mc.nondeg (C.harm hH.ask) a ?_
      refine dotProduct_eq_zero _ fun b => ?_
      have h := C.L.om (C.L.adapt.symm (b, 0)) (C.L.adapt.symm (a, 0))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
      rw [dotProduct_comm]
      refine h.symm.trans ?_
      show ∑ k : Fin g, _ = _
      exact Finset.sum_eq_zero fun k _ => by
        beta_reduce
        rw [hA, hB]; ring
    have := LinearMap.finrank_le_finrank_of_injective hf
    rwa [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, ] at this
  have h5 : abelianPeriodDim g m = 2 * g + m - 1 := rfl
  change m ≤ C.L.r + 1
  omega

/-- a setting with `n ≥ 1` and `r = dim K ≥ m - 1` in every stratum with zeros only -/
theorem exists_setting_r {g m : ℕ} {κ : Fin m → ℕ} (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (P : StratumPt g κ) :
    ∃ S : Sat21.Setting g κ, S.P = P ∧ 2 * g - 2 ≤ S.dimB ∧ m ≤ S.I.G.V.r + 1 := by
  have hcov : P.𝔐.CoverFacts := SurfaceModel.CoverFacts.ofGeom P.cover.toCoverGeom
  obtain ⟨x, hx⟩ := exists_dense hg hκ P.𝔐 P.cover₁
  obtain ⟨μ, h1, h2, h3⟩ := EMM15.orbit_closure_affine hg hκ P.𝔐 x
  have hμ : Sec13.IsOrbitMeasure g κ x μ := ⟨h1, h2, h3⟩
  obtain ⟨C⟩ := Sat19Com.exists_covDat (K := Sat19Com.mkData P.𝔐) h1 x h3
  have hH := Sat19St.star_flat C hg hκ h1 h2
  refine ⟨⟨P, hg, hκ, x, μ, hμ, ⟨P.cover, C.geom hH.ask h1, C.properMod hH.ask h1⟩⟩, rfl, ?_, ?_⟩
  · have h4 := le_dim_absolute hg hκ P h1 h2 (h3.trans hx) C
    change 2 * g - 2 ≤ C.mc.V₀.N - 2
    omega
  · exact r_ge hg hκ P h1 h2 (h3.trans hx) C

/-- **genus three, two zeros of order two: `n ≥ 1` and `K ≠ 0`** -/
theorem inst_r : ∃ (κ : Fin 2 → ℕ) (S : Sat21.Setting 3 κ),
    (∀ i, κ i = 2) ∧ 0 < S.nB ∧ 1 ≤ S.I.G.V.r ∧ S.Initial S.μ ∧
    ∃ Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k,
      ∀ s : ℕ, S.I.IsCanonFlag S.FI (S.lawAt S.μ s) Fl := by
  obtain ⟨Z, P, -, hm, h2', ho⟩ := Chk.exists_equal 2 one_le_two
  obtain ⟨-, -, κ, hZ⟩ : ∃ (_ : True) (_ : True) (κ : Fin Z.m → ℕ), κ = Z.κ :=
      ⟨trivial, trivial, _, rfl⟩
  rw [← hZ] at P ho h2'
  clear hZ
  revert κ
  rw [hm]
  intro κ h2' ho P
  obtain ⟨S, -, h1, h2⟩ := exists_setting_r (g := 3) (by norm_num) ho.2 P
  exact ⟨κ, S, h2', Nat.div_pos (by omega) two_pos, by omega, S.initial_μ, S.initial_μ.exists_flag⟩
-- the relative statements in this setting
open Sat21 Sat21.Setting in
example {κ : Fin 2 → ℕ} (S : Sat21.Setting 3 κ) (hn : 0 < S.nB) (_ : 1 ≤ S.I.G.V.r)
    (hI : S.Initial S.μ)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k} (h0 : S.I.IsCanonFlag S.FI S.μ Fl) :=
  And.intro (lemma_5_8_second_row S hI h0 hn) (eq_5_7_relative S hI h0 hn)
end KernelCheck
end RationalBilliards
