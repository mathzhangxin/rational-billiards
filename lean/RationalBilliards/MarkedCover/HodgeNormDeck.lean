/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.HodgeDeterminant
import RationalBilliards.MarkedCover.SingleBranch

/-!
# The Hodge norm and the deck group

* `FL_iso`, `FL_deck`: a deck transformation is an isometry of the Hodge norms (tex 782, 986);
* `ph_deck`: the logarithm of the determinant of the Hodge norm on `𝒱_a` changes by a constant;
* `sg`: a Borel section of the marked cover over `M`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat19St

open Dynamics Moduli Thm18 Sat11Top Sec13 Sat13 Cx TauCeti.RiemannSurface Sat19Com Sat17

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

variable {μ : Measure (unitAreaLocus A)} (C : CovDat (mkData 𝔐) μ)

/-- one inequality of `FL_iso` -/
lemma FL_iso_le {p p' : C.mc.Mt} {w w' : Wd g m} (hpr : C.mc.pr p' = C.mc.pr p)
    (hev : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → C.ev p' γ w' = C.ev p γ w) :
    ‖FL C p' w'‖ ^ 2 ≤ ‖FL C p w‖ ^ 2 := by
  have hφ : IsAffineHomeo (al C p') (al C p) (1 : SL(2, ℝ)).val (Homeomorph.refl _) := by
    unfold al; rw [hpr]; exact IsAffineHomeo.refl _
  obtain ⟨ϑ, h1⟩ := ex_rep C p w
  obtain ⟨ϑ', h2⟩ := ex_rep C p' w'
  obtain ⟨h3, h4⟩ := FF1_norm (nu_spec C p') h2.1
  obtain ⟨i⟩ := nonempty_fin (hS := hS)
  have h5 := dirichlet_ex hφ h1.1 h2.1 i (fun γ hγ => ?_) (nu_spec C p) h3 0
    (Submodule.zero_mem _)
  · rw [FL_eq C h1, FL_eq C h2, h4]
    refine h5.trans (le_of_eq ?_)
    rw [add_zero, ← (int_sq (FF1 (nu_spec C p) h1.1)).2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    have h6 : tw (1 : SL(2, ℝ)).val = fun z => z := by
      funext z
      have := tw_rSL 0 z
      have h7 : ((SL2.rSL 0)⁻¹ : SL(2, ℝ)) = 1 := by
        rw [inv_eq_one]
        refine Subtype.ext ?_
        ext i j; fin_cases i <;> fin_cases j <;> simp [SL2.rSL, SL2.r]
      rw [h7] at this
      rw [this]; simp
    rw [h6]
  · have e1 := h1.closed C hγ
    have e2 := h2.closed C hγ
    rw [hev i i γ hγ] at e2
    exact sub_eq_zero.2 (e1.symm.trans e2)

/-- two marked points over one surface: the Hodge norms agree on equal classes -/
theorem FL_iso {p p' : C.mc.Mt} {w w' : Wd g m} (hpr : C.mc.pr p' = C.mc.pr p)
    (hev : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → C.ev p' γ w' = C.ev p γ w) :
    ‖FL C p' w'‖ = ‖FL C p w‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (le_antisymm (FL_iso_le C hpr hev)
    (FL_iso_le C hpr.symm fun i j γ hγ => (hev i j γ hγ).symm))

/-- the deck matrix on `H¹(S, Σ; ℝ)` -/
noncomputable def gD (γ : C.mc.Γ) : Wd g m →ₗ[ℝ] Wd g m := (gl _ γ.1).toLinearMap

theorem FL_deck (γ : C.mc.Γ) (p : C.mc.Mt) (w : Wd g m) :
    ‖FL C (γ • p) (gD C γ w)‖ = ‖FL C p w‖ :=
  FL_iso C (C.mc.pr_deck γ p) fun _ _ δ _ => (mkData 𝔐).ev_smul γ.1 p.1 δ w

lemma inner_of_norm {L L' : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup L'] [InnerProductSpace ℝ L'] {W W' : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup W'] [Module ℝ W'] {f : W →ₗ[ℝ] L} {f' : W' →ₗ[ℝ] L'} {G : W →ₗ[ℝ] W'}
    (h : ∀ w, ‖f' (G w)‖ = ‖f w‖) (u w : W) :
    inner ℝ (f' (G u)) (f' (G w)) = inner ℝ (f u) (f w) := by
  have h1 := norm_add_sq_real (f' (G u)) (f' (G w))
  have h2 := norm_add_sq_real (f u) (f w)
  rw [← map_add, ← map_add, h, h, h] at h1
  rw [← map_add] at h2
  linarith

/-- the deck matrix on `𝒱_a` -/
noncomputable def rA (γ : C.mc.Γ) : (Fin C.mc.V₀.N → ℝ) →ₗ[ℝ] (Fin C.mc.V₀.N → ℝ) where
  toFun a := C.mc.V₀.absP (C.mc.ρ γ (C.mc.V₀.vec a 0))
  map_add' a b := by
    rw [Sat18Com.VModel₁.vec, Sat18Com.VModel₁.vec, Sat18Com.VModel₁.vec, ← map_add, ← map_add,
      ← map_add, Prod.mk_add_mk, add_zero]
  map_smul' r a := by
    rw [Sat18Com.VModel₁.vec, Sat18Com.VModel₁.vec, RingHom.id_apply, ← map_smul, ← map_smul,
      ← map_smul, Prod.smul_mk, smul_zero]

lemma inc_K (v : Fin C.mc.V₀.dV → ℝ) (h : C.mc.V₀.absP v = 0) : ∃ f, C.inc v = C.kap f := by
  have h1 := (C.L.ker v).1 h
  obtain ⟨f, hf⟩ := h1
  exact ⟨f, hf.symm⟩

lemma FL_inc (p : C.mc.Mt) (v : Fin C.mc.V₀.dV → ℝ) :
    FL C p (C.inc v) = FL C p (Va C (C.mc.V₀.absP v)) := by
  rw [← sub_eq_zero, ← map_sub]
  refine (FL_ker C p _).2 ?_
  have h : C.inc v - Va C (C.mc.V₀.absP v) = C.inc (v - C.mc.V₀.vec (C.mc.V₀.absP v) 0) :=
    (map_sub _ _ _).symm
  rw [h]
  exact inc_K C _ (by rw [map_sub, Sat18Com.VModel₁.absP_vec, sub_self])

lemma FL_rA (γ : C.mc.Γ) (q : C.mc.Mt) (a : Fin C.mc.V₀.N → ℝ) :
    FL C q (Va C (rA C γ a)) = FL C q (gD C γ (Va C a)) := by
  have h : gD C γ (Va C a) = C.inc (C.mc.ρ γ (C.mc.V₀.vec a 0)) := (inc_rho C.L γ _).symm
  rw [h, FL_inc]; rfl

/-- **a deck transformation is an isometry of the Hodge norms on `𝒱_a`** (tex 782, 986) -/
theorem Va_deck (γ : C.mc.Γ) (p : C.mc.Mt) (a : Fin C.mc.V₀.N → ℝ) :
    ‖FL C (γ • p) (Va C (rA C γ a))‖ = ‖FL C p (Va C a)‖ := by
  rw [FL_rA C γ, FL_deck]

lemma Gm_deck (γ : C.mc.Γ) (p : C.mc.Mt) :
    (LinearMap.toMatrix' (rA C γ))ᵀ * Gm C (γ • p) * LinearMap.toMatrix' (rA C γ) = Gm C p := by
  ext i j
  rw [Gm_basis]
  have h : ∀ i, (LinearMap.toMatrix' (rA C γ))ᵀ i = rA C γ (Pi.single i 1) := fun i => by
    ext k
    rw [Matrix.transpose_apply, LinearMap.toMatrix'_apply]
  rw [h, h]
  exact inner_of_norm (f := FL C p ∘ₗ Va C) (f' := FL C (γ • p) ∘ₗ Va C) (G := rA C γ)
    (fun w => Va_deck C γ p w) _ _

lemma Gm_det_pos (p : C.mc.Mt) : 0 < (Gm C p).det := by
  have h : (Gm C p).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun a ha => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j
      exact real_inner_comm (FL C p (Va C (Pi.single i 1))) (FL C p (Va C (Pi.single j 1)))
    · rw [star_trivial, Gm_form, real_inner_self_eq_norm_sq]
      have : FL C p (Va C a) ≠ 0 := fun h => ha (Va_inj C p h)
      positivity
  exact h.det_pos

/-- the logarithm of the determinant changes by a constant under a deck transformation -/
theorem ph_deck (γ : C.mc.Γ) : ∃ c : ℝ, ∀ p, ph C (γ • p) = ph C p + c := by
  refine ⟨-(2 * Real.log (LinearMap.toMatrix' (rA C γ)).det), fun p => ?_⟩
  have h := congrArg Matrix.det (Gm_deck C γ p)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  have h0 := Gm_det_pos C p
  have h1 := (Gm_det_pos C (γ • p)).ne'
  have h2 : (LinearMap.toMatrix' (rA C γ)).det ≠ 0 := fun h' => by
    rw [h', mul_zero] at h; exact h0.ne h
  unfold ph
  rw [← h, Real.log_mul (mul_ne_zero h2 h1) h2, Real.log_mul h2 h1]
  ring

lemma ph_cont : Continuous (ph C) :=
  (Gm_cont C).matrix_det.log fun p => (Gm_det_pos C p).ne'

/-! ### A Borel section -/

section Sec

variable (G : MarkedCover (g := g) (κ := κ) μ)

theorem standardBorel : StandardBorelSpace G.Mt := by
  have hcl : IsClosed {q : (Fin G.V₀.dV → ℝ) × (Fin G.V₀.dV → ℝ) | G.V₀.Ωf q.1 q.2 = 1} :=
    isClosed_eq (Sat19Br.cont_form _) continuous_const
  have h1 : LocallyCompactSpace {q : (Fin G.V₀.dV → ℝ) × (Fin G.V₀.dV → ℝ) //
      G.V₀.Ωf q.1 q.2 = 1} := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let c : ChartedSpace {q : (Fin G.V₀.dV → ℝ) × (Fin G.V₀.dV → ℝ) // G.V₀.Ωf q.1 q.2 = 1} G.Mt :=
    { atlas := univ
      chartAt := fun p => (Sat19Br.locHom G p).choose
      mem_chart_source := fun p => (Sat19Br.locHom G p).choose_spec.1
      chart_mem_atlas := fun _ => trivial }
  have : LocallyCompactSpace G.Mt := ChartedSpace.locallyCompactSpace
    {q : (Fin G.V₀.dV → ℝ) × (Fin G.V₀.dV → ℝ) // G.V₀.Ωf q.1 q.2 = 1} G.Mt
  have := Labels.polishSpace_of_locallyCompact G.Mt
  infer_instance

/-- **a Borel section of the marked cover over `M`** -/
theorem exists_sg : ∃ σ : unitAreaLocus A → G.Mt, Measurable σ ∧
    ∀ x ∈ μ.support, G.pr (σ x) = x := by
  have := standardBorel G
  choose U hU hUi using G.locInj
  choose O hOU hOo hpO using fun p => mem_nhds_iff.1 (hU p)
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds
    (fun p => (hOo p).mem_nhds (hpO p))
  obtain ⟨p₀⟩ := G.neMt
  have hTne : T.Nonempty := by
    obtain ⟨p, hp, -⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ p₀))
    exact ⟨p, hp⟩
  obtain ⟨u, rfl⟩ := hTc.exists_eq_range hTne
  obtain ⟨σ, h1, h2, -⟩ := Sat9Top.exists_sec G.pr_cont.measurable
    (W := fun i => O (u i)) (fun i => (hOo _).measurableSet) (fun p => by
      obtain ⟨q, ⟨i, rfl⟩, hq⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ p))
      exact ⟨i, hq⟩) (fun i => (hUi _).mono (hOU _))
  refine ⟨σ, h1, fun x hx => ?_⟩
  obtain ⟨p, rfl⟩ := G.pr_surj x hx
  exact h2 p

end Sec

end Sat19St
end RationalBilliards
