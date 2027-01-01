/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PairSetting

/-!
# The generator `p̂` and the coefficient `α` of a mixed stage, constructed

Paper, tex 4110-4115, 4133-4140. "In the earlier chart write the flat transport of `v̂_Y` as `α p̂`
modulo `Ê_ℓ`". The transported vector is `v̂` of the earlier label modulo `W = span(y, S, Ê_ℓ)`
(`Sat12Mix.TermVec`), so `α = |v̂|`, `p̂ = (v̂ + t y)/|v̂|` with `Ω(p̂, x) = 0` is a measurable
choice, a function of the ergodic label and the larger coset (tex 4286-4288).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat15Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  StageIncV3
  Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas Sat8Rel Centered
  MixedCoset StageTestsV4 StageGoodBlocks StageDiscV7 StageGraphObjs Sat9Mix DiscreteAssembly
  StageMixedV6 StageMixRelV9 MixedForecast StageMixedV7 StageMixedV8 Sat14Mix

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

section
variable (Pc : CaseParam.PCoord I (Lbl I) dw dq) (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) →
  Fin dq → ℝ)

/-- `v̂` of a coset -/
noncomputable def ev (x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) : Fin I.G.V.dV → ℝ :=
  unitS ((Pc.D x.1).ιQ *ᵥ lq x.1 x.2) • (Pc.D x.1).e (I.G.Φ x.2.1 0)

/-- `v̂ + t y`, orthogonal to the first rows of the coset -/
noncomputable def rw' (x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) : Fin I.G.V.dV → ℝ :=
  ev Pc lq x + I.G.V.Ωf (ev Pc lq x) x.2.2 • (I.G.dev (I.G.Φ x.2.1 0)).2

lemma measurable_ev (GD : GeomData I)
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2) :
    Measurable (ev Pc lq) := by
  have h0 : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => I.G.Φ x.2.1 0 :=
    GD.jointΦ.comp ((measurable_fst.comp measurable_snd).prodMk measurable_const)
  exact (measurable_unitS.comp (CoordData.measurable_mulVec_gen
    (Pc.measurable_ιQ.comp measurable_fst) hlq)).smul
    (Pc.measurable_e.comp (measurable_fst.prodMk h0))

lemma measurable_rw' (GD : GeomData I)
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2) :
    Measurable (rw' Pc lq) := by
  have h0 : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => I.G.Φ x.2.1 0 :=
    GD.jointΦ.comp ((measurable_fst.comp measurable_snd).prodMk measurable_const)
  have h1 := measurable_ev Pc lq GD hlq
  exact h1.add (((Sat7.continuous_Ωf I.G.V).measurable.comp
    (h1.prodMk (measurable_snd.comp measurable_snd))).smul
    (measurable_snd.comp (I.G.dev_cont.measurable.comp h0)))
end

lemma measurable_eucl' {n : ℕ} : Measurable fun v : Fin n → ℝ => eucl v := by
  have : (fun v : Fin n → ℝ => eucl v) = fun v => ‖(WithLp.toLp 2 v : En n)‖ :=
    funext fun v => eucl_eq_norm v
  rw [this]
  exact (PiLp.continuous_toLp 2 _).norm.measurable

/-- **the generator `p̂`** of the ergodic label and the larger coset (tex 4137, 4285-4288) -/
noncomputable def phS (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ) {K : DiscreteConstants}
    (hd : K.d = I.G.V.dV) (x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) : Fin K.d → ℝ :=
  rowCast I.G hd ((eucl (ev Pc lq x))⁻¹ • rw' Pc lq x)

/-- **the coefficient `α = |v̂|`** (tex 4137) -/
noncomputable def αS (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ) (_ : ℕ)
    (x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) : ℝ := eucl (ev Pc lq x)

theorem measurable_αS (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ} (GD : GeomData I)
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2) (j : ℕ) :
    Measurable (αS Pc lq j) := measurable_eucl'.comp (measurable_ev Pc lq GD hlq)

theorem measurable_phS (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ} (GD : GeomData I)
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) : Measurable (phS Pc lq hd) :=
  (measurable_rowCast I.G hd).comp
    ((measurable_αS Pc GD hlq 0).inv.smul (measurable_rw' Pc lq GD hlq))

/-- **`α p̂ + z₀` is the vector `v̂ + z₀` modulo `W`** (tex 4137-4139), at every label with the
facts -/
theorem pinL_S {D : AtlasData I.G lab Wst p}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) {top : Prop}
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (j : ℕ) (a : ℕ × (atl D Wf).𝒜)
    (H : LabGeo D Wf Pc.D (DmL Pc.D lq hlq Bq) top a) (hc : D.cmpOf a.2 ∈ I.G.completeC) :
    PinL D Wf Pc.D (DmL Pc.D lq hlq Bq) hd a (ofC D Wf Pc.D (phS Pc lq hd) a)
      (ofC D Wf Pc.D (αS Pc lq j) a) := by
  set b := lbase D Wf a with hb
  set η := D.lbl a.2 with hη
  set x := secC D Wf Pc.D a with hx
  have hcb : I.G.comp b = D.cmpOf a.2 := comp_lbase hc
  have hx1 : x.1 = η := rfl
  have hx2 : x.2 = (Pc.D η).qc b := rfl
  have hcp : I.G.comp (I.G.Φ x.2.1 0) = I.G.comp b := by
    have e : x.2.1 = I.G.comp b := rfl
    rw [e]; exact I.G.comp_Φ _ (hcb ▸ hc) _
  have hy : (I.G.dev (I.G.Φ x.2.1 0)).2 = (I.G.dev b).2 := I.G.comp_fiber _ _ hcp
  have he : (Pc.D η).e (I.G.Φ x.2.1 0) = (Pc.D η).e b := (Pc.D η).const_e _ _ hcp
  have hev : ev Pc lq x = unitS (relQ (DmL Pc.D lq hlq Bq η) ((Pc.D η).qc b)) • (Pc.D η).e b := by
    show _ • (Pc.D η).e (I.G.Φ x.2.1 0) = _
    rw [he]; rfl
  -- the mixed vector
  have hmix : ev Pc lq x + zU (DmL Pc.D lq hlq Bq η) x.2 = mixU (DmL Pc.D lq hlq Bq η) b := by
    rw [hev, MixGeo.mixU_split]; rfl
  set t := I.G.V.Ωf (ev Pc lq x) x.2.2 with ht
  have hrw : rw' Pc lq x = ev Pc lq x + t • (I.G.dev b).2 := by rw [← hy]; rfl
  have hMy : Mw (Pc.D η) b *ᵥ (Pi.single 0 t) = t • (I.G.dev b).2 := by
    rw [Mw_mulVec]
    have h0 : (fun k : Fin dw => (Pi.single 0 t : Fin (dw + 1) → ℝ) k.succ) = 0 := by
      funext k; simp
    rw [h0]; simp
  -- `v̂ ≠ 0`
  have hne : eucl (ev Pc lq x) ≠ 0 := by
    intro h0
    have h1 : ev Pc lq x = 0 := by
      rw [eucl_eq_norm, norm_eq_zero] at h0
      simpa using congrArg WithLp.ofLp h0
    refine (PinL.ne_zero (hd := hd) (a := a) (pv := 0) (α := 0) ⟨⟨0, ?_⟩, by simp⟩ H) rfl
    rw [smul_zero, zero_add, Matrix.mulVec_zero, add_zero]
    exact congrArg (rowCast I.G hd) (by rw [h1, zero_add] at hmix; exact hmix)
  refine ⟨⟨Pi.single 0 t, ?_⟩, ?_⟩
  · show eucl (ev Pc lq x) • rowCastL I.G hd ((eucl (ev Pc lq x))⁻¹ • rw' Pc lq x) +
      rowCastL I.G hd (zU _ _) = rowCastL I.G hd (mixU (DmL Pc.D lq hlq Bq η) b +
        Mw (Pc.D η) b *ᵥ Pi.single 0 t)
    rw [← map_smul, smul_smul, mul_inv_cancel₀ hne, one_smul, ← map_add, hMy, ← hmix, hrw]
    congr 1
    abel
  · show I.G.V.Ωf ((rowCastL I.G hd).symm (rowCastL I.G hd ((eucl (ev Pc lq x))⁻¹ • rw' Pc lq x)))
      (I.G.dev b).1 = 0
    rw [LinearEquiv.symm_apply_apply, map_smul, LinearMap.smul_apply]
    -- `Ω(v̂, x)` is a function of the coset: `v̂ ⟂ W⁺`
    have hperp : ∀ c, I.G.V.Ωf ((Pc.D η).e b) ((Pc.D η).Z b *ᵥ c) = 0 := by
      intro c
      rw [CoordData.Z_mulVec]
      have hW : ∀ u, I.G.V.Ωf ((Pc.D η).e b) (Mw (Pc.D η) b *ᵥ u) = 0 := fun u =>
        H.iso _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) _
          (Submodule.mem_sup_left ⟨u, rfl⟩)
      have h1 := hW (Fin.cons (c (Sum.inl (Sum.inl ()))) fun k => c (Sum.inl (Sum.inr k)))
      rw [Mw_mulVec] at h1
      simp only [Fin.cons_zero, Fin.cons_succ] at h1
      rw [map_add, map_add, h1, map_smul, I.G.V.Ωf_self, I.Ωf_anti _ (_ *ᵥ _),
        MixGeo.form_K (H.qK _)]
      simp
    have hcos : I.G.V.Ωf ((Pc.D η).e b) x.2.2 = I.G.V.Ωf ((Pc.D η).e b) (I.G.dev b).1 := by
      show I.G.V.Ωf _ ((Pc.D η).Mm b *ᵥ (I.G.dev b).1) = _
      rw [CoordData.Mm, Matrix.sub_mulVec, Matrix.one_mulVec, map_sub, ← Matrix.mulVec_mulVec,
        hperp, sub_zero]
    have hcos2 : I.G.V.Ωf (ev Pc lq x) (I.G.dev b).1 = t := by
      rw [ht, hev, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hcos]
    rw [hrw, map_add, LinearMap.add_apply, hcos2, map_smul, LinearMap.smul_apply,
      I.Ωf_anti (I.G.dev b).2, area_one H.hc]
    simp

end Sat15Mix
end RationalBilliards
