/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C18_Action
import RationalBilliards.Strata.FlatAreaAffine

/-!
# Construction of a stratum, 19: scaling and area

* `rsm`: the action of the positive numbers, `r • [ω] = [r ω]`; **`rsAct`**: it is an action;
* `rsm_slm`: it commutes with `SL(2, ℝ)`; **`continuous_rsm`**; **`IsPC.rsm_linear`**: it is linear in
  the period charts; **`rsm_deformed`**: the clause of `surfaceModel` on scaling;
* `ar`: the flat area on the space; `ar_slm`, `ar_rsm`: it is invariant under `SL(2, ℝ)` and
  quadratic.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold MatrixGroups

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a b : TranslationStructure S₀ p₀ κ}

lemma pos_ne (r : {r : ℝ // 0 < r}) : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast r.2.ne'

section

variable (hinj : Function.Injective p₀)

/-- (D) the structure `r ω` -/
noncomputable def scl (r : {r : ℝ // 0 < r}) (a : TranslationStructure S₀ p₀ κ) :
    TranslationStructure S₀ p₀ κ := (exists_scale hinj a (pos_ne r)).choose

lemma cv_scl (r : {r : ℝ // 0 < r}) (a : TranslationStructure S₀ p₀ κ) :
    cv (scl hinj r a) = ((r : ℝ) : ℂ) • cv a := (exists_scale hinj a (pos_ne r)).choose_spec

lemma scl_covector (r : {r : ℝ // 0 < r}) (a : TranslationStructure S₀ p₀ κ) (x : S₀)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (scl hinj r a).complexCovector x v = ((r : ℝ) : ℂ) * a.complexCovector x v :=
  congrArg (fun η : FF S₀ => η x v) (cv_scl hinj r a)

lemma scl_real (r : {r : ℝ // 0 < r}) (a : TranslationStructure S₀ p₀ κ) (x : S₀)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (scl hinj r a).realCovector x v = (r : ℝ) • a.realCovector x v := by
  rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def, scl_covector]
  ext i
  fin_cases i <;> simp

/-- affine homeomorphisms are kept -/
lemma aff_scl (r : {r : ℝ // 0 < r}) {B : Matrix (Fin 2) (Fin 2) ℝ} {f : S₀ ≃ₜ S₀}
    (h : IsAffineHomeo a b B f) : IsAffineHomeo (scl hinj r a) (scl hinj r b) B f where
  map_marked := h.map_marked
  smooth := h.smooth
  smooth_symm := h.smooth_symm
  form x hx v := by
    rw [scl_real, h.form x hx v, scl_real, Matrix.mulVec_smul]

/-- (D) **the action of the positive numbers** -/
noncomputable def rsm (r : {r : ℝ // 0 < r}) : Sp p₀ κ → Sp p₀ κ :=
  Quotient.map (scl hinj r) fun _ _ ⟨g, hg, hgL⟩ => ⟨g, aff_scl hinj r hg, hgL⟩

lemma rsm_mk (r : {r : ℝ // 0 < r}) (a : TranslationStructure S₀ p₀ κ) :
    rsm hinj r (mkS a) = mkS (scl hinj r a) := rfl

/-- **the positive numbers act on the space** -/
noncomputable def rsAct : MulAction {r : ℝ // 0 < r} (Sp p₀ κ) where
  smul := rsm hinj
  one_smul x := by
    obtain ⟨a, rfl⟩ := mkS_surj x
    change rsm hinj 1 (mkS a) = _
    rw [rsm_mk]
    refine mkS_eq.2 ((Iso₀.of_cv ?_).isoL hinj)
    rw [cv_scl]; simp
  mul_smul r s x := by
    obtain ⟨a, rfl⟩ := mkS_surj x
    change rsm hinj (r * s) (mkS a) = rsm hinj r (rsm hinj s (mkS a))
    rw [rsm_mk, rsm_mk, rsm_mk]
    refine mkS_eq.2 ((Iso₀.of_cv ?_).isoL hinj)
    rw [cv_scl, cv_scl, cv_scl, smul_smul]
    simp

/-- the two actions commute -/
theorem rsm_slm (hm : 0 < m) (B : SL(2, ℝ)) (r : {r : ℝ // 0 < r}) (x : Sp p₀ κ) :
    slm hm hinj B (rsm hinj r x) = rsm hinj r (slm hm hinj B x) := by
  obtain ⟨a, b, f, ha, hb, hf, hfL⟩ := slm_rl hm hinj B x
  refine slm_eq hm hinj ⟨scl hinj r a, scl hinj r b, f, ?_, ?_, aff_scl hinj r hf, hfL⟩
  · rw [← rsm_mk, ha]
  · rw [← rsm_mk, hb]

/-- **the clause of `surfaceModel` on scaling** -/
theorem rsm_deformed (α : Sp p₀ κ → TranslationStructure S₀ p₀ κ) (hα : ∀ x, mkS (α x) = x)
    (r : {r : ℝ // 0 < r}) (x : Sp p₀ κ) : ∃ β : TranslationStructure S₀ p₀ κ,
      (α x).IsLinearlyDeformedBy ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) β ∧
        (α (rsm hinj r x)).IsMarkedDiffeoEquiv β := by
  refine ⟨scl hinj r (α x), fun y v => ?_, ?_⟩
  · rw [scl_real, Matrix.smul_mulVec, Matrix.one_mulVec]
  · have h1 : (mkS (α (rsm hinj r x)) : Sp p₀ κ) = mkS (scl hinj r (α x)) := by
      rw [hα, ← rsm_mk, hα]
    obtain ⟨g, hg, -⟩ := mkS_eq.1 h1
    exact hg.isMarkedDiffeoEquiv

end

variable {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀} {ε : ℝ}
  {F : (Fin d → ℂ) → TranslationStructure S₀ p₀ κ}

/-- the scaled linear families are continuous -/
lemma scl_family (C : Coord p₀ γ θ) (hF : LinFam a θ ε F) :
    TranslationStructure.IsContinuousFamily
      fun q : {r : ℝ // 0 < r} × {v : Fin d → ℂ // ‖v‖ < ε} => scl C.inj q.1 (F q.2) := by
  refine family_of_cont fun c hc v => ?_
  have hfam := hF.family (T := {v : Fin d → ℂ // ‖v‖ < ε}) continuous_subtypeVal fun t => t.2
  have k1 : ContinuousOn (fun q : ({r : ℝ // 0 < r} × {v : Fin d → ℂ // ‖v‖ < ε}) × ℂ =>
      cvL (F q.1.2) c q.2 v) (univ ×ˢ c.target) :=
    (cont_cvL hfam hc v).comp (f := fun q : ({r : ℝ // 0 < r} ×
      {v : Fin d → ℂ // ‖v‖ < ε}) × ℂ => (q.1.2, q.2)) (by fun_prop)
        fun q (hq : q ∈ univ ×ˢ c.target) => ⟨mem_univ _, hq.2⟩
  have k3 : Continuous fun q : ({r : ℝ // 0 < r} × {v : Fin d → ℂ // ‖v‖ < ε}) × ℂ =>
      (((q.1.1 : ℝ)) : ℂ) := Complex.continuous_ofReal.comp
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst))
  refine (k3.continuousOn.mul k1).congr fun q _ => ?_
  exact scl_covector C.inj q.1.1 (F q.1.2) _ _

/-- the action of the positive numbers is continuous at a point of a linear family -/
lemma continuousAt_rsm (C : Coord p₀ γ θ) (hF : LinFam a θ ε F) (r₀ : {r : ℝ // 0 < r}) :
    ContinuousAt (fun q : {r : ℝ // 0 < r} × Sp p₀ κ => rsm C.inj q.1 q.2) (r₀, mkS (F 0)) := by
  have h0 : ‖(0 : Fin d → ℂ)‖ < ε := by rw [norm_zero]; exact hF.pos
  have h3 := continuous_family (scl_family C hF)
  refine tendsto_def.2 fun U hU => ?_
  obtain ⟨W, hWU, hWo, hxW⟩ := _root_.mem_nhds_iff.1 hU
  have h4 : ((r₀, ⟨0, h0⟩) : {r : ℝ // 0 < r} × {v : Fin d → ℂ // ‖v‖ < ε}) ∈
      (fun q : {r : ℝ // 0 < r} × {v : Fin d → ℂ // ‖v‖ < ε} =>
        (mkS (scl C.inj q.1 (F q.2)) : Sp p₀ κ)) ⁻¹' W := by
    rw [mem_preimage, ← rsm_mk]; exact hxW
  obtain ⟨O₁, hO₁, O₂, hO₂, hsub⟩ := mem_nhds_prod_iff.1 ((hWo.preimage h3).mem_nhds h4)
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hO₂
  obtain ⟨O₂', hO₂', hs2⟩ := hO₂
  obtain ⟨O₃, hO₃, hO₃o, h03⟩ := _root_.mem_nhds_iff.1 (inter_mem hO₂' (ball_mem_nhds (0 : Fin d → ℂ)
    hF.pos))
  have hε : ∀ v ∈ O₃, ‖v‖ < ε := fun v hv => mem_ball_zero_iff.1 (hO₃ hv).2
  have h5 := (isOpen_lin C hF hO₃o hε).mem_nhds ⟨0, h03, rfl⟩
  filter_upwards [prod_mem_nhds hO₁ h5] with q hq
  obtain ⟨hr, v, hv, hvq⟩ := hq
  let w : {v : Fin d → ℂ // ‖v‖ < ε} := ⟨v, hε v hv⟩
  have k1 : w ∈ O₂ := hs2 (show w.1 ∈ O₂' from (hO₃ hv).1)
  have k2 : (q.1, w) ∈ O₁ ×ˢ O₂ := ⟨hr, k1⟩
  have h7 := hsub k2
  have e : rsm C.inj q.1 q.2 = mkS (scl C.inj q.1 (F v)) := congrArg (rsm C.inj q.1) hvq.symm
  change rsm C.inj q.1 q.2 ∈ U
  rw [e]
  exact hWU h7

/-- **the action of the positive numbers is continuous** -/
theorem continuous_rsm (C : Coord p₀ γ θ) :
    Continuous fun q : {r : ℝ // 0 < r} × Sp p₀ κ => rsm C.inj q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨r₀, x₀⟩ => ?_
  obtain ⟨a, rfl⟩ := mkS_surj x₀
  obtain ⟨ε, F, hF⟩ := exists_linFam C.inj a C.dual.1
  have ha : (mkS (F 0) : Sp p₀ κ) = mkS a := mkS_eq.2 ((Iso₀.of_cv hF.cv_zero).isoL C.inj)
  rw [← ha]
  exact continuousAt_rsm C hF r₀

/-- **near `1` the scaling is linear in the period charts** -/
theorem IsPC.rsm_linear (C : Coord p₀ γ θ) {e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)}
    (he : IsPC γ θ e) {x₀ : Sp p₀ κ} (hx : x₀ ∈ e.source) :
    ∀ᶠ r : {r : ℝ // 0 < r} in 𝓝 1, rsm C.inj r x₀ ∈ e.source ∧
      e (rsm C.inj r x₀) = fun j => ((r : ℝ) : ℂ) * e x₀ j := by
  obtain ⟨a, ε, ρ, F, hF, hρ, hρε, hs, hp⟩ := he
  have hε : ∀ v ∈ ball (0 : Fin d → ℂ) ρ, ‖v‖ < ε := fun v hv =>
    (mem_ball_zero_iff.1 hv).trans_le hρε
  obtain ⟨v₀, hv₀, hv₀x⟩ := hs ▸ hx
  have hv₀x : mkS (F v₀) = x₀ := hv₀x
  by_contra hcon
  obtain ⟨r, hr, hn⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  have h1 : Conv (fun n => scl C.inj (r n) (F v₀)) (F v₀) := by
    have h2 := Conv.of_family (scl_family C hF)
      (t := fun n => (r n, ⟨v₀, hε _ hv₀⟩)) (t₀ := (1, ⟨v₀, hε _ hv₀⟩))
      (hr.prodMk_nhds tendsto_const_nhds)
    exact h2.congr_right (by rw [cv_scl]; simp)
  obtain ⟨n, h3, h4⟩ := (IsPC.eventually C hF hρε hs hp hv₀ h1).exists
  rw [← rsm_mk, hv₀x] at h3 h4
  refine hn n ⟨h3, h4.trans (funext fun j => ?_)⟩
  rw [← fP_cv, cv_scl, fP_smul, fP_cv, ← hv₀x, hp _ hv₀]

/-! ### Area -/

/-- (D) **the flat area** as a function on the space -/
noncomputable def ar : Sp p₀ κ → ℝ :=
  Quotient.lift (fun a : TranslationStructure S₀ p₀ κ => (flatArea a).toReal) fun a b h => by
    obtain ⟨g, hg, -⟩ := h
    have := flatArea_affine hg
    simp only [Matrix.det_one, abs_one, ENNReal.ofReal_one, one_mul] at this
    change (flatArea a).toReal = (flatArea b).toReal
    rw [this]

lemma ar_mk (a : TranslationStructure S₀ p₀ κ) : ar (mkS a) = (flatArea a).toReal := rfl

/-- the area is invariant under `SL(2, ℝ)` -/
theorem ar_slm (hm : 0 < m) (hinj : Function.Injective p₀) (B : SL(2, ℝ)) (x : Sp p₀ κ) :
    ar (slm hm hinj B x) = ar x := by
  obtain ⟨a, b, f, ha, hb, hf, -⟩ := slm_rl hm hinj B x
  have := flatArea_affine hf
  rw [B.2, abs_one, ENNReal.ofReal_one, one_mul] at this
  rw [← hb, ← ha, ar_mk, ar_mk, this]

/-- the area is quadratic -/
theorem ar_rsm (hinj : Function.Injective p₀) (r : {r : ℝ // 0 < r}) (x : Sp p₀ κ) :
    ar (rsm hinj r x) = (r : ℝ) ^ 2 * ar x := by
  obtain ⟨a, rfl⟩ := mkS_surj x
  have h1 : a.IsLinearlyDeformedBy ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (scl hinj r a) :=
    fun y v => by rw [scl_real, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [rsm_mk, ar_mk, ar_mk, flatArea_deformed h1, ENNReal.toReal_mul]
  congr 1
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    abs_of_nonneg (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)]

end Sat19
end RationalBilliards
