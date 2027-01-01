/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C17_NearIdentity
import RationalBilliards.MarkedCover.IntegralPeriodMaps

/-!
# Construction of a stratum, 18: the action of `SL(2, ℝ)`

* `Rl B x y`: there is an affine homeomorphism with derivative `B` from a surface of `x` to one of
  `y`, trivial on `H₁(S₀, Σ; ℤ/3)`; for each `B`, `x` there is exactly one `y` (`Rl.unique`,
  `exists_rl`);
* `slm`: the action (tex 748–752), **`slAct`**: it is an action of the group;
* **`slm_affine`**: the clause of `surfaceModel` on `SL(2, ℝ)`;
* **`continuous_slm`**: it is continuous on `SL(2, ℝ) × Sp`;
* **`IsPC.slm_linear`**: near `1` it is linear in the period charts.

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
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- `SL(2, ℝ)` has a countable base -/
instance secondCountable_sl : SecondCountableTopology SL(2, ℝ) :=
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.secondCountableTopology

lemma continuous_slval : Continuous fun B : SL(2, ℝ) => B.val := continuous_subtypeVal

/-- a property of the elements near `1` that is closed under products holds on `SL(2, ℝ)` -/
lemma sl_induction {P : SL(2, ℝ) → Prop} (h1 : ∀ᶠ B in 𝓝 (1 : SL(2, ℝ)), P B)
    (hmul : ∀ A B, P A → P B → P (A * B)) (B : SL(2, ℝ)) : P B := by
  let G : Subgroup SL(2, ℝ) :=
    { carrier := {B | P B ∧ P B⁻¹}
      one_mem' := ⟨h1.self_of_nhds, by rw [inv_one]; exact h1.self_of_nhds⟩
      mul_mem' := fun {A B} hA hB => ⟨hmul _ _ hA.1 hB.1, by
        rw [mul_inv_rev]; exact hmul _ _ hB.2 hA.2⟩
      inv_mem' := fun {A} hA => ⟨hA.2, by rw [inv_inv]; exact hA.1⟩ }
  have h2 : ∀ᶠ B in 𝓝 (1 : SL(2, ℝ)), P B⁻¹ := by
    have h3 : Tendsto (fun B : SL(2, ℝ) => B⁻¹) (𝓝 1) (𝓝 1) := by
      have := (continuous_inv (G := SL(2, ℝ))).tendsto 1
      rwa [inv_one] at this
    exact h3.eventually h1
  have h3 : IsOpen (G : Set SL(2, ℝ)) := G.isOpen_of_mem_nhds (g := 1) (h1.and h2)
  have h4 : IsClosed (G : Set SL(2, ℝ)) := G.isClosed_of_isOpen h3
  have h5 : ConnectedSpace SL(2, ℝ) := Sat19Com.connectedSpace_sl2
  have h6 : (G : Set SL(2, ℝ)) = univ := IsClopen.eq_univ ⟨h4, h3⟩ ⟨1, G.one_mem⟩
  have h7 : B ∈ (G : Set SL(2, ℝ)) := h6 ▸ mem_univ B
  exact h7.1

lemma inv_val (B : SL(2, ℝ)) : (B.val)⁻¹ = (B⁻¹).val := by
  refine Matrix.inv_eq_left_inv ?_
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl

/-- the near matrices are an open set of `SL(2, ℝ)` that contains `1` -/
lemma isOpen_nr : IsOpen {B : SL(2, ℝ) | Nr B.val} := by
  have h1 : Continuous fun B : SL(2, ℝ) => lm B.val := continuous_lm.comp continuous_subtypeVal
  have h2 : Continuous fun B : SL(2, ℝ) => lm (B.val)⁻¹ := by
    simp only [inv_val]
    exact continuous_lm.comp (continuous_subtypeVal.comp continuous_inv)
  have h3 := (isOpen_lt ((h1.sub (continuous_const (y := ContinuousLinearMap.id ℝ ℂ))).norm.mul
    (continuous_const (y := 1 + cth))) (continuous_const (y := (1 / 2 : ℝ)))).inter
      (isOpen_lt (((continuous_const (y := ContinuousLinearMap.id ℝ ℂ)).sub h2).norm.mul
        (continuous_const (y := cth))) (continuous_const (y := (1 / 2 : ℝ))))
  convert h3 using 1
  ext B
  have h4 : IsUnit B.val.det := by rw [B.2]; exact isUnit_one
  simp only [Nr, h4, true_and, mem_ofPred_eq, mem_inter_iff]
  exact Iff.rfl

lemma nr_one : Nr (1 : SL(2, ℝ)).val := by
  have h : lm 1 = ContinuousLinearMap.id ℝ ℂ := ContinuousLinearMap.ext lm_one
  refine ⟨by simp, ?_, ?_⟩
  · rw [Matrix.SpecialLinearGroup.coe_one, h, sub_self, norm_zero, zero_mul]; norm_num
  · rw [Matrix.SpecialLinearGroup.coe_one, inv_one, h, sub_self, norm_zero, zero_mul]; norm_num

instance : SecondCountableTopology {B : SL(2, ℝ) // Nr B.val} :=
  TopologicalSpace.Subtype.secondCountableTopology {B : SL(2, ℝ) | Nr B.val}

instance (d : ℕ) (ε : ℝ) : FirstCountableTopology {v : Fin d → ℂ // ‖v‖ < ε} := inferInstance

instance (d : ℕ) (ε : ℝ) :
    FirstCountableTopology ({B : SL(2, ℝ) // Nr B.val} × {v : Fin d → ℂ // ‖v‖ < ε}) :=
  inferInstance

/-! ### The relation -/

/-- (D) an affine homeomorphism with derivative `B` from a surface of `x` to a surface of `y`,
trivial on `H₁(S₀, Σ; ℤ/3)` -/
def Rl (B : Matrix (Fin 2) (Fin 2) ℝ) (x y : Sp p₀ κ) : Prop :=
  ∃ (a b : TranslationStructure S₀ p₀ κ) (f : S₀ ≃ₜ S₀), mkS a = x ∧ mkS b = y ∧
    IsAffineHomeo a b B f ∧ LevT p₀ f

lemma Rl.one (x : Sp p₀ κ) : Rl 1 x x := by
  obtain ⟨a, rfl⟩ := mkS_surj x
  exact ⟨a, a, _, rfl, rfl, IsAffineHomeo.refl a, LevT.id⟩

/-- the surfaces may be chosen -/
lemma Rl.rep (hm : 0 < m) {B : Matrix (Fin 2) (Fin 2) ℝ} {x y : Sp p₀ κ} (h : Rl B x y)
    {a b : TranslationStructure S₀ p₀ κ} (ha : mkS a = x) (hb : mkS b = y) :
    ∃ f : S₀ ≃ₜ S₀, IsAffineHomeo a b B f ∧ LevT p₀ f := by
  obtain ⟨a', b', f, ha', hb', hf, hfL⟩ := h
  obtain ⟨g, hg, hgL⟩ := mkS_eq.1 (ha.trans ha'.symm)
  obtain ⟨g', hg', hgL'⟩ := mkS_eq.1 (hb'.trans hb.symm)
  have h1 := (hg.trans hf).trans hg'
  rw [mul_one, one_mul] at h1
  refine ⟨_, h1, ?_⟩
  exact ((lev_levT hm hg' hgL').comp hfL f.continuous hf.map_marked).comp (lev_levT hm hg hgL)
    g.continuous hg.map_marked

lemma Rl.comp (hm : 0 < m) {B B' : Matrix (Fin 2) (Fin 2) ℝ} {x y z : Sp p₀ κ} (h : Rl B x y)
    (h' : Rl B' y z) : Rl (B' * B) x z := by
  obtain ⟨a, b, f, ha, hb, hf, hfL⟩ := h
  obtain ⟨c, hc⟩ := mkS_surj z
  obtain ⟨g, hg, hgL⟩ := h'.rep hm hb hc
  exact ⟨a, c, _, ha, hc, hf.trans hg, hgL.comp hfL f.continuous hf.map_marked⟩

lemma Rl.unique (hm : 0 < m) {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : IsUnit B.det)
    {x y y' : Sp p₀ κ} (h : Rl B x y) (h' : Rl B x y') : y = y' := by
  obtain ⟨a, ha⟩ := mkS_surj x
  obtain ⟨b, hb⟩ := mkS_surj y
  obtain ⟨b', hb'⟩ := mkS_surj y'
  obtain ⟨f, hf, hfL⟩ := h.rep hm ha hb
  obtain ⟨f', hf', hfL'⟩ := h'.rep hm ha hb'
  have h1 := (hf.symm hB).trans hf'
  rw [Matrix.mul_nonsing_inv _ hB] at h1
  have h2 : LevT p₀ (f.symm.trans f') :=
    hfL'.comp (hfL.symm hf.map_marked) f.symm.continuous hf.symm_marked
  rw [← hb, ← hb']
  exact mkS_eq.2 ⟨_, h1, h2.lev hm b (aff_c1 h1).1 h1.map_marked⟩

theorem exists_rl (hm : 0 < m) (hinj : Function.Injective p₀) (B : SL(2, ℝ)) :
    ∀ x : Sp p₀ κ, ∃ y, Rl B.val x y := by
  refine sl_induction (P := fun B => ∀ x : Sp p₀ κ, ∃ y, Rl B.val x y) ?_ ?_ B
  · filter_upwards [isOpen_nr.mem_nhds nr_one] with B hB x
    obtain ⟨a, rfl⟩ := mkS_surj x
    obtain ⟨D, -⟩ := exists_dsc hinj a (O := fun _ => univ) fun _ => univ_mem
    obtain ⟨b, η, f, -, -, -, -, -, hf, hfL⟩ := exists_twist hinj D hB
    exact ⟨mkS b, a, b, f, rfl, rfl, hf, hfL⟩
  · intro A B hA hB x
    obtain ⟨y, hy⟩ := hB x
    obtain ⟨z, hz⟩ := hA y
    exact ⟨z, by rw [Matrix.SpecialLinearGroup.coe_mul]; exact hy.comp hm hz⟩

/-- (D) **the action of `SL(2, ℝ)`** -/
noncomputable def slm (hm : 0 < m) (hinj : Function.Injective p₀) (B : SL(2, ℝ)) (x : Sp p₀ κ) :
    Sp p₀ κ := (exists_rl hm hinj B x).choose

section Action

variable (hm : 0 < m) (hinj : Function.Injective p₀)

lemma slm_rl (B : SL(2, ℝ)) (x : Sp p₀ κ) : Rl B.val x (slm hm hinj B x) :=
  (exists_rl hm hinj B x).choose_spec

lemma slm_eq {B : SL(2, ℝ)} {x y : Sp p₀ κ} (h : Rl B.val x y) : slm hm hinj B x = y :=
  (slm_rl hm hinj B x).unique hm (by rw [B.2]; exact isUnit_one) h

/-- **`SL(2, ℝ)` acts on the space** -/
noncomputable def slAct : MulAction SL(2, ℝ) (Sp p₀ κ) where
  smul := slm hm hinj
  one_smul x := slm_eq hm hinj (B := 1) (Rl.one x)
  mul_smul A B x := slm_eq hm hinj (B := A * B) (by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    exact (slm_rl hm hinj B x).comp hm (slm_rl hm hinj A _))

lemma slm_mul (A B : SL(2, ℝ)) (x : Sp p₀ κ) :
    slm hm hinj (A * B) x = slm hm hinj A (slm hm hinj B x) := (slAct hm hinj).mul_smul A B x

/-- **the clause of `surfaceModel` on `SL(2, ℝ)`** -/
theorem slm_affine (α : Sp p₀ κ → TranslationStructure S₀ p₀ κ) (hα : ∀ x, mkS (α x) = x)
    (B : SL(2, ℝ)) (x : Sp p₀ κ) :
    ∃ f : S₀ ≃ₜ S₀, IsAffineHomeo (α x) (α (slm hm hinj B x)) B.val f := by
  obtain ⟨f, hf, -⟩ := (slm_rl hm hinj B x).rep hm (hα x) (hα _)
  exact ⟨f, hf⟩

end Action

/-! ### Families -/

lemma cont_cvL {T : Type} [TopologicalSpace T] {β : T → TranslationStructure S₀ p₀ κ}
    (hβ : TranslationStructure.IsContinuousFamily β) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) (v : ℂ) :
    ContinuousOn (fun q : T × ℂ => cvL (β q.1) c q.2 v) (univ ×ˢ c.target) := by
  have h1 := hβ c hc v
  have a0 := (continuousOn_pi.1 h1) 0
  have a1 := (continuousOn_pi.1 h1) 1
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (a0.prodMk a1)

lemma family_of_cont {T : Type} [TopologicalSpace T] {β : T → TranslationStructure S₀ p₀ κ}
    (h : ∀ c ∈ atlas ℂ S₀, ∀ v, ContinuousOn (fun q : T × ℂ => cvL (β q.1) c q.2 v)
      (univ ×ˢ c.target)) : TranslationStructure.IsContinuousFamily β := by
  intro c hc v
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact (Complex.continuous_re.comp_continuousOn (h c hc v)).congr fun q _ => rfl
  · exact (Complex.continuous_im.comp_continuousOn (h c hc v)).congr fun q _ => rfl

variable {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀} {a : TranslationStructure S₀ p₀ κ}
  {ε : ℝ} {F : (Fin d → ℂ) → TranslationStructure S₀ p₀ κ}

/-- the same discs serve a structure with the same form on them -/
lemma Dsc.of_eq (D : Dsc a) {b : TranslationStructure S₀ p₀ κ} (h : ∀ i, ∀ y ∈ D.E i,
    cv b y = cv a y) : ∃ D' : Dsc b, D'.Hf = D.Hf :=
  ⟨⟨D.c, D.ρ, D.pos, D.sub, D.mem, D.zero, fun i y hy hyr => by
    rw [h i y ⟨hy, hyr⟩]; exact D.hd i y hy hyr, D.c1, D.cs, D.disj⟩, rfl⟩

/-- **a continuous family for the action** near `1` on a linear family -/
theorem exists_act_family (C : Coord p₀ γ θ) (hF : LinFam a θ ε F) :
    ∃ β : {B : SL(2, ℝ) // Nr B.val} × {v : Fin d → ℂ // ‖v‖ < ε} → TranslationStructure S₀ p₀ κ,
      TranslationStructure.IsContinuousFamily β ∧
      (∀ q, mkS (β q) = slm C.hm C.inj q.1 (mkS (F q.2))) ∧
      (∀ q j, (β q).pathPeriod (γ j) = lm q.1.1.val ((F q.2).pathPeriod (γ j))) ∧
      ∀ q, q.1.1 = 1 → cv (β q) = cv (F q.2) := by
  -- discs on which the forms vanish
  have h1 : ∀ j, {y | ∀ i, θ i y = 0} ∈ 𝓝 (p₀ j) := fun j =>
    Filter.eventually_all.2 fun i => (C.dual.1 i).2 j
  obtain ⟨D, hD⟩ := exists_dsc C.inj a h1
  have h2 : ∀ v : Fin d → ℂ, ‖v‖ < ε → ∃ D' : Dsc (F v), D'.Hf = D.Hf := fun v hv =>
    D.of_eq fun i y hy => by
      have h3 : ∀ i, θ i y = 0 := hD i y hy.1 hy.2
      rw [hF.cv_eq v hv]
      ext u
      change cv a y u + lin θ v y u = _
      rw [lin_apply]
      simp [h3]
  choose D' hD' using h2
  choose b η f hη hηV hsm hb hper haff hlev using
    fun q : {B : SL(2, ℝ) // Nr B.val} × {v : Fin d → ℂ // ‖v‖ < ε} =>
      exists_twist C.inj (D' q.2 q.2.2) q.1.2
  have hform : ∀ q x v, cv (b q) x v = lm q.1.1.val (cv (F q.2) x v) -
      (lm q.1.1.val - ContinuousLinearMap.id ℝ ℂ) (dm D.Hf x v) := fun q x v => by
    rw [hb, hη, hD']
    change cv (F q.2) x v + (lm q.1.1.val - ContinuousLinearMap.id ℝ ℂ)
      (cv (F q.2) x v + (-1 : ℂ) * dm D.Hf x v) = _
    have hN : ∀ (L : ℂ →L[ℝ] ℂ) (z w : ℂ), z + (L - ContinuousLinearMap.id ℝ ℂ) (z + (-1 : ℂ) * w) =
        L z - (L - ContinuousLinearMap.id ℝ ℂ) w := fun L z w => by
      change z + (L (z + (-1 : ℂ) * w) - (z + (-1 : ℂ) * w)) = L z - (L w - w)
      rw [neg_one_mul, map_add, map_neg]; ring
    exact hN _ _ _
  refine ⟨b, family_of_cont fun c hc v => ?_, fun q => ?_, fun q j => hper q _ (C.gens.adm j),
    fun q hq => ?_⟩
  · have hfam := hF.family (T := {v : Fin d → ℂ // ‖v‖ < ε}) continuous_subtypeVal fun t => t.2
    have k1 : ContinuousOn (fun q : ({B : SL(2, ℝ) // Nr B.val} × {v : Fin d → ℂ // ‖v‖ < ε}) × ℂ =>
        cvL (F q.1.2) c q.2 v) (univ ×ˢ c.target) :=
      (cont_cvL hfam hc v).comp (f := fun q : ({B : SL(2, ℝ) // Nr B.val} ×
        {v : Fin d → ℂ // ‖v‖ < ε}) × ℂ => (q.1.2, q.2)) (by fun_prop)
          fun q (hq : q ∈ univ ×ˢ c.target) => ⟨mem_univ _, hq.2⟩
    have k2 : ContinuousOn (fun q : ({B : SL(2, ℝ) // Nr B.val} × {v : Fin d → ℂ // ‖v‖ < ε}) × ℂ =>
        ch (dm D.Hf) c q.2 v) (univ ×ˢ c.target) :=
      (((isCl_dm D.c1_hf).continuousOn_ch hc).comp continuousOn_snd
        fun q (hq : q ∈ univ ×ˢ c.target) => hq.2).clm_apply
        continuousOn_const
    have k3 : Continuous fun q : ({B : SL(2, ℝ) // Nr B.val} × {v : Fin d → ℂ // ‖v‖ < ε}) × ℂ =>
        lm q.1.1.1.val := continuous_lm.comp (continuous_slval.comp
          (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)))
    refine ((k3.continuousOn.clm_apply k1).sub
      ((k3.sub (continuous_const (y := ContinuousLinearMap.id ℝ ℂ))).continuousOn.clm_apply
        k2)).congr fun q _ => ?_
    exact hform q.1 _ _
  · exact (slm_eq C.hm C.inj ⟨_, _, f q, rfl, rfl, haff q, hlev q⟩).symm
  · funext x; ext v
    have h3 : lm q.1.1.val = ContinuousLinearMap.id ℝ ℂ := by
      rw [hq]; exact ContinuousLinearMap.ext lm_one
    rw [hform, h3, sub_self]
    simp

/-! ### Continuity -/

theorem continuousAt_slm (C : Coord p₀ γ θ) {B₀ : SL(2, ℝ)} (hB₀ : Nr B₀.val) (x₀ : Sp p₀ κ) :
    ContinuousAt (fun q : SL(2, ℝ) × Sp p₀ κ => slm C.hm C.inj q.1 q.2) (B₀, x₀) := by
  obtain ⟨a, rfl⟩ := mkS_surj x₀
  obtain ⟨ε, F, hF⟩ := exists_linFam C.inj a C.dual.1
  obtain ⟨β, h1, h2, -, -⟩ := exists_act_family C hF
  have h0 : ‖(0 : Fin d → ℂ)‖ < ε := by rw [norm_zero]; exact hF.pos
  have ha : (mkS (F 0) : Sp p₀ κ) = mkS a := mkS_eq.2 ((Iso₀.of_cv hF.cv_zero).isoL C.inj)
  have h3 := continuous_family h1
  simp only [h2] at h3
  rw [ContinuousAt, tendsto_def]
  intro U hU
  obtain ⟨W, hWU, hWo, hxW⟩ := _root_.mem_nhds_iff.1 hU
  have h4 : (⟨⟨B₀, hB₀⟩, ⟨0, h0⟩⟩ : {B : SL(2, ℝ) // Nr B.val} × {v : Fin d → ℂ // ‖v‖ < ε}) ∈
      {q | slm C.hm C.inj q.1 (mkS (F q.2)) ∈ W} := by
    change slm C.hm C.inj B₀ (mkS (F 0)) ∈ W
    rw [ha]; exact hxW
  obtain ⟨O₁, hO₁, O₂, hO₂, hsub⟩ := mem_nhds_prod_iff.1 ((hWo.preimage h3).mem_nhds h4)
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hO₁ hO₂
  obtain ⟨O₁', hO₁', hs1⟩ := hO₁
  obtain ⟨O₂', hO₂', hs2⟩ := hO₂
  obtain ⟨O₃, hO₃, hO₃o, h03⟩ := _root_.mem_nhds_iff.1 (inter_mem hO₂' (ball_mem_nhds (0 : Fin d → ℂ)
    hF.pos))
  have hε : ∀ v ∈ O₃, ‖v‖ < ε := fun v hv => mem_ball_zero_iff.1 (hO₃ hv).2
  have h5 := (isOpen_lin C hF hO₃o hε).mem_nhds ⟨0, h03, ha⟩
  filter_upwards [prod_mem_nhds (inter_mem hO₁' (isOpen_nr.mem_nhds hB₀)) h5] with ⟨B, x⟩ hq
  obtain ⟨⟨hB1, hB2⟩, v, hv, rfl⟩ := hq
  exact hWU (hsub (mk_mem_prod (hs1 (a := ⟨B, hB2⟩) hB1)
    (hs2 (a := ⟨v, hε v hv⟩) (hO₃ hv).1)))

/-- **the action is continuous** -/
theorem continuous_slm (C : Coord p₀ γ θ) :
    Continuous fun q : SL(2, ℝ) × Sp p₀ κ => slm C.hm C.inj q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨B, x⟩ => ?_
  refine sl_induction (P := fun B => ∀ x : Sp p₀ κ,
    ContinuousAt (fun q : SL(2, ℝ) × Sp p₀ κ => slm C.hm C.inj q.1 q.2) (B, x)) ?_ ?_ B x
  · filter_upwards [isOpen_nr.mem_nhds nr_one] with B hB x using continuousAt_slm C hB x
  · intro A B hA hB x
    have h1 : ContinuousAt (fun q : SL(2, ℝ) × Sp p₀ κ => slm C.hm C.inj B q.2) (A * B, x) :=
      ContinuousAt.comp (f := fun q : SL(2, ℝ) × Sp p₀ κ => (B, q.2)) (x := (A * B, x))
        (g := fun q : SL(2, ℝ) × Sp p₀ κ => slm C.hm C.inj q.1 q.2) (hB x)
        (continuousAt_const.prodMk continuousAt_snd)
    have h2 : ContinuousAt (fun q : SL(2, ℝ) × Sp p₀ κ => q.1 * B⁻¹) (A * B, x) :=
      (continuous_fst.mul continuous_const).continuousAt
    have h3 := ContinuousAt.comp (f := fun q : SL(2, ℝ) × Sp p₀ κ =>
      (q.1 * B⁻¹, slm C.hm C.inj B q.2)) (x := (A * B, x))
        (g := fun q : SL(2, ℝ) × Sp p₀ κ => slm C.hm C.inj q.1 q.2) (by
          simp only [mul_inv_cancel_right]; exact hA _) (h2.prodMk h1)
    refine h3.congr (Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply]
    rw [← slm_mul, inv_mul_cancel_right]

/-! ### The action in the charts -/

/-- structures near a member of the family of a chart have their periods as coordinates -/
lemma IsPC.eventually {e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)} (C : Coord p₀ γ θ) {ρ : ℝ}
    (hF : LinFam a θ ε F) (hρε : ρ ≤ ε) (hs : e.source = (fun v => mkS (F v)) '' ball 0 ρ)
    (hp : ∀ v ∈ ball 0 ρ, e (mkS (F v)) = fun j => (F v).pathPeriod (γ j)) {v₀ : Fin d → ℂ}
    (hv₀ : v₀ ∈ ball 0 ρ) {b : ℕ → TranslationStructure S₀ p₀ κ} (hb : Conv b (F v₀)) :
    ∀ᶠ n in atTop, mkS (b n) ∈ e.source ∧ e (mkS (b n)) = fun j => (b n).pathPeriod (γ j) := by
  have hε : ∀ v ∈ ball (0 : Fin d → ℂ) ρ, ‖v‖ < ε := fun v hv =>
    (mem_ball_zero_iff.1 hv).trans_le hρε
  obtain ⟨h1, h2⟩ := near_lin C.hm C.inj C.gens C.dual hF (hε _ hv₀) hb
  filter_upwards [h2, h1.eventually (isOpen_ball.mem_nhds hv₀)] with n k1 k2
  have k3 : (mkS (b n) : Sp p₀ κ) =
      mkS (F fun j => (b n).pathPeriod (γ j) - a.pathPeriod (γ j)) := mkS_eq.2 (k1.isoL C.inj)
  rw [k3, hs]
  refine ⟨⟨_, k2, rfl⟩, ?_⟩
  rw [hp _ k2]
  funext j
  rw [C.dual.period C.gens hF (hε _ k2) j]; ring

/-- **near `1` the action is linear in the period charts**, uniformly near a point -/
theorem IsPC.slm_linear (C : Coord p₀ γ θ) {e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)}
    (he : IsPC γ θ e) {x₀ : Sp p₀ κ} (hx : x₀ ∈ e.source) :
    ∀ᶠ q : SL(2, ℝ) × Sp p₀ κ in 𝓝 (1, x₀), slm C.hm C.inj q.1 q.2 ∈ e.source ∧
      e (slm C.hm C.inj q.1 q.2) = fun j => lm q.1.val (e q.2 j) := by
  have := secondCountable (κ := κ) C
  obtain ⟨a, ε, ρ, F, hF, hρ, hρε, hs, hp⟩ := he
  have hε : ∀ v ∈ ball (0 : Fin d → ℂ) ρ, ‖v‖ < ε := fun v hv =>
    (mem_ball_zero_iff.1 hv).trans_le hρε
  obtain ⟨β, h1, h2, h3, h4⟩ := exists_act_family C hF
  by_contra hcon
  obtain ⟨q, hq, hn⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  obtain ⟨hq1, hq2⟩ := (Prod.tendsto_iff q (1, x₀)).1 hq
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hq1.eventually (isOpen_nr.mem_nhds nr_one)).and
    (hq2.eventually (e.open_source.mem_nhds hx)))
  obtain ⟨v₀, hv₀, hv₀x⟩ := hs ▸ hx
  have h5 : ∀ n, ∃ v ∈ ball (0 : Fin d → ℂ) ρ, mkS (F v) = (q (n + N)).2 := fun n => by
    have h6 := (hN _ (Nat.le_add_left N n)).2
    exact hs.le h6
  choose v hv hvx using h5
  have hvt : Tendsto v atTop (𝓝 v₀) := by
    have k1 : Tendsto (fun n => e (q (n + N)).2) atTop (𝓝 (e x₀)) :=
      ((e.continuousAt hx).tendsto.comp hq2).comp (tendsto_add_atTop_nat N)
    have k2 : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, w = fun j => e (mkS (F w)) j - a.pathPeriod (γ j) :=
      fun w hw => funext fun j => by
        rw [hp w hw]
        change _ = (F w).pathPeriod (γ j) - _
        rw [C.dual.period C.gens hF (hε w hw) j, add_sub_cancel_left]
    rw [k2 v₀ hv₀, show (mkS (F v₀) : Sp p₀ κ) = x₀ from hv₀x]
    have k3 : v = fun n j => e (q (n + N)).2 j - a.pathPeriod (γ j) := funext fun n => by
      rw [← hvx n]; exact k2 _ (hv n)
    rw [k3]
    exact tendsto_pi_nhds.2 fun j => ((tendsto_pi_nhds.1 k1) j).sub_const _
  let t : ℕ → {B : SL(2, ℝ) // Nr B.val} × {v : Fin d → ℂ // ‖v‖ < ε} := fun n =>
    (⟨(q (n + N)).1, (hN _ (Nat.le_add_left N n)).1⟩, ⟨v n, hε _ (hv n)⟩)
  have ht : Tendsto t atTop (𝓝 (⟨1, nr_one⟩, ⟨v₀, hε _ hv₀⟩)) :=
    (tendsto_subtype_rng.2 (hq1.comp (tendsto_add_atTop_nat N))).prodMk_nhds
      (tendsto_subtype_rng.2 hvt)
  have h6 := (Conv.of_family h1 ht).congr_right (h4 _ rfl)
  obtain ⟨n, h7, h8⟩ := (IsPC.eventually C hF hρε hs hp hv₀ h6).exists
  have h9 : (mkS (β (t n)) : Sp p₀ κ) = slm C.hm C.inj (q (n + N)).1 (q (n + N)).2 := by
    rw [h2, ← hvx n]
  rw [h9] at h7 h8
  refine hn (n + N) ⟨h7, h8.trans (funext fun j => ?_)⟩
  rw [h3, ← hvx n, hp _ (hv n)]

end Sat19
end RationalBilliards
