/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.ClosingSetting
import RationalBilliards.Sec07_Leaves.CenteredOnStratum

/-!
# The stages read at generic points of the components

The measurable atom ("disintegrate the tuple …", tex 2401–2405; `Centered2.atom`); the plane of a
stage is read at a generic point of each component, and almost every component has such a point
(`ae_gStages_good`); a frame of `Q = K ⊖ S(η)` with `r - s` columns (`ιQr`).
-/

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards

namespace Centered2

section Atom

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B] {d : ℕ}

/-- a bounded positive encoding of the reals, `t ↦ arctan t + π/2 ∈ (0, π)` -/
noncomputable def enc (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.arctan t + Real.pi / 2)

lemma measurable_enc : Measurable enc :=
  ENNReal.measurable_ofReal.comp (Real.continuous_arctan.measurable.add_const _)

lemma enc_ne_top (t : ℝ) : enc t ≠ ∞ := ENNReal.ofReal_ne_top

lemma enc_toReal (t : ℝ) : (enc t).toReal = Real.arctan t + Real.pi / 2 := by
  rw [enc, ENNReal.toReal_ofReal]
  linarith [Real.neg_pi_div_two_lt_arctan t]

/-- **The measurable atom** (tex 2401–2405: "disintegrate the tuple …, where its conditional
distribution is a point mass, and take the measurable atom"): the value of `f` recovered from
the leaf `κ b`, by averaging the bounded encoding `enc ∘ f` against the leaf with the weight `w`
and decoding.  When `f` is `κ b`-almost surely constant and the weighted leaf is a nonzero finite
measure, this is that constant (`atom_eq`). -/
noncomputable def atom (κ : B → Measure X) (w : X → ℝ≥0∞) (f : X → Fin d → ℝ) (b : B) :
    Fin d → ℝ :=
  fun i => Real.tan (((∫⁻ x, w x * enc (f x i) ∂κ b) / ∫⁻ x, w x ∂κ b).toReal - Real.pi / 2)

/-- The atom is a measurable function of the conditioning value. -/
theorem measurable_atom {κ : B → Measure X} (hκ : Measurable κ) {w : X → ℝ≥0∞}
    (hw : Measurable w) {f : X → Fin d → ℝ} (hf : Measurable f) : Measurable (atom κ w f) := by
  refine Measurable.of_eval fun i => ?_
  have h1 : Measurable fun b => ∫⁻ x, w x * enc (f x i) ∂κ b :=
    (Measure.measurable_lintegral (hw.mul (measurable_enc.comp
      ((measurable_pi_apply i).comp hf)))).comp hκ
  have h2 : Measurable fun b => ∫⁻ x, w x ∂κ b := (Measure.measurable_lintegral hw).comp hκ
  have h3 : Measurable fun b => ((∫⁻ x, w x * enc (f x i) ∂κ b) / ∫⁻ x, w x ∂κ b).toReal -
      Real.pi / 2 := ((h1.div h2).ennreal_toReal).sub_const _
  have htan : Measurable Real.tan := by
    have : Real.tan = fun t => Real.sin t / Real.cos t := funext Real.tan_eq_sin_div_cos
    rw [this]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  exact htan.comp h3

omit [MeasurableSpace B] in
/-- **The atom of an almost surely constant field is the constant.** -/
theorem atom_eq {κ : B → Measure X} {w : X → ℝ≥0∞} {f : X → Fin d → ℝ} {b : B}
    {c : Fin d → ℝ} (hc : ∀ᵐ x ∂κ b, f x = c) (h0 : ∫⁻ x, w x ∂κ b ≠ 0)
    (hfin : ∫⁻ x, w x ∂κ b ≠ ∞) : atom κ w f b = c := by
  funext i
  have e : ∫⁻ x, w x * enc (f x i) ∂κ b = (∫⁻ x, w x ∂κ b) * enc (c i) := by
    rw [← lintegral_mul_const' _ _ (enc_ne_top _)]
    exact lintegral_congr_ae (hc.mono fun x hx => by simp only [hx])
  simp only [atom, e]
  rw [mul_comm, ENNReal.mul_div_cancel_right h0 hfin, enc_toReal, add_sub_cancel_right,
    Real.tan_arctan]

/-- **Data constant on the leaves can be included in the conditioning value** (tex 2401–2405:
"They can be included in `b` without changing the conditional measures: disintegrate the tuple
…, where its conditional distribution is a point mass, and take the measurable atom").  If a
measurable field `f` is almost surely constant on almost every leaf of a disintegration of a
σ-finite measure `m` over `π`, then `f` agrees `m`-almost everywhere with a *measurable* function
of `π`, namely the atom `atom κ w f` for a positive weight `w` of finite `m`-integral.
Hypotheses: `hdis` (D) the disintegration (7.1); `hconst` the point-mass property of the
conditional distribution (on the stratum: Lemma 5.7, tex 1884–1888). -/
theorem exists_measurable_atom [MeasurableSingletonClass B] {m : Measure X} [SigmaFinite m]
    {π : X → B} {β : Measure B} {κ : B → Measure X} (hdis : IsFiberDisintegration m π β κ)
    {f : X → Fin d → ℝ} (hf : Measurable f) (hconst : ∀ᵐ b ∂β, ∃ c, ∀ᵐ x ∂κ b, f x = c) :
    ∃ F : B → Fin d → ℝ, Measurable F ∧ (∀ᵐ b ∂β, ∀ᵐ x ∂κ b, f x = F b) ∧
      ∀ᵐ x ∂m, f x = F (π x) := by
  obtain ⟨w, hw0, hwm, hwlt⟩ := exists_pos_lintegral_lt_of_sigmaFinite m
    (one_ne_zero (α := ℝ≥0∞))
  set w' : X → ℝ≥0∞ := fun x => (w x : ℝ≥0∞) with hw'
  have hw'm : Measurable w' := hwm.coe_nnreal_ennreal
  have hfinb : ∀ᵐ b ∂β, ∫⁻ x, w' x ∂κ b < ∞ := by
    have h := hdis.lintegral_eq hw'm
    refine ae_lt_top ((Measure.measurable_lintegral hw'm).comp hdis.measurable_kappa) ?_
    rw [← h]
    exact (hwlt.trans ENNReal.one_lt_top).ne
  set F := atom κ w' f with hF
  have hFm : Measurable F := measurable_atom hdis.measurable_kappa hw'm hf
  have hleaf : ∀ᵐ b ∂β, ∀ᵐ x ∂κ b, f x = F b := by
    filter_upwards [hconst, hfinb] with b ⟨c, hc⟩ hfin
    by_cases h0 : ∫⁻ x, w' x ∂κ b = 0
    · have hz : ∀ᵐ x ∂κ b, w' x = 0 := (lintegral_eq_zero_iff hw'm).1 h0
      filter_upwards [hz] with x hx
      exact absurd hx (by simpa [w'] using (hw0 x).ne')
    · rw [hF, atom_eq hc h0 hfin.ne]
      exact hc
  refine ⟨F, hFm, hleaf, ?_⟩
  have hNm : MeasurableSet {x | f x ≠ F (π x)} :=
    (measurableSet_eq_fun hf (hFm.comp hdis.measurable_proj)).compl
  rw [ae_iff, hdis.measure_eq _ hNm, lintegral_eq_zero_iff (hdis.measurable_leaf _ hNm)]
  filter_upwards [hleaf] with b hb
  have h1 : κ b (π ⁻¹' ({b}ᶜ : Set B)) = 0 :=
    hdis.fiber b {b}ᶜ (measurableSet_singleton b).compl (by simp)
  refine measure_mono_null (fun x hx => ?_) (measure_union_null (ae_iff.1 hb) h1)
  by_cases hxb : π x = b
  · left
    simp only [mem_ofPred_eq] at hx ⊢
    rwa [hxb] at hx
  · right
    exact hxb

end Atom

end Centered2

namespace Thm18

open Dynamics Moduli SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

section Shift

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

namespace Cover

variable (G : Cover (g := g) (κ := κ) μ)

/-- **The cover with recentered section coordinates**: the same cover, with the parametrization
of each complete component of Lemma 7.2 moved to the origin `Φ_b(w₀ b)`,
`Φ'_b(w) = Φ_b(w + w₀ b)`.  Every field of `Cover` is unchanged except `Φ`; the facts of
Lemma 7.2 for `Φ'` follow from those for `Φ` (the developed rows are
`(x_b + ι_b w₀ + ι_b w, y_b)`). -/
noncomputable abbrev shift (w₀ : G.Cmp → Fin (G.V.dV - 1) → ℝ) : Cover (g := g) (κ := κ) μ :=
  { G with
    Φ := fun b w => G.Φ b (w + w₀ b)
    measurable_Φ := fun b => (G.measurable_Φ b).comp (measurable_add_const _)
    comp_isComplete := fun b hb w => G.comp_isComplete b hb _
    dev_isComplete := fun b hb => by
      obtain ⟨x, y, ι, hι, hxy, hιy, hd⟩ := G.dev_Φ b hb
      refine ⟨x + ι (w₀ b), y, ι, hι, ?_, hιy, fun w => ?_⟩
      · rw [map_add, LinearMap.add_apply, hxy, hιy, add_zero]
      · rw [hd, map_add, add_comm (ι w), add_assoc] }

variable {G} {w₀ : G.Cmp → Fin (G.V.dV - 1) → ℝ}

lemma secCoord_of_not_complete {b : G.Cmp} (hb : b ∉ G.completeC) : G.secCoord b = 0 := by
  unfold secCoord
  split
  · exact absurd ‹_› hb
  · rfl

lemma secY_of_not_complete {b : G.Cmp} (hb : b ∉ G.completeC) : G.secY b = 0 := by
  unfold secY
  split
  · exact absurd ‹_› hb
  · rfl

lemma secι_of_not_complete {b : G.Cmp} (hb : b ∉ G.completeC) : G.secι b = 0 := by
  unfold secι
  split
  · exact absurd ‹_› hb
  · rfl

/-- the shifted parametrization has the same second row -/
lemma shift_secY (b : G.Cmp) : (G.shift w₀).secY b = G.secY b := by
  by_cases hb : b ∈ G.completeC
  · have h1 : G.dev (G.Φ b (0 + w₀ b)) =
        ((G.shift w₀).secX b + (G.shift w₀).secι b 0, (G.shift w₀).secY b) :=
      ((G.shift w₀).sec_spec (b := b) hb).2.2.2 0
    have h2 := (G.sec_spec hb).2.2.2 (0 + w₀ b)
    exact (congrArg Prod.snd (h1.symm.trans h2))
  · rw [secY_of_not_complete hb, secY_of_not_complete (G := G.shift w₀) hb]

/-- the shifted parametrization has the same linear part `ι_b` -/
lemma shift_secι (b : G.Cmp) : (G.shift w₀).secι b = G.secι b := by
  by_cases hb : b ∈ G.completeC
  · have hs : ∀ w, G.dev (G.Φ b (w + w₀ b)) =
        ((G.shift w₀).secX b + (G.shift w₀).secι b w, (G.shift w₀).secY b) :=
      ((G.shift w₀).sec_spec (b := b) hb).2.2.2
    have ht := (G.sec_spec hb).2.2.2
    have hx : ∀ w, (G.shift w₀).secX b + (G.shift w₀).secι b w =
        G.secX b + G.secι b (w + w₀ b) := fun w =>
      congrArg Prod.fst ((hs w).symm.trans (ht (w + w₀ b)))
    refine LinearMap.ext fun w => ?_
    have h0 := hx 0
    have hw := hx w
    rw [map_zero, add_zero, zero_add] at h0
    rw [h0, map_add, add_comm (G.secι b w) (G.secι b (w₀ b)), ← add_assoc] at hw
    exact add_left_cancel hw
  · rw [secι_of_not_complete hb, secι_of_not_complete (G := G.shift w₀) hb]

/-- on `y^⊥` the section coordinates of the shifted parametrization are the same -/
lemma shift_secCoord {b : G.Cmp} (hb : b ∈ G.completeC) {v : Fin G.V.dV → ℝ}
    (hv : G.V.Ωf v (G.secY b) = 0) : (G.shift w₀).secCoord b v = G.secCoord b v := by
  have h1 : (G.shift w₀).secι b ((G.shift w₀).secCoord b v) = v :=
    (G.shift w₀).secι_secCoord (b := b) hb (by rw [shift_secY]; exact hv)
  rw [shift_secι] at h1
  exact (G.sec_spec hb).1 (h1.trans (G.secι_secCoord hb hv).symm)

/-- the stage-`0` subspace `span(y, S)` does not depend on the origin of the section
coordinates (`S ⊂ K ⊂ y^⊥`) -/
lemma shift_W0 {S : Submodule ℝ (Fin G.V.dV → ℝ)} (hS : S ≤ G.V.K) (b : G.Cmp) :
    (G.shift w₀).W0 S b = G.W0 S b := by
  by_cases hb : b ∈ G.completeC
  · have hvy : (G.shift w₀).vy b = G.vy b := by
      simp only [vy, shift_secY]
      exact shift_secCoord hb (G.V.Ωf_self _)
    have hmap : S.map ((G.shift w₀).secCoord b) = S.map (G.secCoord b) := by
      ext u
      simp only [Submodule.mem_map]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, (shift_secCoord hb ((G.V.mem_K_iff v).1 (hS hv) _)).symm⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, shift_secCoord hb ((G.V.mem_K_iff v).1 (hS hv) _)⟩
    simp only [W0, hvy, hmap]
  · have hb' : b ∉ (G.shift w₀).completeC := hb
    simp only [W0, vy, secCoord_of_not_complete hb, secCoord_of_not_complete hb',
      LinearMap.zero_apply]

open Classical in
/-- **The reading point of a component** for a predicate `Gd` on the base: the section
parameter of some point of the component lying over a point where `Gd` holds (`0` if there is
none). -/
noncomputable def rdPt (Gd : unitAreaLocus A → Prop) (b : G.Cmp) : Fin (G.V.dV - 1) → ℝ :=
  if h : ∃ w, Gd (G.pr (G.Φ b w)) then h.choose else 0

lemma rdPt_spec {Gd : unitAreaLocus A → Prop} {b : G.Cmp} (h : ∃ w, Gd (G.pr (G.Φ b w))) :
    Gd (G.pr (G.Φ b (G.rdPt Gd b))) := by
  unfold rdPt
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- **Almost every point gives almost every component a point** (the transfer that the base
point alone does not allow): if a property holds at `η`-almost every point downstairs, then for
every disintegration (7.1) of the counting lift of `η` over the components, almost every complete
component with nonzero leaf contains a point lying over a point with the property.  The lift of
the exceptional set is null (`lift_preimage_null`), hence null for almost every leaf; a complete
leaf is the image of its section reading (`map_secLeaf`), so a nonzero leaf is not carried by
it. -/
theorem ae_exists_point (I7 : Sec7Inputs G) (η : Measure (unitAreaLocus A))
    {P : unitAreaLocus A → Prop} (hP : ∀ᵐ x ∂η, P x) {β : Measure G.Cmp}
    {κ' : G.Cmp → Measure G.Mt} (hdis : IsFiberDisintegration (G.lift η) G.comp β κ') :
    ∀ᵐ b ∂β, b ∈ G.completeC → κ' b ≠ 0 → ∃ w, P (G.pr (G.Φ b w)) := by
  set Z := toMeasurable η {x | ¬ P x} with hZ
  have hZm : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ0 : η Z = 0 := by rw [hZ, measure_toMeasurable]; exact ae_iff.1 hP
  have hNm : MeasurableSet (G.pr ⁻¹' Z) := G.pr_cont.measurable hZm
  have hN0 : G.lift η (G.pr ⁻¹' Z) = 0 := G.lift_preimage_null η hZm hZ0
  have hNb : ∀ᵐ b ∂β, κ' b (G.pr ⁻¹' Z) = 0 := by
    rw [hdis.measure_eq _ hNm] at hN0
    exact (lintegral_eq_zero_iff (hdis.measurable_leaf _ hNm)).1 hN0
  filter_upwards [hNb] with b hb hbc hκ
  by_contra hno
  apply hκ
  have hall : G.Φ b ⁻¹' (G.pr ⁻¹' Z) = univ :=
    eq_univ_of_forall fun w => subset_toMeasurable η _ fun h => hno ⟨w, h⟩
  have hmap := G.map_secLeaf I7 hdis hbc
  rw [← Measure.measure_univ_eq_zero, ← hmap, Measure.map_apply (G.measurable_Φ b)
    MeasurableSet.univ, preimage_univ, ← hall, ← Measure.map_apply (G.measurable_Φ b) hNm,
    hmap]
  exact hb

end Cover

namespace StratumInputs

variable {𝔐 : SurfaceModel g κ A}

/-- **The stratum inputs with recentered section coordinates** (`Cover.shift`; no field of
`StratumInputs` involves `Φ`). -/
noncomputable abbrev shift (I : StratumInputs 𝔐 μ) (w₀ : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) :
    StratumInputs 𝔐 μ :=
  { I with G := I.G.shift w₀ }

variable (I : StratumInputs 𝔐 μ)

lemma shift_stageWpos (w₀ : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    (e : ℕ → Measure (unitAreaLocus A) → I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (ℓ : ℕ)
    (η : Measure (unitAreaLocus A)) (b : I.G.Cmp) :
    (I.shift w₀).stageWpos e ℓ η b = I.stageWpos e ℓ η b := by
  induction ℓ with
  | zero => exact Cover.shift_W0 (I.relStab_le_K η) b
  | succ ℓ ih =>
    change (I.shift w₀).stageWpos e ℓ η b ⊔ _ = I.stageWpos e ℓ η b ⊔ _
    rw [ih]

open LabelMeas

/-- **The stratum inputs with the section coordinates centered at the reading points of the
predicate `R`**: the same cover, read from the point `Φ_b(rdPt_R b)` of each component.  The
stage objects of `StratumStages` built from these inputs are read at that point. -/
noncomputable abbrev genI (R : unitAreaLocus A → Prop) : StratumInputs 𝔐 μ :=
  I.shift (I.G.rdPt R)

lemma genI_basePt (R : unitAreaLocus A → Prop) (b : I.G.Cmp) :
    (I.genI R).basePt b = I.G.pr (I.G.Φ b (I.G.rdPt R b)) := by
  show I.G.pr (I.G.Φ b (0 + I.G.rdPt R b)) = _
  rw [zero_add]

lemma genI_stageWpos (R : unitAreaLocus A → Prop)
    (e : ℕ → Measure (unitAreaLocus A) → I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (ℓ : ℕ)
    (η : Measure (unitAreaLocus A)) (b : I.G.Cmp) :
    (I.genI R).stageWpos e ℓ η b = I.stageWpos e ℓ η b :=
  I.shift_stageWpos _ e ℓ η b

/-- **The reading predicate** of the generic stages: a good base point (`BaseGood`: good locus,
nested full-rank canonical frames up to `n = dim B / 2`, `F_n^{⊥_B} = F_{2n-n}`) at which the
extra predicate `Gd` holds (`Gd` is chosen by the user of the theorem, e.g. the conull set of
Lemma 5.7). -/
def RdGood (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Gd : unitAreaLocus A → Prop) (x : unitAreaLocus A) : Prop :=
  I.BaseGood FI Fl x ∧ Gd x

/-- **The positive scalar directions read at a generic point of each component**
(tex 2466–2482, `stageEpos`, read at `Φ_b(rdPt b)` instead of `Φ_b(0)`). -/
noncomputable def gEpos (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Gd : unitAreaLocus A → Prop) :
    ℕ → Measure (unitAreaLocus A) → I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ :=
  (I.genI (I.RdGood FI Fl Gd)).stageEpos (I.canonFrames FI Fl)

/-- **The positive stage subspaces read at a generic point**: `W_0 = span(y, S(η))` and
`W_{ℓ+1} = W_ℓ + ℝ e_ℓ` (tex 2457–2482). -/
noncomputable def gWpos (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Gd : unitAreaLocus A → Prop) :
    ℕ → Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ) :=
  I.stageWpos (I.gEpos FI Fl Gd)

/-- **The negative stage subspaces read at a generic point** `π⁻¹F_k^⊥ ∩ y^⊥`
(tex 2492–2499). -/
noncomputable def gWneg (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Gd : unitAreaLocus A → Prop) :
    ℕ → Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ) :=
  (I.genI (I.RdGood FI Fl Gd)).stageWneg (I.canonFrames FI Fl)

/-- **The negative scalar directions read at a generic point** (tex 2492–2499). -/
noncomputable def gEneg (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Gd : unitAreaLocus A → Prop) :
    ℕ → Measure (unitAreaLocus A) → I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ :=
  (I.genI (I.RdGood FI Fl Gd)).stageEneg (I.canonFrames FI Fl)

/-- The subspace recursions of Section 7.4 for the generic stages (`stage_spec`). -/
theorem gStage_spec (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Gd : unitAreaLocus A → Prop) :
    (∀ η b, I.gWpos FI Fl Gd 0 η b = I.G.W0 (I.relStab η) b) ∧
    (∀ ℓ η b, I.gWpos FI Fl Gd (ℓ + 1) η b =
      I.gWpos FI Fl Gd ℓ η b ⊔ Submodule.span ℝ {I.gEpos FI Fl Gd ℓ η b}) ∧
    (∀ η b, I.gWneg FI Fl Gd 0 η b = ⊤) ∧
    (∀ k, 1 ≤ k → ∀ η b, I.gWneg FI Fl Gd (k - 1) η b =
      I.gWneg FI Fl Gd k η b ⊔ Submodule.span ℝ {I.gEneg FI Fl Gd k η b}) := by
  obtain ⟨-, -, h3, h4⟩ := (I.genI (I.RdGood FI Fl Gd)).stage_spec (I.canonFrames FI Fl)
  exact ⟨fun η b => rfl, fun ℓ η b => rfl, h3, h4⟩

/-- **The passage to the negative stage `n = dim B / 2` for the generic stages** (`hneg0`,
tex 2492–2499: "At `k = n` this agrees with the previous hypothesis, since `E_n` is
Lagrangian"), for one label `η` with `S(η) = K`, *without* any hypothesis on the base points:
almost every complete component with nonzero leaf has a point over the reading predicate
(`ae_exists_point`, from `hRη`), so its reading point is good, and there
`W_n^- ⊂ W_n^+` (`stageWneg_le_stageWpos` for the recentered inputs `genI`); flat volume passes
to subspaces.

Hypotheses: `I7` (G); `η` finite and `U`-invariant (D: Definition 2.4); `hSK` (the case `S(η) = K`
of Proposition 11.1, the hypothesis `SK` of the step); `hR` (D) the reading predicate gives good
base points; `hRη` the reading predicate holds `η`-almost surely (for the labels of Theorem 1.10:
`ae_baseGood` and the user predicate, transferred to the labels). -/
theorem secAt_neg_of_pos_gen (I7 : Sec7Inputs I.G) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (R : unitAreaLocus A → Prop) (hR : ∀ x, R x → I.BaseGood FI Fl x)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hU : ∀ s : ℝ, η.map (fun y => SL2.uSL s • y) = η) (hSK : I.relStab η = I.G.V.K)
    (hRη : ∀ᵐ x ∂η, R x)
    (hpos : I.SecAt (I.stageWpos ((I.genI R).stageEpos (I.canonFrames FI Fl))
      ((I.G.V.N - 2) / 2) η) η) :
    I.SecAt ((I.genI R).stageWneg (I.canonFrames FI Fl) ((I.G.V.N - 2) / 2) η) η := by
  intro β κ' hβ hdis
  have := hβ
  filter_upwards [hpos β κ' hβ hdis, I.G.ae_exists_point I7 η hRη hdis,
    I.ae_flatAlong_W0 I7 η hU hdis] with b h1 h2 h3 hb
  by_cases hκ0 : κ' b = 0
  · have e : I.G.secLeaf κ' b = 0 := by simp [Cover.secLeaf, hκ0]
    rw [e]
    exact flatAlong_of_map_add_eq _ _ fun v _ => Measure.map_zero _
  · obtain ⟨w, hw⟩ := h2 hb hκ0
    have hRb : R ((I.genI R).basePt b) := by
      rw [genI_basePt]
      exact I.G.rdPt_spec ⟨w, hw⟩
    have hg := hR _ hRb
    have hle := (I.genI R).stageWneg_le_stageWpos (I.canonFrames FI Fl) hb
      ((I.genI R).cmpDeck_spec hg.1) hg.2.1 (I.lagrangian_of_baseGood FI Fl hg) η hSK
    rw [genI_stageWpos] at hle
    have := (h3 hb).1
    exact flatAlong_of_map_add_eq _ _ fun v hv => (h1 hb).map_add_eq (hle hv)

/-- **The generic stages are the paper's spaces at the reading point** (tex 2457–2499): at a
complete component whose reading point is good, `ι_b(W_ℓ^+) = span(y, S(η), Ê_ℓ)` and
`W_k^- = ι_b⁻¹(π⁻¹F_k^⊥)`, with `Ê_ℓ`, `F_k` the canonical lifted and absolute planes read at
the reading point `Φ_b(rdPt b)` (the recentered `liftMap`, `absMap`) and `ι_b` the section
map of the component (`stageWpos_map_secι`, `stageWneg_eq` for the recentered inputs; the
section map does not depend on the origin, `Cover.shift_secι`). -/
theorem gStages_eq_spans (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Gd : unitAreaLocus A → Prop) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hg : I.BaseGood FI Fl ((I.genI (I.RdGood FI Fl Gd)).basePt b))
    (η : Measure (unitAreaLocus A)) :
    (∀ ℓ ≤ (I.G.V.N - 2) / 2, (I.gWpos FI Fl Gd ℓ η b).map (I.G.secι b) =
      Submodule.span ℝ {I.G.secY b} ⊔ I.relStab η ⊔
        LinearMap.range ((I.genI (I.RdGood FI Fl Gd)).liftMap (I.canonFrames FI Fl) ℓ b)) ∧
    (∀ k ≤ (I.G.V.N - 2) / 2, I.gWneg FI Fl Gd k η b =
      ((I.genI (I.RdGood FI Fl Gd)).omegaPerp (LinearMap.range
        ((I.genI (I.RdGood FI Fl Gd)).absMap (I.canonFrames FI Fl) k b))).comap
        (I.G.secι b)) := by
  set I' := I.genI (I.RdGood FI Fl Gd) with hI'
  have hγ := I'.cmpDeck_spec hg.1
  have hι : I'.G.secι b = I.G.secι b := Cover.shift_secι b
  have hy : I'.G.secY b = I.G.secY b := Cover.shift_secY b
  refine ⟨fun ℓ hℓ => ?_, fun k hk => ?_⟩
  · have h := I'.stageWpos_map_secι (I.canonFrames FI Fl) hb hγ hg.2.1 η hℓ
    rw [hι, hy, I.genI_stageWpos] at h
    exact h
  · have h := I'.stageWneg_eq (I.canonFrames FI Fl) b hg.2.1 η k hk
    rw [hι] at h
    exact h

/-- **Almost every component is read at a good point.** For a label `η` on which the reading
predicate holds almost surely, and every disintegration (7.1) of the counting lift of `η` over the
components, almost every complete component with nonzero leaf has a good reading point, so the
generic stages are the paper's spaces there (`gStages_eq_spans`). The base points `Φ_b(0)` would
not do: they can form a null set. -/
theorem ae_gStages_good (I7 : Sec7Inputs I.G) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Gd : unitAreaLocus A → Prop) (η : Measure (unitAreaLocus A))
    (hRη : ∀ᵐ x ∂η, I.RdGood FI Fl Gd x) {β : Measure I.G.Cmp}
    {κ' : I.G.Cmp → Measure I.G.Mt} (hdis : IsFiberDisintegration (I.G.lift η) I.G.comp β κ') :
    ∀ᵐ b ∂β, b ∈ I.G.completeC → κ' b ≠ 0 →
      I.RdGood FI Fl Gd ((I.genI (I.RdGood FI Fl Gd)).basePt b) := by
  filter_upwards [I.G.ae_exists_point I7 η hRη hdis] with b hb hbc hκ
  rw [genI_basePt]
  exact I.G.rdPt_spec (hb hbc hκ)

/-! ### The frame of `Q` with `r - s` columns -/

/-- `dim K = r` (`K = ker π` and `V ≅ 𝒱_a × ℝ^r` by `adapt`). -/
theorem finrank_K : Module.finrank ℝ I.G.V.K = I.G.V.r := by
  have hsurj : LinearMap.range I.G.V.absP = ⊤ :=
    LinearMap.range_eq_top.2 fun a => ⟨I.G.V.vec a 0, VModel.absP_vec _ _ _⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker I.G.V.absP
  have h2 : Module.finrank ℝ (Fin I.G.V.dV → ℝ) = I.G.V.N + I.G.V.r := by
    rw [I.G.V.adapt.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
  rw [hsurj, finrank_top, Module.finrank_fin_fun, h2] at h1
  change Module.finrank ℝ (LinearMap.ker I.G.V.absP) = I.G.V.r
  omega

/-- **The frame of `Q = K ⊖ S(η)` with `r - s` columns** (Definition 7.4; `ιQmat` with its
columns indexed through `dim K = r`). -/
noncomputable def ιQr (η : Measure (unitAreaLocus A)) (s : ℕ) :
    Matrix (Fin I.G.V.dV) (Fin (I.G.V.r - s)) ℝ :=
  (I.ιQmat η s).submatrix id (finCongr (by rw [I.finrank_K]))

theorem ιQr_spec (η : Measure (unitAreaLocus A)) {s : ℕ}
    (h : Module.finrank ℝ (I.relStab η) = s) :
    Function.Injective (Matrix.mulVecLin (I.ιQr η s)) ∧ (∀ q, I.ιQr η s *ᵥ q ∈ I.G.V.K) ∧
      LinearMap.range (Matrix.mulVecLin (I.ιQr η s)) ⊓ I.relStab η = ⊥ := by
  obtain ⟨hinj, hK, hS⟩ := I.ιQmat_spec η h
  set e : Fin (I.G.V.r - s) ≃ Fin (Module.finrank ℝ I.G.V.K - s) :=
    finCongr (by rw [I.finrank_K]) with he
  have hmv : ∀ q, I.ιQr η s *ᵥ q = I.ιQmat η s *ᵥ (q ∘ e.symm) := fun q => by
    rw [ιQr, Matrix.submatrix_mulVec_equiv]
    rfl
  refine ⟨fun q q' hq => ?_, fun q => by rw [hmv]; exact hK _, ?_⟩
  · simp only [Matrix.mulVecLin_apply, hmv] at hq
    have := hinj hq
    funext i
    simpa using congrFun this (e i)
  · rw [eq_bot_iff] at hS ⊢
    rintro v ⟨⟨q, rfl⟩, hv⟩
    exact hS ⟨⟨q ∘ e.symm, by simp only [Matrix.mulVecLin_apply, hmv]⟩, hv⟩

end StratumInputs
end Shift

variable [hS : IsAbelianStratum g κ A]

end Thm18
end RationalBilliards
