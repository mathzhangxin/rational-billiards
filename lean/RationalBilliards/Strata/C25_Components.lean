/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C24_LSurfaceArea
import RationalBilliards.Strata.C21_PeriodManifold
import RationalBilliards.Strata.Moduli

/-!
# Construction of a stratum, 25: components in the class of strata, and `H(2)`

`Cp C x₀` is the connected component of a point of `Sp`, with the restricted charts and actions; `C`
are period data (`Coord`) on the surface `S₀`.

* `cpManifold`: it is an integral period manifold;
* `connected_unit`: its unit area locus is connected;
* **`cp_spec`**: it satisfies all clauses of `surfaceModel`, if the area is a Riemann bilinear form
  in one chart at `x₀` (`Rb`);
* `MVInput`: the field `exists_masurVeechMeasure` of the class, a Masur–Veech probability measure of
  full support; it is a hypothesis in this file and a theorem in `Strata/C35_Instances.lean`
  (`mvInput_cp`);
* **`isAbelianStratum_cp`**, `cpModel`: from it, the component is an instance of
  `IsAbelianStratum`, with the surface model given by `S₀`;
* **`Dims.isAbelianStratum_of_measure`**: this holds for the L, with `g = 2`, `κ = (2)`; the surface
  of the L is the point `Dims.pt` (`Dims.mk_pt`).

The measure exists by the finiteness of the volume, proved in `Strata/C35_Instances.lean`
(`finiteVolume`)
by the count of square-tiled surfaces.  The theorem is due to H. Masur, Interval exchange
transformations and measured foliations, Ann. of Math. 115 (1982), 169–200, and W. A. Veech, Gauss
measures for transformations on the space of interval exchange maps, Ann. of Math. 115 (1982),
201–242.  The space here is a finite cover (level three) of a component of the stratum, so its
volume is finite too.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀}

/-- (D) **the component of a point** of the space, for given period data `C` -/
def Cp (_C : Coord p₀ γ θ) (x₀ : Sp p₀ κ) : Type := connectedComponent x₀

variable (C : Coord p₀ γ θ) (x₀ : Sp p₀ κ)

/-- (D) the point of the space -/
def Cp.pt {C : Coord p₀ γ θ} {x₀ : Sp p₀ κ} (x : Cp C x₀) : Sp p₀ κ := x.1

instance : TopologicalSpace (Cp C x₀) := inferInstanceAs (TopologicalSpace (connectedComponent x₀))

instance : T2Space (Cp C x₀) := by
  have := t2Space (κ := κ) C
  exact inferInstanceAs (T2Space (connectedComponent x₀))
instance : SecondCountableTopology (Cp C x₀) := by
  have := secondCountable (κ := κ) C
  exact inferInstanceAs (SecondCountableTopology (connectedComponent x₀))
instance : MeasurableSpace (Cp C x₀) := borel _
instance : BorelSpace (Cp C x₀) := ⟨rfl⟩

lemma continuous_pt : Continuous (Cp.pt : Cp C x₀ → Sp p₀ κ) := continuous_subtypeVal

include C in
lemma isOpen_cp : IsOpen (connectedComponent x₀) := by
  let _ := chS (κ := κ) C
  have := ChartedSpace.locallyConnectedSpace (PeriodSpace d) (Sp p₀ κ)
  exact isOpen_connectedComponent

instance : LocallyCompactSpace (Cp C x₀) := by
  have := locallyCompact (κ := κ) C
  exact (isOpen_cp C x₀).locallyCompactSpace

/-- (D) the component as an open set -/
def opCp : TopologicalSpace.Opens (Sp p₀ κ) := ⟨connectedComponent x₀, isOpen_cp C x₀⟩

lemma ne_cp : Nonempty (opCp C x₀) := ⟨⟨x₀, mem_connectedComponent⟩⟩

/-- (D) a restricted chart -/
noncomputable def cch (e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)) :
    OpenPartialHomeomorph (Cp C x₀) (PeriodSpace d) := (rch e).subtypeRestr (ne_cp C x₀)

lemma cch_source (e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)) (x : Cp C x₀) :
    x ∈ (cch C x₀ e).source ↔ x.1 ∈ e.source := by
  rw [cch, OpenPartialHomeomorph.subtypeRestr_source]; rfl

lemma cch_apply (e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)) (x : Cp C x₀) :
    cch C x₀ e x = rch e x.1 := rfl

/-- (D) the charts of the component -/
noncomputable instance cpCharts : ChartedSpace (PeriodSpace d) (Cp C x₀) where
  atlas := {e' | ∃ e, IsPC γ θ e ∧ e' = cch C x₀ e}
  chartAt x := cch C x₀ (exists_isPC C x.1).choose
  mem_chart_source x := (cch_source C x₀ _ x).2 (exists_isPC C x.1).choose_spec.2
  chart_mem_atlas x := ⟨_, (exists_isPC C x.1).choose_spec.1, rfl⟩

/-- a connected group moves points in their components -/
lemma slm_mem {x : Sp p₀ κ} (hx : x ∈ connectedComponent x₀) (B : SL(2, ℝ)) :
    slm C.hm C.inj B x ∈ connectedComponent x₀ := by
  have : ConnectedSpace SL(2, ℝ) := Sat19Com.connectedSpace_sl2
  have h1 : Continuous fun B : SL(2, ℝ) => slm C.hm C.inj B x :=
    (continuous_slm C).comp (continuous_id.prodMk continuous_const)
  have h2 : slm C.hm C.inj 1 x = x := (slAct C.hm C.inj).one_smul x
  rw [connectedComponent_eq hx]
  exact (isPreconnected_range h1).subset_connectedComponent ⟨1, h2⟩ (mem_range_self B)

lemma rsm_mem {x : Sp p₀ κ} (hx : x ∈ connectedComponent x₀) (r : {r : ℝ // 0 < r}) :
    rsm C.inj r x ∈ connectedComponent x₀ := by
  have : PreconnectedSpace {r : ℝ // 0 < r} :=
    Subtype.preconnectedSpace (s := Ioi (0 : ℝ)) isPreconnected_Ioi
  have h1 : Continuous fun r : {r : ℝ // 0 < r} => rsm C.inj r x :=
    (continuous_rsm C).comp (continuous_id.prodMk continuous_const)
  have h2 : rsm C.inj 1 x = x := (rsAct C.inj).one_smul x
  rw [connectedComponent_eq hx]
  exact (isPreconnected_range h1).subset_connectedComponent ⟨1, h2⟩ (mem_range_self r)

/-- (D) the action of `SL(2, ℝ)` on the component -/
noncomputable instance cpSl : MulAction SL(2, ℝ) (Cp C x₀) where
  smul B x := ⟨slm C.hm C.inj B x.1, slm_mem C x₀ x.2 B⟩
  one_smul x := Subtype.ext ((slAct C.hm C.inj).one_smul x.1)
  mul_smul A B x := Subtype.ext ((slAct C.hm C.inj).mul_smul A B x.1)

/-- (D) the action of the positive numbers on the component -/
noncomputable instance cpRs : MulAction {r : ℝ // 0 < r} (Cp C x₀) where
  smul r x := ⟨rsm C.inj r x.1, rsm_mem C x₀ x.2 r⟩
  one_smul x := Subtype.ext ((rsAct C.inj).one_smul x.1)
  mul_smul r s x := Subtype.ext ((rsAct C.inj).mul_smul r s x.1)

/-- (D) the area on the component -/
noncomputable def cpAr (x : Cp C x₀) : ℝ := ar x.1

/-- **the component is an integral period manifold** -/
instance cpManifold :
    IsIntegralPeriodManifold d (Cp C x₀) (cpAr C x₀) := by
  have hM := isIntegralPeriodManifold (κ := κ) C
  dsimp only at hM
  refine
    { isQuadraticConeScaling := ⟨(continuous_ar C).comp continuous_subtypeVal, ⟨?_⟩,
        fun x => ar_pos x.1, fun r x => ar_rsm C.inj r x.1⟩
      continuousSMul_sl2 := ⟨?_⟩
      area_sl2_invariant := fun B x => ar_slm C.hm C.inj B x.1
      smul_comm_posReal := fun B r x => Subtype.ext (rsm_slm C.inj C.hm B r x.1)
      integral_transitions := ?_
      local_sl2_linear := ?_
      local_posReal_linear := ?_ }
  · exact ((continuous_rsm C).comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  · exact ((continuous_slm C).comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  · rintro _ _ ⟨e₁, h₁, rfl⟩ ⟨e₂, h₂, rfl⟩ x ⟨hx₁, hx₂⟩
    rw [cch_source] at hx₁ hx₂
    obtain ⟨U, M, hU, hxU, hUs, h⟩ := hM.integral_transitions (rch e₁) (rch e₂) ⟨e₁, h₁, rfl⟩
      ⟨e₂, h₂, rfl⟩ x.1 ⟨hx₁, hx₂⟩
    exact ⟨Subtype.val ⁻¹' U, M, hU.preimage continuous_subtypeVal, hxU, fun y hy =>
      ⟨(cch_source C x₀ e₁ y).2 (hUs hy).1, (cch_source C x₀ e₂ y).2 (hUs hy).2⟩,
      fun y hy => h y.1 hy⟩
  · rintro _ ⟨e, he, rfl⟩ x hx
    rw [cch_source] at hx
    filter_upwards [hM.local_sl2_linear (rch e) ⟨e, he, rfl⟩ x.1 hx] with B ⟨a1, a2⟩
    exact ⟨(cch_source C x₀ e _).2 a1, a2⟩
  · rintro _ ⟨e, he, rfl⟩ x hx
    rw [cch_source] at hx
    filter_upwards [hM.local_posReal_linear (rch e) ⟨e, he, rfl⟩ x.1 hx] with r ⟨a1, a2⟩
    exact ⟨(cch_source C x₀ e _).2 a1, a2⟩

/-- **the unit area locus of the component is connected** -/
theorem connected_unit : ConnectedSpace (unitAreaLocus (cpAr C x₀)) := by
  have hA : Continuous (cpAr C x₀) := (continuous_ar C).comp continuous_subtypeVal
  have hpos : ∀ x : Cp C x₀, 0 < cpAr C x₀ x := fun x => ar_pos x.1
  let r : Cp C x₀ → {r : ℝ // 0 < r} := fun x =>
    ⟨(Real.sqrt (cpAr C x₀ x))⁻¹, inv_pos.2 (Real.sqrt_pos.2 (hpos x))⟩
  have hr : Continuous r := Continuous.subtype_mk
    (hA.sqrt.inv₀ fun x => (Real.sqrt_pos.2 (hpos x)).ne') _
  let g : Cp C x₀ → unitAreaLocus (cpAr C x₀) := fun x =>
    ⟨⟨rsm C.inj (r x) x.1, rsm_mem C x₀ x.2 (r x)⟩, by
      change ar (rsm C.inj (r x) x.1) = 1
      rw [ar_rsm]
      change ((Real.sqrt (cpAr C x₀ x))⁻¹) ^ 2 * cpAr C x₀ x = 1
      rw [inv_pow, Real.sq_sqrt (hpos x).le, inv_mul_cancel₀ (hpos x).ne']⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_rsm C).comp (hr.prodMk continuous_subtypeVal)
  have hs : Function.Surjective g := fun ⟨x, hx⟩ => ⟨x, by
    apply Subtype.ext
    apply Subtype.ext
    have h1 : r x = 1 := Subtype.ext (by
      change (Real.sqrt (cpAr C x₀ x))⁻¹ = 1
      rw [show cpAr C x₀ x = 1 from hx, Real.sqrt_one, inv_one])
    change rsm C.inj (r x) x.1 = x.1
    rw [h1]; exact (rsAct C.inj).one_smul x.1⟩
  have : ConnectedSpace (Cp C x₀) := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  exact hs.connectedSpace hg

/-- (D) representatives -/
noncomputable def cpRep (x : Cp C x₀) : TranslationStructure S₀ p₀ κ := (mkS_surj x.1).choose

lemma cpRep_spec (x : Cp C x₀) : mkS (cpRep C x₀ x) = x.1 := (mkS_surj x.1).choose_spec

end Sat19

namespace Sat19

open Sec13 Sat12Com Sat13

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {g m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {γ : Fin (abelianPeriodDim g m) → ℝ → S₀}
  {θ : Fin (abelianPeriodDim g m) → FF S₀}

/-- **the component satisfies every clause of `surfaceModel`**, if the area is a Riemann bilinear
form in one chart at `x₀` -/
theorem cp_spec (hadm : IsAdmissibleAbelianStratum g κ) (C : Coord p₀ γ θ) (x₀ : Sp p₀ κ)
    {h2 : 2 * g ≤ abelianPeriodDim g m}
    {e₀ : OpenPartialHomeomorph (Sp p₀ κ) (Fin (abelianPeriodDim g m) → ℂ)} (he₀ : IsPC γ θ e₀)
    (hx₀ : x₀ ∈ e₀.source) (hr : Rb g h2 e₀) : Function.Injective p₀ ∧
      (∀ q : TranslationStructure S₀ p₀ κ,
        {x : Cp C x₀ | (cpRep C x₀ x).IsMarkedDiffeoEquiv q}.Finite) ∧
      (∀ (B : SL(2, ℝ)) (x : Cp C x₀), ∃ f : S₀ ≃ₜ S₀,
        IsAffineHomeo (cpRep C x₀ x) (cpRep C x₀ (B • x)) B.val f) ∧
      (∀ (r : {r : ℝ // 0 < r}) (x : Cp C x₀), ∃ β : TranslationStructure S₀ p₀ κ,
        (cpRep C x₀ x).IsLinearlyDeformedBy ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) β ∧
        (cpRep C x₀ (r • x)).IsMarkedDiffeoEquiv β) ∧
      (∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) (Cp C x₀), ∀ x₁ ∈ e.source,
        ∃ (U : Set (Cp C x₀)) (β : U → TranslationStructure S₀ p₀ κ)
          (γ : Fin (abelianPeriodDim g m) → (ℝ → S₀))
          (P : Matrix.GeneralLinearGroup (Fin (abelianPeriodDim g m)) ℤ),
          IsOpen U ∧ x₁ ∈ U ∧ U ⊆ e.source ∧ TranslationStructure.IsContinuousFamily β ∧
          (∀ y : U, (β y).IsMarkedDiffeoEquiv (cpRep C x₀ y)) ∧
          (∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j) ∧ γ j 0 ∈ Set.range p₀ ∧ γ j 1 ∈ Set.range p₀) ∧
          ∀ y : U, (∀ j, periodSpaceToComplex (abelianPeriodDim g m) (e y) j =
              (β y).pathPeriod (γ j)) ∧
            let q := periodSpaceToComplex (abelianPeriodDim g m)
              ((P.map (Int.castRingHom ℝ)).val.mulVec (e y).1,
                (P.map (Int.castRingHom ℝ)).val.mulVec (e y).2)
            cpAr C x₀ y = riemannBilinearArea
              (fun k : Fin g ↦
                q ⟨k.val, by have := hadm.2.1; dsimp [abelianPeriodDim]; omega⟩)
              (fun k : Fin g ↦
                q ⟨g + k.val, by have := hadm.2.1; dsimp [abelianPeriodDim]; omega⟩)) ∧
      (∀ (x₁ : Cp C x₀) (β : unitInterval → TranslationStructure S₀ p₀ κ),
        TranslationStructure.IsContinuousFamily β → (β 0).IsMarkedDiffeoEquiv (cpRep C x₀ x₁) →
        ∃ c : unitInterval → Cp C x₀, Continuous c ∧ c 0 = x₁ ∧
          ∀ t : unitInterval, (cpRep C x₀ (c t)).IsMarkedDiffeoEquiv (β t)) ∧
      ∀ x : Cp C x₀, Sat13.flatArea (cpRep C x₀ x) = ENNReal.ofReal (cpAr C x₀ x) := by
  let α' : Sp p₀ κ → TranslationStructure S₀ p₀ κ := fun x => (mkS_surj x).choose
  have hα' : ∀ x, mkS (α' x) = x := fun x => (mkS_surj x).choose_spec
  refine ⟨C.inj, fun q => ?_, fun B x => ?_, fun r x => ?_, ?_, ?_, fun x => ?_⟩
  · exact ((finite_fibre C α' hα' q).preimage Subtype.val_injective.injOn).subset fun x hx => hx
  · exact slm_affine C.hm C.inj α' hα' B x.1
  · exact rsm_deformed C.inj α' hα' r x.1
  · rintro _ ⟨e, he, rfl⟩ x hx
    rw [cch_source] at hx
    obtain ⟨β, h1, h2', h3⟩ := chart_clause C α' hα' (e' := rch e) ⟨e, he, rfl⟩
    obtain ⟨P, hP⟩ := rb_propagates C he₀ hx₀ hr he hx x.2
    have hmem : ∀ y : (cch C x₀ e).source, y.1.1 ∈ e.source :=
      fun y => (cch_source C x₀ e y.1).1 y.2
    let j : (cch C x₀ e).source → (rch e).source := fun y => ⟨y.1.1, hmem y⟩
    have hj : Continuous j :=
      ((continuous_pt C x₀).comp continuous_subtypeVal).subtype_mk _
    refine ⟨(cch C x₀ e).source, fun y => β (j y), γ, P, (cch C x₀ e).open_source,
      (cch_source C x₀ e x).2 hx, subset_rfl, ?_, fun y => h2' (j y), C.gens.adm, fun y => ?_⟩
    · refine family_of_cont fun c hc v => ?_
      exact (cont_cvL h1 hc v).comp (f := fun q : (cch C x₀ e).source × ℂ => (j q.1, q.2))
        ((hj.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq => ⟨mem_univ _, hq.2⟩
    · refine ⟨fun i => h3 (j y) i, ?_⟩
      have h4 : cpAr C x₀ y.1 = rb g P.val h2 (e y.1.1) := hP _ (hmem y)
      have h5 : periodSpaceToComplex (abelianPeriodDim g m)
          ((P.map (Int.castRingHom ℝ)).val.mulVec (rch e y.1.1).1,
            (P.map (Int.castRingHom ℝ)).val.mulVec (rch e y.1.1).2) =
          fun k => ∑ i, ((P.val k i : ℤ) : ℂ) * e y.1.1 i := by
        funext k
        rw [periodSpaceToComplex_apply]
        change ((∑ i, ((P.val k i : ℤ) : ℝ) * (e y.1.1 i).re : ℝ) : ℂ) +
          ((∑ i, ((P.val k i : ℤ) : ℝ) * (e y.1.1 i).im : ℝ) : ℂ) * Complex.I = _
        push_cast
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_rhs => rw [← Complex.re_add_im (e y.1.1 i)]
        ring
      change cpAr C x₀ y.1 = riemannBilinearArea
        (fun k : Fin g => periodSpaceToComplex (abelianPeriodDim g m)
          ((P.map (Int.castRingHom ℝ)).val.mulVec (rch e y.1.1).1,
            (P.map (Int.castRingHom ℝ)).val.mulVec (rch e y.1.1).2) ⟨k.val, _⟩)
        (fun k : Fin g => periodSpaceToComplex (abelianPeriodDim g m)
          ((P.map (Int.castRingHom ℝ)).val.mulVec (rch e y.1.1).1,
            (P.map (Int.castRingHom ℝ)).val.mulVec (rch e y.1.1).2) ⟨g + k.val, _⟩)
      rw [h5, h4]; rfl
  · intro x β hβ h
    obtain ⟨c, h1, h2', h3⟩ := path_lifting C α' hα' x.1 β hβ h
    have hc : ∀ t, c t ∈ connectedComponent x₀ := fun t => by
      rw [connectedComponent_eq x.2]
      exact (isPreconnected_range h1).subset_connectedComponent ⟨0, h2'⟩ (mem_range_self t)
    exact ⟨fun t => ⟨c t, hc t⟩, h1.subtype_mk _, Subtype.ext h2', h3⟩
  · change flatArea (cpRep C x₀ x) = ENNReal.ofReal (ar x.1)
    conv_rhs => rw [← cpRep_spec C x₀ x, ar_mk, ENNReal.ofReal_toReal (flatArea_lt_top _).ne]

/-- **the field `exists_masurVeechMeasure` of the class of strata**: a Masur–Veech probability
measure of full support, that is, the finiteness of the volume (Masur; Veech, Ann. of Math. 115
(1982)).  It is a theorem: `mvInput_cp` in `Strata/C35_Instances.lean`. -/
def MVInput (C : Coord p₀ γ θ) (x₀ : Sp p₀ κ) : Prop :=
  let _ := cpManifold C x₀
  ∃ νMV : Measure (unitAreaLocus (cpAr C x₀)),
    IsAffineInvariantMeasure (abelianPeriodDim g m) (cpAr C x₀) νMV ∧ νMV.support = Set.univ

/-- **a component is an instance of the class of strata**, if its volume is finite -/
theorem isAbelianStratum_cp (hadm : IsAdmissibleAbelianStratum g κ) (C : Coord p₀ γ θ)
    (x₀ : Sp p₀ κ) {h2 : 2 * g ≤ abelianPeriodDim g m}
    {e₀ : OpenPartialHomeomorph (Sp p₀ κ) (Fin (abelianPeriodDim g m) → ℂ)} (he₀ : IsPC γ θ e₀)
    (hx₀ : x₀ ∈ e₀.source) (hr : Rb g h2 e₀) (hMV : MVInput C x₀) :
    IsAbelianStratum g κ (cpAr C x₀) where
  admissible := hadm
  periodManifold := cpManifold C x₀
  connected_unitArea := connected_unit C x₀
  exists_masurVeechMeasure := hMV
  surfaceModel := ⟨S₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, p₀, cpRep C x₀, cp_spec hadm C x₀ he₀ hx₀ hr⟩

/-- (D) the surface model of the component: the structures on `S₀` themselves -/
noncomputable def cpModel (hadm : IsAdmissibleAbelianStratum g κ) (C : Coord p₀ γ θ)
    (x₀ : Sp p₀ κ) [hS : IsAbelianStratum g κ (cpAr C x₀)] {h2 : 2 * g ≤ abelianPeriodDim g m}
    {e₀ : OpenPartialHomeomorph (Sp p₀ κ) (Fin (abelianPeriodDim g m) → ℂ)} (he₀ : IsPC γ θ e₀)
    (hx₀ : x₀ ∈ e₀.source) (hr : Rb g h2 e₀) : SurfaceModel g κ (cpAr C x₀) where
  S₀ := S₀
  p₀ := p₀
  α := cpRep C x₀
  spec := cp_spec hadm C x₀ he₀ hx₀ hr

end Sat19

namespace PolySystem.Dims

open Sec13 Sat19 Sat13

variable (D : Dims)

/-- (D) the profile of `H(2)` -/
abbrev k2 : Fin 1 → ℕ := ![2]

/-- (D) the period data of the L -/
noncomputable def gam : Fin (abelianPeriodDim 2 1) → ℝ → D.Sf := D.exists_coord'.choose
/-- (D) the dual forms of the L -/
noncomputable def the : Fin (abelianPeriodDim 2 1) → FF D.Sf :=
  D.exists_coord'.choose_spec.choose

lemma coord_gam : Coord D.zero D.gam D.the := D.exists_coord'.choose_spec.choose_spec.1

/-- (D) **the component of the surface of the L in the space of `H(2)`** -/
abbrev H2 : Type := Cp D.coord_gam (mkS D.trans : Sp D.zero k2)

/-- (D) its area -/
noncomputable abbrev arH : D.H2 → ℝ := cpAr D.coord_gam _

/-- (D) the chart at the L -/
noncomputable def e0 : OpenPartialHomeomorph (Sp D.zero k2) (Fin (abelianPeriodDim 2 1) → ℂ) :=
  (exists_isPC D.coord_gam (mkS D.trans : Sp D.zero k2)).choose

lemma e0_spec : IsPC D.gam D.the D.e0 ∧ (mkS D.trans : Sp D.zero k2) ∈ D.e0.source :=
  (exists_isPC D.coord_gam (mkS D.trans : Sp D.zero k2)).choose_spec

lemma rb_e0 : Rb 2 (by norm_num [abelianPeriodDim]) D.e0 :=
  D.rb_chart D.coord_gam D.exists_coord'.choose_spec.choose_spec.2 D.e0_spec.1 D.e0_spec.2

/-- **the field `exists_masurVeechMeasure` for the component**: a Masur–Veech probability measure of
full support.  It is a theorem: `Dims.masurVeechInput` in `Strata/C35_Instances.lean`. -/
def MasurVeechInput : Prop := MVInput (g := 2) D.coord_gam (mkS D.trans : Sp D.zero k2)

/-- **`H(2)` in the class of strata**: for every L the component of its surface is an instance of
`IsAbelianStratum 2 (2)`, if its volume is finite -/
theorem isAbelianStratum_of_measure (hMV : D.MasurVeechInput) : IsAbelianStratum 2 k2 D.arH :=
  isAbelianStratum_cp isAdmissibleAbelianStratum_genusTwo D.coord_gam _ D.e0_spec.1 D.e0_spec.2
    D.rb_e0 hMV

/-- (D) its surface model -/
noncomputable def model [IsAbelianStratum 2 k2 D.arH] : SurfaceModel 2 k2 D.arH :=
  cpModel isAdmissibleAbelianStratum_genusTwo D.coord_gam _ D.e0_spec.1 D.e0_spec.2 D.rb_e0

/-- (D) the surface of the L as a point -/
noncomputable def pt : D.H2 := ⟨mkS D.trans, mem_connectedComponent⟩

/-- the structure at this point is isomorphic to the one of the L -/
theorem mk_pt [IsAbelianStratum 2 k2 D.arH] : (D.model.α D.pt).IsMarkedDiffeoEquiv D.trans := by
  obtain ⟨f, hf, -⟩ := mkS_eq.1 (cpRep_spec D.coord_gam _ D.pt)
  exact hf.isMarkedDiffeoEquiv

end PolySystem.Dims
end RationalBilliards
