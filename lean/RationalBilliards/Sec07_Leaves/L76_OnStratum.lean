/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L76_AtRows
import RationalBilliards.Sec07_Leaves.NoDiagonalStabilizer

/-!
# The list model of Lemma 7.6 on the stratum (relative case)

The model of `Sec07_Leaves/L76_AtRows.lean` on the unit-area locus of the stratum: relative
translations
downstairs (`Cover.RelTransJoint`, tex 2265–2268), the stabilizer of a label and its identity
component (Definition 7.4, `lineal_eq_connectedComponentIn`), Lemma 7.3 (tex 2275–2278), and the
model itself (`RelModelData.model`). Lemma 7.6 is tex 2320–2351, its use in Section 11.4 tex
4785–4815.
-/

open MeasureTheory Filter Topology Set Module
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards

/-! ## The identity component of a closed subgroup -/

section Lineal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A closed subgroup of a finite-dimensional Euclidean space is discrete in the orthogonal
complement of its largest subspace: the elements of `J ∩ (lineal J)ᗮ` other than `0` have norm
bounded below (otherwise the directions of small elements accumulate on a line of `J`,
`line_mem_of_tendsto_zero`). -/
theorem exists_sep_lineal_orthogonal (J : AddSubgroup E) (hJ : IsClosed (J : Set E)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ J, v ∈ (lineal J)ᗮ → v ≠ 0 → ε ≤ ‖v‖ := by
  by_contra hcon
  have hex : ∀ n : ℕ, ∃ v ∈ J, v ∈ (lineal J)ᗮ ∧ v ≠ 0 ∧ ‖v‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    by_contra h
    refine hcon ⟨1 / ((n : ℝ) + 1), by positivity, fun v hv hvQ hv0 => ?_⟩
    by_contra hlt
    exact h ⟨v, hv, hvQ, hv0, lt_of_not_ge hlt⟩
  choose v hvJ hvQ hv0 hvlt using hex
  have hvlim : Tendsto v atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hvlt n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hsph : ∀ n, (‖v n‖)⁻¹ • v n ∈ Metric.sphere (0 : E) 1 := by
    intro n
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv0 n))]
  obtain ⟨u, hu, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hsph
  have hlin : u ∈ lineal J :=
    line_mem_of_tendsto_zero J hJ (v := v ∘ φ) (fun n => hvJ _) (fun n => hv0 _)
      (hvlim.comp hφ.tendsto_atTop) hlim
  have huQ : u ∈ (lineal J)ᗮ :=
    (Submodule.isClosed_orthogonal (lineal J)).mem_of_tendsto hlim
      (Eventually.of_forall fun n => (lineal J)ᗮ.smul_mem _ (hvQ _))
  have h0 : u = 0 := inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hlin huQ)
  rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu
  exact zero_ne_one hu

/-- **The largest subspace of a closed subgroup is its identity component** (Definition 7.4,
tex 2296–2297: "the identity component of the closed subgroup"; the development uses `lineal`).
`⊆`: a subspace is convex, hence connected.  `⊇`: the distance to `lineal J` of an element of
`J` is `0` or at least `ε` (`exists_sep_lineal_orthogonal`), and it is continuous, so it
vanishes on the component of `0`. -/
theorem lineal_eq_connectedComponentIn (J : AddSubgroup E) (hJ : IsClosed (J : Set E)) :
    ((lineal J : Submodule ℝ E) : Set E) = connectedComponentIn (J : Set E) 0 := by
  refine Subset.antisymm ((Submodule.convex _).isPreconnected.subset_connectedComponentIn
    (lineal J).zero_mem (lineal_le _)) fun v hv => ?_
  obtain ⟨ε, hε, hsep⟩ := exists_sep_lineal_orthogonal J hJ
  set L : Submodule ℝ E := lineal J with hL
  set f : E → ℝ := fun w => ‖w - L.starProjection w‖ with hf
  have hfc : Continuous f :=
    (continuous_id.sub (L.starProjection.continuous)).norm
  have hf0 : f 0 = 0 := by simp [hf]
  have hval : ∀ w ∈ (J : Set E), f w = 0 ∨ ε ≤ f w := by
    intro w hw
    by_cases h0 : w - L.starProjection w = 0
    · left; rw [hf]; simp only; rw [h0, norm_zero]
    · right
      refine hsep _ (J.sub_mem hw (lineal_le J (L.starProjection_apply_mem w)))
        (L.sub_starProjection_mem_orthogonal w) h0
  have hpre : IsPreconnected (f '' connectedComponentIn (J : Set E) 0) :=
    isPreconnected_connectedComponentIn.image f hfc.continuousOn
  have h0mem : (0 : ℝ) ∈ f '' connectedComponentIn (J : Set E) 0 :=
    ⟨0, mem_connectedComponentIn J.zero_mem, hf0⟩
  have hfv : f v = 0 := by
    rcases hval v (connectedComponentIn_subset _ _ hv) with h | h
    · exact h
    · exfalso
      have hsub := hpre.Icc_subset h0mem ⟨v, hv, rfl⟩
      have hmem : ε / 2 ∈ Icc (0 : ℝ) (f v) := ⟨by positivity, by linarith⟩
      obtain ⟨w, hw, hwe⟩ := hsub hmem
      rcases hval w (connectedComponentIn_subset _ _ hw) with h' | h'
      · rw [hwe] at h'; linarith
      · rw [hwe] at h'; linarith
  have hvL : L.starProjection v = v := by
    have h : v - L.starProjection v = 0 := norm_eq_zero.1 hfv
    exact (sub_eq_zero.1 h).symm
  exact Submodule.starProjection_eq_self_iff.1 hvL

end Lineal

namespace Thm18

open Dynamics Moduli SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- **The relative translation downstairs, jointly in the parameter and the surface.**
"The action is continuous in the parameter, and locally continuous in the surface for each
finite path on its domain, by finite chart continuation" (tex 2266–2268); "These multiples
stabilize the limiting label, by joint continuity at its complete points, which form a set of
full measure.  More explicitly, apply the mapping theorem to the distributions of the point and
parameter, extending the action measurably outside its open domain" (tex 2338–2341).

Downstairs (on `M`, where the labels live) the translations by `z ∈ K` form one Borel map `F` of
`(z, x)`, continuous at `(z, pr p)` for every `z ∈ K` and every complete single-branch point `p`,
and induced there by `R_z` on the cover: `F (z, pr p) = pr (R_z p)`.  This is `RelTransDomain`
(proof of Lemma 7.5, one parameter at a time) with the parameter varying; the field `R_cont` of
`StratumInputs` gives joint continuity only *on* the complete locus of the cover, which need not
be open.

Not an input it holds for every cover that is proper modulo the deck group
(`Sat9Top.exists_relTrans`). -/
structure RelTransJoint where
  /-- the action downstairs. -/
  F : G.V.K × unitAreaLocus A → unitAreaLocus A
  /-- "extending the action measurably outside its open domain" (tex 2340–2341). -/
  measurable_F : Measurable F
  /-- "joint continuity at its complete points" (tex 2338–2339), single-branch ones. -/
  cont : ∀ (z : G.V.K) (p : G.Mt), G.comp p ∈ G.completeC → G.pr p ∈ G.Ωs →
    ContinuousAt F (z, G.pr p)
  /-- `F` is induced by `R_z` on the cover. -/
  descend : ∀ (z : G.V.K) (p : G.Mt), G.comp p ∈ G.completeC → G.pr p ∈ G.Ωs →
    F (z, G.pr p) = G.pr (G.Rw z p)

namespace RelTransJoint

variable {G} (J : G.RelTransJoint)

/-- The pairs of a parameter and the projection of a complete single-branch point. -/
def D (_J : G.RelTransJoint) : Set (G.V.K × unitAreaLocus A) :=
  {q | ∃ p : G.Mt, G.pr p = q.2 ∧ G.comp p ∈ G.completeC ∧ G.pr p ∈ G.Ωs}

theorem mem_D (z : G.V.K) (p : G.Mt) (hp : G.comp p ∈ G.completeC) (hpΩ : G.pr p ∈ G.Ωs) :
    (z, G.pr p) ∈ J.D := ⟨p, rfl, hp, hpΩ⟩

/-- The action downstairs. -/
def map : G.V.K × unitAreaLocus A → unitAreaLocus A := J.F

theorem map_of_mem {q : G.V.K × unitAreaLocus A} (_hq : q ∈ J.D) : J.map q = J.F q := rfl

theorem measurable_map : Measurable J.map := J.measurable_F

theorem continuousAt_map {q : G.V.K × unitAreaLocus A} (hq : q ∈ J.D) :
    ContinuousAt J.map q := by
  obtain ⟨z, x⟩ := q
  obtain ⟨p, hx, hp, hpΩ⟩ := hq
  obtain rfl : G.pr p = x := hx
  exact J.cont z p hp hpΩ

/-- the joint form gives the form of Lemma 7.5 for each parameter -/
def toDomain (z : G.V.K) : G.RelTransDomain (z : Fin G.V.dV → ℝ) where
  F := fun x => J.F (z, x)
  measurable_F := J.measurable_F.comp (measurable_const.prodMk measurable_id)
  cont := fun p hp hpΩ => (J.cont z p hp hpΩ).comp (f := fun x => (z, x))
    (continuous_const.prodMk continuous_id).continuousAt
  descend := fun p hp hpΩ => J.descend z p hp hpΩ

theorem toDomain_map (z : G.V.K) (x : unitAreaLocus A) :
    (J.toDomain z).map x = J.map (z, x) := rfl

end RelTransJoint

end Cover

namespace StratumInputs

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

/-- **The facts about a label used in Section 7** (the hypotheses of `h73_of_inputs`): `hU` (D: a
label is `U`-invariant, Definition 2.4); `hgood` (the good locus is conull for labels, Section 7b);
`hC` (Lemma 7.2 a.s., the points over almost every point lie on complete components); `hgen`
(Corollary 4.5, the backward averages of the label tend to `μ`, tex 2285–2286); `hexc` (D: "From
now on we discard the labels that project to the affine measure", tex 2273). -/
structure LabelFacts (η : Measure (unitAreaLocus A)) : Prop where
  hU : ∀ s : ℝ, η.map (fun y => SL2.uSL s • y) = η
  hgood : ∀ᵐ x ∂η, x ∈ I.G.good
  hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC
  hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
    (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ))
  hexc : BackwardMoments.IsExceptional id μ η

/-- **From the label downstairs to the counting lift.**  If the translation by `z ∈ K`
downstairs preserves the label `η`, then `R_z` preserves its counting lift: `z` lies in the
closed stabilizer `relStabGroup η` of Definition 7.4.

Proof: the translation by `-z` is the inverse almost everywhere (`Rw_neg_Rw`; the image of almost
every point is a single-branch point because `η` is preserved), so it preserves `η` too; then
`lift_le_lift_preimage` for `z` and for `-z`, as in `mem_relStabGroup_of_genericPair`.  Hypotheses:
`hdeck`, `J` (G); `hgood`, `hC` (see `LabelFacts`). -/
theorem mem_relStabGroup_of_map_eq (hdeck : I.G.DeckPermutesComponents)
    (J : I.G.RelTransJoint) (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (z : I.G.V.K) (hmap : η.map (fun x => J.map (z, x)) = η) :
    (z : Fin I.G.V.dV → ℝ) ∈ I.relStabGroup η := by
  have hz : (z : Fin I.G.V.dV → ℝ) ∈ I.G.V.K := z.2
  have hnz : -(z : Fin I.G.V.dV → ℝ) ∈ I.G.V.K := I.G.V.K.neg_mem hz
  obtain ⟨R1, hR1⟩ : ∃ R1 : I.G.RelTransDomain (z : Fin I.G.V.dV → ℝ),
      R1.map = fun x => J.map (z, x) := ⟨J.toDomain z, funext (J.toDomain_map z)⟩
  obtain ⟨R2⟩ : Nonempty (I.G.RelTransDomain (-(z : Fin I.G.V.dV → ℝ))) := ⟨J.toDomain (-z)⟩
  have hm1 : η.map R1.map = η := by rw [hR1]; exact hmap
  have hΩ : η I.G.Ωsᶜ = 0 :=
    measure_mono_null (t := {x | ¬ x ∈ I.G.good}) (fun x hx h => hx h.1) (ae_iff.1 hgood)
  have hΩ' : ∀ᵐ x ∂η, R1.map x ∈ I.G.Ωs := by
    have h0 : η (R1.map ⁻¹' I.G.Ωsᶜ) = 0 := by
      rw [← Measure.map_apply R1.measurable_map I.G.measurableSet_Ωs.compl, hm1]
      exact hΩ
    exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx => by simpa using hx
  have hid : R2.map ∘ R1.map =ᵐ[η] id := by
    filter_upwards [hgood, hC, hΩ'] with x hx hxC hxΩ
    obtain ⟨p0, hp0⟩ := I.G.pr_surj x hx.2
    have hc0 : I.G.comp p0 ∈ I.G.completeC := hxC p0 hp0
    have hFx : R1.map x = I.G.pr (I.G.Rw z p0) := by
      rw [← hp0]; exact R1.map_pr hc0 (by rw [hp0]; exact hx.1)
    have hc1 : I.G.comp (I.G.Rw z p0) ∈ I.G.completeC := by rw [I.G.comp_Rw]; exact hc0
    rw [Function.comp_apply, hFx, R2.map_pr hc1 (by rw [← hFx]; exact hxΩ),
      I.Rw_neg_Rw hz hc0]
    exact hp0
  have hm2 : η.map R2.map = η := by
    calc η.map R2.map = (η.map R1.map).map R2.map := by rw [hm1]
      _ = η.map (R2.map ∘ R1.map) := Measure.map_map R2.measurable_map R1.measurable_map
      _ = η.map id := Measure.map_congr hid
      _ = η := Measure.map_id
  refine ⟨hz, Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply (I.measurable_Rwc hz) hE]
  refine le_antisymm ?_ (I.lift_le_lift_preimage hdeck R1 hz η hgood hC hm1 hE)
  have h := I.lift_le_lift_preimage hdeck R2 hnz η hgood hC hm2 (I.measurable_Rwc hz hE)
  rwa [← preimage_comp, ← I.G.Rwc_add hz hnz, add_neg_cancel, I.G.Rwc_zero, preimage_id] at h

/-- **From the counting lift to the label downstairs.**  If `z` lies in the closed stabilizer
`relStabGroup η` (`R_z` preserves the counting lift of `η`), then the translation by `z`
downstairs preserves `η`.

Proof: let `T` be the Borel set of the points of the cover chosen by the section
(`sec (pr p) = p`); it meets the fiber over a good point exactly once, so the counting lift of
`pr⁻¹ B ∩ T` is `η B`.  Its preimage under `R_z` meets the fiber over almost every `x` at most
once, and only if the translate of `x` lies in `B` (`R_{-z}` is the inverse on complete
components).  Hence `η B ≤ η (F_z⁻¹ B)` for every Borel `B`, and two probability measures in this
relation are equal.  Hypotheses: `J` (G); `hgood`, `hC` (see `LabelFacts`). -/
theorem map_eq_of_mem_relStabGroup (J : I.G.RelTransJoint) (η : Measure (unitAreaLocus A))
    [IsProbabilityMeasure η] (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (z : I.G.V.K) (hzS : (z : Fin I.G.V.dV → ℝ) ∈ I.relStabGroup η) :
    η.map (fun x => J.map (z, x)) = η := by
  have hz : (z : Fin I.G.V.dV → ℝ) ∈ I.G.V.K := z.2
  obtain ⟨R1, hR1⟩ : ∃ R1 : I.G.RelTransDomain (z : Fin I.G.V.dV → ℝ),
      R1.map = fun x => J.map (z, x) := ⟨J.toDomain z, funext (J.toDomain_map z)⟩
  rw [← hR1]
  have hprob : IsProbabilityMeasure (η.map R1.map) :=
    ⟨by rw [Measure.map_apply R1.measurable_map MeasurableSet.univ, preimage_univ, measure_univ]⟩
  set T : Set I.G.Mt := {p | I.G.sec (I.G.pr p) = p} with hT
  have hTm : MeasurableSet T :=
    measurableSet_eq_fun (I.G.sec_meas.comp I.G.pr_cont.measurable) measurable_id
  have hle : η ≤ η.map R1.map := by
    refine Measure.le_iff.2 fun B hB => ?_
    have hEm : MeasurableSet (I.G.pr ⁻¹' B ∩ T) := (I.G.pr_cont.measurable hB).inter hTm
    have h1 : I.G.lift η (I.G.pr ⁻¹' B ∩ T) = η B := by
      rw [I.G.lift_apply η _ hEm, ← lintegral_indicator_one hB]
      refine lintegral_congr_ae ?_
      filter_upwards [hgood] with y hy
      by_cases hyB : y ∈ B
      · have hset : I.G.pr ⁻¹' {y} ∩ (I.G.pr ⁻¹' B ∩ T) = {I.G.sec y} := by
          ext p
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, hT, mem_ofPred_eq]
          constructor
          · rintro ⟨hp, -, hpT⟩
            rw [← hpT, hp]
          · rintro rfl
            have hps := I.G.pr_sec y hy.2
            exact ⟨hps, by rw [hps]; exact hyB, by rw [hps]⟩
        rw [hset, Set.encard_singleton, indicator_of_mem hyB]
        rfl
      · have hset : I.G.pr ⁻¹' {y} ∩ (I.G.pr ⁻¹' B ∩ T) = ∅ := by
          ext p
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]
          intro hp hpB
          rw [hp] at hpB
          exact absurd hpB hyB
        rw [hset, Set.encard_empty, indicator_of_notMem hyB]
        rfl
    have h2 : I.G.lift η (I.G.Rwc z ⁻¹' (I.G.pr ⁻¹' B ∩ T)) ≤ η (R1.map ⁻¹' B) := by
      rw [I.G.lift_apply η _ (I.measurable_Rwc hz hEm),
        ← lintegral_indicator_one (R1.measurable_map hB)]
      refine lintegral_mono_ae ?_
      filter_upwards [hgood, hC] with x hx hxC
      have hkey : ∀ p ∈ I.G.pr ⁻¹' {x} ∩ I.G.Rwc z ⁻¹' (I.G.pr ⁻¹' B ∩ T),
          R1.map x ∈ B ∧ p = I.G.Rw (-(z : Fin I.G.V.dV → ℝ)) (I.G.sec (R1.map x)) := by
        rintro p ⟨hp, hpB, hpT⟩
        rw [mem_preimage, mem_singleton_iff] at hp
        have hc : I.G.comp p ∈ I.G.completeC := hxC p hp
        have hFx : R1.map x = I.G.pr (I.G.Rw z p) := by
          rw [← hp]; exact R1.map_pr hc (by rw [hp]; exact hx.1)
        rw [I.G.Rwc_of_complete hc] at hpB hpT
        refine ⟨by rw [hFx]; exact hpB, ?_⟩
        have hpT' : I.G.sec (I.G.pr (I.G.Rw z p)) = I.G.Rw z p := hpT
        rw [hFx, hpT', I.Rw_neg_Rw hz hc]
      by_cases hxB : R1.map x ∈ B
      · rw [indicator_of_mem (show x ∈ R1.map ⁻¹' B from hxB), Pi.one_apply]
        have hcard : (I.G.pr ⁻¹' {x} ∩ I.G.Rwc z ⁻¹' (I.G.pr ⁻¹' B ∩ T)).encard ≤ 1 :=
          Set.encard_le_one_iff.2 fun a b ha hb => by rw [(hkey a ha).2, (hkey b hb).2]
        exact (ENat.toENNReal_le.2 hcard).trans_eq ENat.toENNReal_one
      · have hset : I.G.pr ⁻¹' {x} ∩ I.G.Rwc z ⁻¹' (I.G.pr ⁻¹' B ∩ T) = ∅ :=
          eq_empty_of_forall_notMem fun p hp => hxB (hkey p hp).1
        rw [hset, Set.encard_empty]
        simp
    calc η B = I.G.lift η (I.G.pr ⁻¹' B ∩ T) := h1.symm
      _ = (I.G.lift η).map (I.G.Rwc z) (I.G.pr ⁻¹' B ∩ T) := by rw [hzS.2]
      _ = I.G.lift η (I.G.Rwc z ⁻¹' (I.G.pr ⁻¹' B ∩ T)) :=
          Measure.map_apply (I.measurable_Rwc hz) hEm
      _ ≤ η (R1.map ⁻¹' B) := h2
      _ = η.map R1.map B := (Measure.map_apply R1.measurable_map hB).symm
  exact (Measure.eq_of_le_of_isProbabilityMeasure hle).symm

/-! ## The model on the stratum -/

/-- A metric of the unit-area locus (a Polish space) inducing its topology; the list model
asks a pseudo-metric space. -/
@[reducible] noncomputable def pmUAL (_I : StratumInputs 𝔐 μ) :
    PseudoMetricSpace (unitAreaLocus A) :=
  haveI := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  TopologicalSpace.pseudoMetrizableSpacePseudoMetric (unitAreaLocus A)

section Model

variable {Kn : Type} [NormedAddCommGroup Kn] [InnerProductSpace ℝ Kn]

/-- (C) **Isometric Euclidean coordinates of `K` exist**: coordinates in which the Euclidean
structure of the period coordinates, restricted to `K`, is the standard one ("the orthogonal
complement in fixed Euclidean coordinates", tex 2298; "independent Euclidean norms on the labelled
kernel", tex 1636–1638).  In these coordinates the plane `Q(η) = S(η)^⊥` of the list model is the
plane `K ⊖ S(η)` of the test objects. -/
theorem exists_eK_isom :
    ∃ eK : EuclideanSpace ℝ (Fin (Module.finrank ℝ I.G.V.K)) ≃L[ℝ] I.G.V.K,
      ∀ w, ‖WithLp.toLp 2 ((eK w : I.G.V.K) : Fin I.G.V.dV → ℝ)‖ = ‖w‖ := by
  let T : (Fin I.G.V.dV → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin I.G.V.dV) :=
    (WithLp.linearEquiv 2 ℝ (Fin I.G.V.dV → ℝ)).symm
  let e2 := T.submoduleMap I.G.V.K
  have hn : Module.finrank ℝ (I.G.V.K.map T.toLinearMap) = Module.finrank ℝ I.G.V.K :=
    LinearEquiv.finrank_map_eq T _
  let b := (stdOrthonormalBasis ℝ (I.G.V.K.map T.toLinearMap)).reindex (finCongr hn)
  refine ⟨(b.repr.symm.toLinearEquiv.trans e2.symm).toContinuousLinearEquiv, fun w => ?_⟩
  have h1 : T ((e2.symm (b.repr.symm w) : I.G.V.K) : Fin I.G.V.dV → ℝ) =
      (b.repr.symm w : EuclideanSpace ℝ (Fin I.G.V.dV)) := by
    have h2 := congrArg Subtype.val (e2.apply_symm_apply (b.repr.symm w))
    exact h2
  change ‖T ((e2.symm (b.repr.symm w) : I.G.V.K) : Fin I.G.V.dV → ℝ)‖ = ‖w‖
  rw [h1, Submodule.norm_coe, LinearIsometryEquiv.norm_map]

/-- the inclusion of the Euclidean coordinates of `K` into the period coordinates -/
noncomputable def incK (eK : Kn ≃L[ℝ] I.G.V.K) : Kn →L[ℝ] (Fin I.G.V.dV → ℝ) :=
  I.G.V.K.subtypeL.comp (eK : Kn →L[ℝ] I.G.V.K)

/-- **The closed stabilizer of a label, in the coordinates `eK`**: the preimage of
`relStabGroup η` (Definition 7.4). -/
noncomputable def StK (eK : Kn ≃L[ℝ] I.G.V.K) (η : Measure (unitAreaLocus A)) : AddSubgroup Kn :=
  (I.relStabGroup η).comap (I.incK eK).toLinearMap.toAddMonoidHom

/-- **The relative stabilizer `S(η)`, in the coordinates `eK`**: the preimage of
`relStab η` (Definition 7.4). -/
noncomputable def SK (eK : Kn ≃L[ℝ] I.G.V.K) (η : Measure (unitAreaLocus A)) : Submodule ℝ Kn :=
  (I.relStab η).comap (I.incK eK).toLinearMap

theorem mem_SK {eK : Kn ≃L[ℝ] I.G.V.K} {η : Measure (unitAreaLocus A)} {w : Kn} :
    w ∈ I.SK eK η ↔ ((eK w : I.G.V.K) : Fin I.G.V.dV → ℝ) ∈ I.relStab η := Iff.rfl

/-- `SK η` is the largest subspace of `StK η` -/
theorem SK_eq_lineal (eK : Kn ≃L[ℝ] I.G.V.K) (η : Measure (unitAreaLocus A)) :
    I.SK eK η = lineal (I.StK eK η) := by
  ext w
  change (∀ t : ℝ, t • ((eK w : I.G.V.K) : Fin I.G.V.dV → ℝ) ∈ I.relStabGroup η) ↔
    ∀ t : ℝ, ((eK (t • w) : I.G.V.K) : Fin I.G.V.dV → ℝ) ∈ I.relStabGroup η
  refine forall_congr' fun t => ?_
  rw [map_smul, Submodule.coe_smul]

theorem isClosed_StK (I7 : Sec7Inputs I.G) (eK : Kn ≃L[ℝ] I.G.V.K)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η] : IsClosed (I.StK eK η : Set Kn) :=
  (I.isClosed_relStabGroup I7 η).preimage (I.incK eK).continuous

/-- **The stabilizer of the list model is the stabilizer of the stratum** (the field `hSt`):
`w` lies in `StK η` (i.e. `R_w` preserves the counting lift of `η`, Definition 7.4 as the
development reads it) if and only if the translation by `w` downstairs preserves `η`. -/
theorem mem_StK_iff_map_eq (hdeck : I.G.DeckPermutesComponents) (J : I.G.RelTransJoint)
    (eK : Kn ≃L[ℝ] I.G.V.K) (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) (w : Kn) :
    w ∈ I.StK eK η ↔ η.map (fun x => J.map (eK w, x)) = η :=
  ⟨fun h => I.map_eq_of_mem_relStabGroup J η hgood hC (eK w) h,
    fun h => I.mem_relStabGroup_of_map_eq hdeck J η hgood hC (eK w) h⟩

/-- **Joint continuity at almost every point** (`hRc`; "joint continuity at its complete
points, which form a set of full measure", tex 2338–2339): for a measure carried by the good
locus whose points have complete components. -/
theorem ae_continuousAt_relMap (J : I.G.RelTransJoint) (eK : Kn ≃L[ℝ] I.G.V.K)
    (η : Measure (unitAreaLocus A)) (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) (w : Kn) :
    ∀ᵐ p ∂η, ContinuousAt (fun x : Kn × unitAreaLocus A => J.map (eK x.1, x.2)) (w, p) := by
  filter_upwards [hgood, hC] with x hx hxC
  obtain ⟨p0, rfl⟩ := I.G.pr_surj x hx.2
  have hmem : (eK w, I.G.pr p0) ∈ J.D := J.mem_D (eK w) p0 (hxC p0 rfl) hx.1
  have h1 : ContinuousAt J.map (eK w, I.G.pr p0) := J.continuousAt_map hmem
  have h2 : Continuous fun x : Kn × unitAreaLocus A => ((eK x.1 : I.G.V.K), x.2) :=
    (eK.continuous.comp continuous_fst).prodMk continuous_snd
  exact ContinuousAt.comp (g := J.map)
    (f := fun x : Kn × unitAreaLocus A => ((eK x.1 : I.G.V.K), x.2)) h1 h2.continuousAt

/-- **Lemma 7.3 in the form of the list model** (`h73`): for a label with the facts
`LabelFacts`, a map `a_q R_w` downstairs that preserves the label has `q = 0`
(`h73_of_inputs`). -/
theorem q_eq_zero_of_map_eq (hdeck : I.G.DeckPermutesComponents)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (J : I.G.RelTransJoint)
    (eK : Kn ≃L[ℝ] I.G.V.K) (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    (hη : I.LabelFacts η) (q : ℝ) (w : Kn)
    (h : η.map (fun y => SL2.aSL q • J.map (eK w, y)) = η) : q = 0 := by
  by_contra hq
  refine I.h73_of_inputs hdeck hμ herg η hη.hU hη.hgood hη.hC hη.hgen hη.hexc q hq _ (eK w).2
    (J.toDomain (eK w)) ?_
  have hfun : (J.toDomain (eK w)).map = fun x => J.map (eK w, x) :=
    funext (J.toDomain_map _)
  rw [hfun]
  exact h

variable [FiniteDimensional ℝ Kn]

/-- **Definition 7.4 in the form of the list model** (`hS`): the plane `S(η)` is the identity
component of the closed stabilizer.  Hypothesis `I7` (G, for closedness of the stabilizer). -/
theorem SK_eq_connectedComponentIn (I7 : Sec7Inputs I.G) (eK : Kn ≃L[ℝ] I.G.V.K)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η] :
    (I.SK eK η : Set Kn) = connectedComponentIn (I.StK eK η : Set Kn) 0 := by
  rw [I.SK_eq_lineal]
  exact lineal_eq_connectedComponentIn _ (I.isClosed_StK I7 eK η)

variable [MeasurableSpace Kn] [BorelSpace Kn]

omit [FiniteDimensional ℝ Kn] in
/-- joint measurability of the translation downstairs in the coordinates `eK` (`hRm`) -/
theorem measurable_relMap (J : I.G.RelTransJoint) (eK : Kn ≃L[ℝ] I.G.V.K) :
    Measurable fun x : Kn × unitAreaLocus A => J.map (eK x.1, x.2) :=
  J.measurable_map.comp ((eK.continuous.measurable.comp measurable_fst).prodMk measurable_snd)

/-- **The list model of Lemma 7.6 on the stratum.**  The space is the unit-area locus, the
translations are those of `J` in the coordinates `eK`, the flows are the horocycle and geodesic
flows, the stabilizer is `StK` (the preimage of `relStabGroup`) and the plane is `SK` (the
preimage of `relStab`).

**Proved here** (fields of `RelDisp76G`): `hRm` (`measurable_relMap`), `hSt`
(`mem_StK_iff_map_eq`), `hRc` (`ae_continuousAt_relMap`), `hS`
(`SK_eq_connectedComponentIn`), `hu`, `ha`, `ha0`, `h73` (`q_eq_zero_of_map_eq`, Lemma 7.3).

**Hypotheses**, none of which depends on a stage or a visit:
* `I7`, `hdeck`, `J` (G): `Sec7Inputs`, `DeckPermutesComponents`, `RelTransJoint`.
* `hμ`, `herg` (D): `μ` is affine and ergodic (the statement of Theorem 1.10).
* `eK` (C): Euclidean coordinates of `K` (tex 2298; linear algebra).
* `C`, `hC`, `hCc` (C): "Take a compact set of generic points with their exceptional labels" (tex
  2321): the compact (closed) set of labels.
* `hlab`: every label of the compact set has the facts `LabelFacts` (`U`-invariant, carried by the
  good locus and by complete components, backward averages tending to `μ`, exceptional). The prover
  must choose `C` so that this holds for **all** its elements, limits included; this is the case
  when `C` is the image of a compact set of points on which the label map is continuous and which
  lies in the full-measure set where the label has these facts.
* `hQ` (C + D): the planes `Q(η) = S(η)ᗮ` vary upper semicontinuously on the compact set ("pass to
  convergent labels, planes", tex 2335–2336; by Lusin for the measurable map `η ↦ S(η)`, tex
  2302–2304, at fixed `s = dim S`).
* `E`, `l`, `W`, `B`, `hB`, `hWB`, `hWQ` (D/G): the error levels and the possible parameters
  `(q, z)` of a label at an error level, in a fixed compact set with `z ∈ Q(η)` ("a parameter
  `(q, z)` lies in a fixed compact set with `z ∈ Q`", tex 2322–2323; at the stage
  `(-log Ω(x,y'), Γ_j(Hx/d))`, tex 4828–4833, `Γ_j : V → Q`, tex 4795–4798).
* `hlimG` (G, tex 2321–2325, 4809–4815): "as the comparison errors tend to zero, every limiting
  pair satisfies `Y' = a_q R_z Y` in limiting coordinates": a point `y` such that `y` and
  `a_q R_z y` are positive-time generic for the limiting label, with the conjugation of the
  horocycle orbit of `y` ("it conjugates `U` to itself with a constant change of time", tex
  2315–2316). It asserts neither that `a_q R_z` preserves the label (Lemma 7.5, applied in Lean:
  `RelDisp76G.hlim`), nor `q = 0` (Lemma 7.3, `h73`), nor the lists (Lemma 7.6,
  `RelDisp76.exists_lists`).
* `lbl`, `par`, `hpar`, `crd`, `hcrd` (D): the label and the parameter of a row, coordinates of
  `Q`. -/
noncomputable def relDisp76S
    (I7 : Sec7Inputs I.G) (hdeck : I.G.DeckPermutesComponents)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (J : I.G.RelTransJoint) (eK : Kn ≃L[ℝ] I.G.V.K)
    (C : Set (ProbabilityMeasure (unitAreaLocus A))) (hC : IsCompact C) (hCc : IsClosed C)
    (hlab : ∀ η ∈ C, I.LabelFacts (η : Measure (unitAreaLocus A)))
    (hQ : ∀ (η : ℕ → ProbabilityMeasure (unitAreaLocus A))
      (η₀ : ProbabilityMeasure (unitAreaLocus A)) (v : ℕ → Kn) (v₀ : Kn),
      (∀ n, η n ∈ C) → η₀ ∈ C → Tendsto η atTop (𝓝 η₀) → Tendsto v atTop (𝓝 v₀) →
      (∀ n, v n ∈ (I.SK eK (η n : Measure (unitAreaLocus A)))ᗮ) →
      v₀ ∈ (I.SK eK (η₀ : Measure (unitAreaLocus A)))ᗮ)
    {E : Type} (l : Filter E) [l.IsCountablyGenerated]
    (W : E → ProbabilityMeasure (unitAreaLocus A) → Set (ℝ × Kn)) (B : Set (ℝ × Kn))
    (hB : IsCompact B) (hWB : ∀ e, ∀ η ∈ C, W e η ⊆ B)
    (hWQ : ∀ e, ∀ η ∈ C, ∀ p ∈ W e η, p.2 ∈ (I.SK eK (η : Measure (unitAreaLocus A)))ᗮ)
    (hlimG : ∀ (e : ℕ → E) (η : ℕ → ProbabilityMeasure (unitAreaLocus A)) (p : ℕ → ℝ × Kn)
      (η₀ : ProbabilityMeasure (unitAreaLocus A)) (p₀ : ℝ × Kn), Tendsto e atTop l →
      (∀ n, η n ∈ C) → (∀ n, p n ∈ W (e n) (η n)) → Tendsto η atTop (𝓝 η₀) →
      Tendsto p atTop (𝓝 p₀) →
      ∃ (y : unitAreaLocus A) (c : ℝ), 0 < c ∧
        (∀ s : ℝ, SL2.aSL p₀.1 • J.map (eK p₀.2, SL2.uSL s • y) =
          SL2.uSL (c * s) • (SL2.aSL p₀.1 • J.map (eK p₀.2, y))) ∧
        (∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
          (∫ s in (0 : ℝ)..T, f (SL2.uSL s • y)) / T) atTop
          (𝓝 (∫ x, f x ∂(η₀ : Measure (unitAreaLocus A))))) ∧
        (∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
          (∫ s in (0 : ℝ)..T, f (SL2.uSL s • (SL2.aSL p₀.1 • J.map (eK p₀.2, y)))) / T) atTop
          (𝓝 (∫ x, f x ∂(η₀ : Measure (unitAreaLocus A))))))
    {Dat : Type} {pc k : ℕ} (lbl : Dat → ProbabilityMeasure (unitAreaLocus A))
    (par : Dat → (Fin (pc + 1) → ℝ) → ℝ × Kn) (hpar : ∀ w, Measurable (par w))
    (crd : Dat → Kn →L[ℝ] (Fin k → ℝ)) (hcrd : ∀ w z, ‖crd w z‖ ≤ ‖z‖) :
    RelLists76.RelDisp76G Dat pc k where
  Z := unitAreaLocus A
  pZ := I.pmUAL
  sZ := (inferInstance : TopologicalSpace.SeparableSpace (unitAreaLocus A))
  mZ := inferInstance
  bZ := (inferInstance : BorelSpace (unitAreaLocus A))
  Kn := Kn
  R := fun w x => J.map (eK w, x)
  hRm := I.measurable_relMap J eK
  C := C
  hC := hC
  hCc := hCc
  St := fun η => I.StK eK (η : Measure (unitAreaLocus A))
  hSt := fun η hη w => I.mem_StK_iff_map_eq hdeck J eK _ (hlab η hη).hgood (hlab η hη).hC w
  hRc := fun η hη w => I.ae_continuousAt_relMap J eK _ (hlab η hη).hgood (hlab η hη).hC w
  S := fun η => I.SK eK (η : Measure (unitAreaLocus A))
  hS := fun η _ => I.SK_eq_connectedComponentIn I7 eK _
  hQ := hQ
  E := E
  l := l
  W := W
  B := B
  hB := hB
  hWB := hWB
  hWQ := hWQ
  u := fun s y => SL2.uSL s • y
  hu := fun _ => (SL2.continuous_uSL.smul continuous_const).measurable
  a := fun q y => SL2.aSL q • y
  ha := fun q => continuous_const_smul (SL2.aSL q)
  ha0 := fun y => by rw [SL2.aSL_zero, one_smul]
  h73 := fun η hη q z h => I.q_eq_zero_of_map_eq hdeck hμ herg J eK _ (hlab η hη) q z h
  hlimG := hlimG
  lbl := lbl
  par := par
  hpar := hpar
  crd := crd
  hcrd := hcrd

end Model

/-! ## The inputs of the model in bundled form (for the relative builder) -/

include hS in
/-- **A compact set of labels is closed**: the unit-area locus is Polish
(`Labels.polishSpace_unitAreaLocus`), so the topology of convergence in distribution on its
probability measures is Hausdorff (`ProbabilityMeasure.t2Space`). -/
theorem isClosed_labels_of_isCompact {C : Set (ProbabilityMeasure (unitAreaLocus A))}
    (hC : IsCompact C) : IsClosed C := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  exact hC.isClosed

/-- **The stage-independent inputs of the list model on the stratum.**
* `I7`, `hdeck` (G): `Sec7Inputs`, `DeckPermutesComponents` (already hypotheses of the main
  theorem);
* `hμ`, `herg` (D): `μ` is affine and ergodic (the statement of Theorem 1.10);
* `J` (G): the relative translation downstairs, jointly continuous on an open domain
  (`Cover.RelTransJoint`, tex 2266–2268, 2338–2341); it gives the input `RelTransDomain` of
  Lemma 7.5 for every parameter (`RelTransJoint.toDomain`);
* `dk`, `eK` (C): Euclidean coordinates of `K` (tex 2298); `heK`: they are isometric for the
  Euclidean structure of the period coordinates, so that the plane `S(η)^⊥` of the list model is
  the plane `Q = K ⊖ S(η)` of the test objects (`RelModelIn.mem_orth_iff`); they exist,
  `exists_eK_isom`. -/
structure RelModelIn where
  I7 : Sec7Inputs I.G
  hdeck : I.G.DeckPermutesComponents
  hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ
  herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ
  J : I.G.RelTransJoint
  dk : ℕ
  eK : EuclideanSpace ℝ (Fin dk) ≃L[ℝ] I.G.V.K
  heK : ∀ w, ‖WithLp.toLp 2 ((eK w : I.G.V.K) : Fin I.G.V.dV → ℝ)‖ = ‖w‖

open scoped InnerProductSpace in
variable {I} in
/-- **The plane of the list model is the orthogonal complement of `S(η)` in `K` for the Euclidean
structure of the period coordinates** (tex 2298; the structure in which the test objects take
`Q = K ⊖ S`, `StageGraphObjs.relQnat`). -/
theorem RelModelIn.mem_orth_iff (F : I.RelModelIn) (η : Measure (unitAreaLocus A))
    (w : EuclideanSpace ℝ (Fin F.dk)) :
    w ∈ (I.SK F.eK η)ᗮ ↔ ∀ v ∈ I.G.V.K, v ∈ I.relStab η →
      ⟪WithLp.toLp 2 v, WithLp.toLp 2 ((F.eK w : I.G.V.K) : Fin I.G.V.dV → ℝ)⟫_ℝ = 0 := by
  let L : EuclideanSpace ℝ (Fin F.dk) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin I.G.V.dV) :=
    { toLinearMap := (WithLp.linearEquiv 2 ℝ (Fin I.G.V.dV → ℝ)).symm.toLinearMap ∘ₗ
        I.G.V.K.subtype ∘ₗ F.eK.toLinearEquiv.toLinearMap
      norm_map' := F.heK }
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h v hv hS
    have h1 := h (F.eK.symm ⟨v, hv⟩) (by
      rw [mem_SK, F.eK.apply_symm_apply]; exact hS)
    rw [← L.inner_map_map] at h1
    have h2 : L (F.eK.symm ⟨v, hv⟩) = WithLp.toLp 2 v := by
      change WithLp.toLp 2 ((F.eK (F.eK.symm ⟨v, hv⟩) : I.G.V.K) : Fin I.G.V.dV → ℝ) = _
      rw [F.eK.apply_symm_apply]
    rw [h2] at h1
    exact h1
  · intro h u hu
    rw [← L.inner_map_map]
    exact h _ (F.eK u).2 hu

/-- **The data of the list model of Lemma 7.6 for one family of rows on the stratum** (the
hypotheses of `relDisp76S` that are not stage-independent inputs; classes and tex lines in the
docstring of `relDisp76S`): the compact set of labels `C` (C) with the label facts `hlab` and the
semicontinuity of the planes `hQ` (C + D); the error levels `E`, `l` and the **raw** sets of
possible parameters `W₀` (D), the compact set `B`, `hB` (C); the limit relation `hlimG` (G, tex
2321–2325, 4809–4815), asked for the parameters of `W₀` that lie in `B` and have their second
component in `Q(η) = S(η)^⊥`; the label, the parameter and the coordinates of a row `lbl`, `par`,
`hpar`, `crd`, `hcrd` (D).  The stabilizer and the plane are **not** data: they are those of the
stratum (`StK`, `SK`).  The closedness of `C` (the input `hCc` of `relDisp76S`) is **not** asked:
it is derived from the compactness (`isClosed_labels_of_isCompact`). The sets of possible
parameters of the model are **defined** as `W e η = W₀ e η ∩ B ∩ (ℝ × Q(η))`
(`RelModelData.W`), so the properties `hWB` ("a parameter `(q, z)` lies in a fixed compact set",
tex 2323; "`‖z‖ = O(c)`", tex 4842) and `hWQ` ("with `z ∈ Q`", tex 2323; "`Γ_j : V → Q`", tex
4795–4798) hold by construction (`RelModelData.hWB`, `RelModelData.hWQ`).  The content of these two
properties is carried by the retention: the parameters of the retained rows are asked to be in
`W e`
(`RelFcInL.hGdU`,
`RelFcIn0.hGd0`, first part), so rows with a parameter outside `B` or outside `Q` are not retained
and are charged in the averaged cost `hlateA`. -/
structure RelModelData (F : I.RelModelIn) (Dat : Type) (pc k : ℕ) where
  C : Set (ProbabilityMeasure (unitAreaLocus A))
  hC : IsCompact C
  hlab : ∀ η ∈ C, I.LabelFacts (η : Measure (unitAreaLocus A))
  hQ : ∀ (η : ℕ → ProbabilityMeasure (unitAreaLocus A))
    (η₀ : ProbabilityMeasure (unitAreaLocus A)) (v : ℕ → EuclideanSpace ℝ (Fin F.dk))
    (v₀ : EuclideanSpace ℝ (Fin F.dk)),
    (∀ n, η n ∈ C) → η₀ ∈ C → Tendsto η atTop (𝓝 η₀) → Tendsto v atTop (𝓝 v₀) →
    (∀ n, v n ∈ (I.SK F.eK (η n : Measure (unitAreaLocus A)))ᗮ) →
    v₀ ∈ (I.SK F.eK (η₀ : Measure (unitAreaLocus A)))ᗮ
  E : Type
  l : Filter E
  [cl : l.IsCountablyGenerated]
  W₀ : E → ProbabilityMeasure (unitAreaLocus A) → Set (ℝ × EuclideanSpace ℝ (Fin F.dk))
  B : Set (ℝ × EuclideanSpace ℝ (Fin F.dk))
  hB : IsCompact B
  hlimG : ∀ (e : ℕ → E) (η : ℕ → ProbabilityMeasure (unitAreaLocus A))
    (p : ℕ → ℝ × EuclideanSpace ℝ (Fin F.dk)) (η₀ : ProbabilityMeasure (unitAreaLocus A))
    (p₀ : ℝ × EuclideanSpace ℝ (Fin F.dk)), Tendsto e atTop l →
    (∀ n, η n ∈ C) →
    (∀ n, p n ∈ (W₀ (e n) (η n) ∩ B) ∩
      {q | q.2 ∈ (I.SK F.eK (η n : Measure (unitAreaLocus A)))ᗮ}) →
    Tendsto η atTop (𝓝 η₀) →
    Tendsto p atTop (𝓝 p₀) →
    ∃ (y : unitAreaLocus A) (c : ℝ), 0 < c ∧
      (∀ s : ℝ, SL2.aSL p₀.1 • F.J.map (F.eK p₀.2, SL2.uSL s • y) =
        SL2.uSL (c * s) • (SL2.aSL p₀.1 • F.J.map (F.eK p₀.2, y))) ∧
      (∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
        (∫ s in (0 : ℝ)..T, f (SL2.uSL s • y)) / T) atTop
        (𝓝 (∫ x, f x ∂(η₀ : Measure (unitAreaLocus A))))) ∧
      (∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
        (∫ s in (0 : ℝ)..T, f (SL2.uSL s • (SL2.aSL p₀.1 • F.J.map (F.eK p₀.2, y)))) / T)
        atTop (𝓝 (∫ x, f x ∂(η₀ : Measure (unitAreaLocus A)))))
  lbl : Dat → ProbabilityMeasure (unitAreaLocus A)
  par : Dat → (Fin (pc + 1) → ℝ) → ℝ × EuclideanSpace ℝ (Fin F.dk)
  hpar : ∀ w, Measurable (par w)
  crd : Dat → EuclideanSpace ℝ (Fin F.dk) →L[ℝ] (Fin k → ℝ)
  hcrd : ∀ w z, ‖crd w z‖ ≤ ‖z‖

attribute [instance] RelModelData.cl

variable {I} in
/-- **the sets of possible parameters of the model**: the raw sets cut down to the compact set `B`
and to the parameters with second component in `Q(η) = S(η)^⊥` -/
def RelModelData.W {F : I.RelModelIn} {Dat : Type} {pc k : ℕ} (D : I.RelModelData F Dat pc k)
    (e : D.E) (η : ProbabilityMeasure (unitAreaLocus A)) :
    Set (ℝ × EuclideanSpace ℝ (Fin F.dk)) :=
  (D.W₀ e η ∩ D.B) ∩ {q | q.2 ∈ (I.SK F.eK (η : Measure (unitAreaLocus A)))ᗮ}

variable {I} in
/-- the possible parameters lie in `B`, by construction -/
theorem RelModelData.hWB {F : I.RelModelIn} {Dat : Type} {pc k : ℕ}
    (D : I.RelModelData F Dat pc k) : ∀ e, ∀ η ∈ D.C, D.W e η ⊆ D.B :=
  fun _ _ _ _ hp => hp.1.2

variable {I} in
/-- the possible parameters have their second component in `Q(η)`, by construction -/
theorem RelModelData.hWQ {F : I.RelModelIn} {Dat : Type} {pc k : ℕ}
    (D : I.RelModelData F Dat pc k) : ∀ e, ∀ η ∈ D.C, ∀ p ∈ D.W e η,
      p.2 ∈ (I.SK F.eK (η : Measure (unitAreaLocus A)))ᗮ :=
  fun _ _ _ _ hp => hp.2

variable {I} in
/-- **the list model of Lemma 7.6 on the stratum** built from the bundled inputs
(`relDisp76S`): its stabilizer is `StK` and its plane is `SK` -/
noncomputable def RelModelData.model {F : I.RelModelIn} {Dat : Type} {pc k : ℕ}
    (D : I.RelModelData F Dat pc k) : RelLists76.RelDisp76G Dat pc k :=
  I.relDisp76S F.I7 F.hdeck F.hμ F.herg F.J F.eK D.C D.hC
    (isClosed_labels_of_isCompact (g := g) (κ := κ) D.hC) D.hlab D.hQ D.l D.W D.B D.hB
    D.hWB D.hWQ D.hlimG D.lbl D.par D.hpar D.crd D.hcrd

/-- **The stage-independent inputs of the list model from the hypotheses of the main theorem**
(`Thm18.backward_moment_criterion_top38`): `I7`, `hdeck`, `J` (G) and `hμ`, `herg` (D) are
hypotheses there; the Euclidean coordinates of `K` (C, tex 2298) are chosen once, isometric
(`exists_eK_isom`), in dimension `dim K`. -/
noncomputable def relModelInOf (I7 : Sec7Inputs I.G) (hdeck : I.G.DeckPermutesComponents)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (J : I.G.RelTransJoint) :
    I.RelModelIn :=
  ⟨I7, hdeck, hμ, herg, J, _, I.exists_eK_isom.choose, I.exists_eK_isom.choose_spec⟩

end StratumInputs

end Thm18

end RationalBilliards
