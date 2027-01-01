/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec09_Lemma92

/-!
# Convention 7.1, Lemma 7.2 (complete leaves) and Lemma 7.7 (independence of the weight)

For every orbit closure of every stratum (`Setting`) and, in Lemma 7.2, every measure `ν` with the
hypotheses of Theorem 1.10 (`Setting.Initial`), with no further premise:

* `Setting.convention_7_1`, `Setting.convention_7_1_lift` (tex 2191–2198): the continuation rule;
* `Setting.IsLeafMap`, `Setting.lemma_7_2` (tex 2206–2217): complete leaves;
* `WeightDisint`, `lemma_7_7_weight`, `lemma_7_7_iso` (tex 2375–2392): formula (7.1) for a
  weight, and the change of the weight; `Setting.lemma_7_7_deck`, `Setting.lemma_7_7_flow`:
  deck changes and diagonal transport (tex 2388–2392); `Setting.exists_weightDisint`: the data
  exist.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10

/-! ### Lemma 7.7 for an arbitrary partition -/

section Weight

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]

/-- (D) **Formula (7.1) for the weight `w`** (tex 2369–2378): "choose a strictly positive Borel
weight `w` with `∫ w dm = 1` … Disintegrate `wm` over `b`, with transverse probability measure `β`
and conditional probability measures `p_b`. Then `m = ∫ m_b dβ(b)`, `m_b = w⁻¹ p_b`."

`π x` is the datum `b` of the point `x`, and `κ b` is the unweighted measure `m_b`: it is carried by
the class of `b`, `m = ∫ κ_b dβ(b)`, and `β` is the image of `w m`.  That `p_b = w κ_b` is a
probability measure for almost every `b` follows (`WeightDisint.lintegral_eq_one`). -/
structure WeightDisint (m : Measure X) (π : X → B) (w : X → ℝ≥0∞) (β : Measure B)
    (κ : B → Measure X) : Prop where
  meas : Measurable w
  pos : ∀ x, w x ≠ 0
  fin : ∀ x, w x ≠ ∞
  one : ∫⁻ x, w x ∂m = 1
  base : β = (m.withDensity w).map π
  dis : IsFiberDisintegration m π β κ

variable {m : Measure X} {π : X → B} {w w' : X → ℝ≥0∞} {β β' : Measure B} {κ κ' : B → Measure X}

/-- the leaves integrate a second weight to a density of its image measure -/
theorem withDensity_leaf (h : WeightDisint m π w β κ) (hw' : Measurable w') :
    (m.withDensity w').map π = β.withDensity fun b => ∫⁻ x, w' x ∂(κ b) := by
  refine Measure.ext fun E hE => ?_
  have hπ := h.dis.measurable_proj
  rw [Measure.map_apply hπ hE, withDensity_apply _ (hπ hE), withDensity_apply _ hE]
  have h1 := h.dis.setLIntegral_eq hw' MeasurableSet.univ hE
  simpa only [univ_inter, Measure.restrict_univ] using h1

/-- `p_b = w m_b` is a probability measure for almost every `b` (tex 2375–2377) -/
theorem WeightDisint.lintegral_eq_one (h : WeightDisint m π w β κ) :
    ∀ᵐ b ∂β, ∫⁻ x, w x ∂(κ b) = 1 := by
  have hc : Measurable fun b => ∫⁻ x, w x ∂(κ b) :=
    (Measure.measurable_lintegral h.meas).comp h.dis.measurable_kappa
  have : IsFiniteMeasure β := ⟨by
    rw [h.base, Measure.map_apply h.dis.measurable_proj MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h.one]
    exact ENNReal.one_lt_top⟩
  have h1 : β.withDensity (fun b => ∫⁻ x, w x ∂(κ b)) = β.withDensity 1 := by
    rw [withDensity_one, ← withDensity_leaf h h.meas, ← h.base]
  exact (withDensity_eq_iff_of_sigmaFinite hc.aemeasurable aemeasurable_const).1 h1

/-- the constant `c(b)` lies in `(0, ∞)` for almost every `b` -/
theorem WeightDisint.density_pos (h : WeightDisint m π w β κ) (hw' : Measurable w')
    (hpos : ∀ x, w' x ≠ 0) (h1 : ∫⁻ x, w' x ∂m = 1) :
    ∀ᵐ b ∂β, ∫⁻ x, w' x ∂(κ b) ≠ 0 ∧ ∫⁻ x, w' x ∂(κ b) ≠ ∞ := by
  have hc : Measurable fun b => ∫⁻ x, w' x ∂(κ b) :=
    (Measure.measurable_lintegral hw').comp h.dis.measurable_kappa
  have htop : ∀ᵐ b ∂β, ∫⁻ x, w' x ∂(κ b) < ∞ :=
    ae_lt_top hc (by rw [← h.dis.lintegral_eq hw', h1]; exact ENNReal.one_ne_top)
  filter_upwards [h.lintegral_eq_one, htop] with b hb hb'
  refine ⟨fun h0 => ?_, hb'.ne⟩
  rw [lintegral_eq_zero_iff hw'] at h0
  have h2 : ∀ᵐ x ∂(κ b), w x = 0 := h0.mono fun x hx => absurd hx (hpos x)
  rw [lintegral_congr_ae h2, lintegral_zero] at hb
  exact zero_ne_one hb

variable [MeasurableSpace.CountablyGenerated X] in
/-- **Lemma 7.7 (Independence of the weight), first sentence** (tex 2383–2386): "For a second weight
`w̃` the transverse measure changes by the density `c(b) = ∫ w̃ dm_b ∈ (0, ∞)` almost everywhere,
and the new unweighted conditional measure is `m_b / c(b)`."

For any measure on a countably generated space and any measurable partition map `π`. -/
theorem lemma_7_7_weight (h : WeightDisint m π w β κ) (h' : WeightDisint m π w' β' κ') :
    (∀ᵐ b ∂β, ∫⁻ x, w' x ∂(κ b) ≠ 0 ∧ ∫⁻ x, w' x ∂(κ b) ≠ ∞) ∧
    β' = β.withDensity (fun b => ∫⁻ x, w' x ∂(κ b)) ∧
    ∀ᵐ b ∂β, κ' b = (∫⁻ x, w' x ∂(κ b))⁻¹ • κ b := by
  have hc : Measurable fun b => ∫⁻ x, w' x ∂(κ b) :=
    (Measure.measurable_lintegral h'.meas).comp h.dis.measurable_kappa
  have h1 := h.density_pos h'.meas h'.pos h'.one
  have h2 : β' = β.withDensity (fun b => ∫⁻ x, w' x ∂(κ b)) := by
    rw [h'.base, withDensity_leaf h h'.meas]
  refine ⟨h1, h2, ?_⟩
  have h3 := Centered.ae_eq_smul_of_disint h'.dis h.dis h.meas h.pos h.fin
    (by rw [h.one]; exact ENNReal.one_ne_top)
  have h4 := h3.and h'.lintegral_eq_one
  rw [h2, ae_withDensity_iff hc] at h4
  filter_upwards [h1, h4] with b hb hb'
  obtain ⟨⟨r, hr⟩, h5⟩ := hb' hb.1
  rw [hr, lintegral_smul_measure, smul_eq_mul] at h5
  rw [hr, ENNReal.eq_inv_of_mul_eq_one_left h5]

variable [MeasurableSpace.CountablyGenerated X] [MeasurableEq B] in
/-- **Lemma 7.7, second sentence** (tex 2386–2388): "The same holds for a Borel isomorphism taking
the measure to a new measure and the partition bijectively to a new partition."

`T` is the isomorphism, `m.map T` the new measure, and `T` carries the class `b` onto the class
`φ b`, with inverse `ψ`: `π (T x) = φ (π x)` and `π x = ψ (π (T x))` at almost every point, for
measurable `φ`, `ψ`.  With `c(b) = ∫ w̃ ∘ T dm_b`: the new transverse measure is the image under `φ`
of `c β`, and the new unweighted measure at `φ b` is `T_* m_b / c(b)`, at the datum `b = π x` of
almost every point `x`. -/
theorem lemma_7_7_iso (T : X ≃ᵐ X) {φ ψ : B → B} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hTφ : ∀ᵐ x ∂m, π (T x) = φ (π x)) (hTψ : ∀ᵐ x ∂m, π x = ψ (π (T x)))
    (h : WeightDisint m π w β κ) (h' : WeightDisint (m.map T) π w' β' κ') :
    (∀ᵐ b ∂β, ∫⁻ x, w' (T x) ∂(κ b) ≠ 0 ∧ ∫⁻ x, w' (T x) ∂(κ b) ≠ ∞) ∧
    β' = (β.withDensity fun b => ∫⁻ x, w' (T x) ∂(κ b)).map φ ∧
    ∀ᵐ x ∂m, κ' (π (T x)) = (∫⁻ y, w' (T y) ∂(κ (π x)))⁻¹ • (κ (π x)).map T := by
  have hw' : Measurable fun x => w' (T x) := h'.meas.comp T.measurable
  have h1 : ∫⁻ x, w' (T x) ∂m = 1 := by rw [← lintegral_map h'.meas T.measurable, h'.one]
  refine ⟨h.density_pos hw' (fun x => h'.pos _) h1, ?_, ?_⟩
  · refine Measure.ext fun E hE => ?_
    have hπ := h.dis.measurable_proj
    rw [h'.base, Measure.map_apply hπ hE, withDensity_apply _ (hπ hE), Measure.map_apply hφ hE,
      ← withDensity_leaf h hw', Measure.map_apply hπ (hφ hE), withDensity_apply _ (hπ (hφ hE)),
      setLIntegral_map (hπ hE) h'.meas T.measurable]
    refine setLIntegral_congr ?_
    filter_upwards [hTφ] with x hx
    change π (T x) ∈ E ↔ φ (π x) ∈ E
    rw [hx]
  · have h2 := MixedLeaf.ae_leaf_map_eq_smul h.dis T.measurable T.symm.measurable
      (fun y => T.symm_apply_apply y) h'.dis hφ hψ hTφ hTψ h'.meas h'.pos h'.fin
      (by rw [h'.one]; exact ENNReal.one_ne_top)
    have h3 : ∀ᵐ x ∂m, ∫⁻ y, w' y ∂(κ' (π (T x))) = 1 :=
      ae_of_ae_map T.measurable.aemeasurable (F77.ae_comp_of_ae_base h'.dis h'.lintegral_eq_one)
    filter_upwards [h2, h3] with x ⟨r, _, _, hr⟩ h4
    rw [hr, lintegral_smul_measure, smul_eq_mul, lintegral_map h'.meas T.measurable] at h4
    rw [hr, ENNReal.eq_inv_of_mul_eq_one_left h4]

end Weight

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-! ### Convention 7.1 -/

/-- **Convention 7.1 (Continuation rule)** (tex 2191–2198): "If a straight segment, or another
prescribed path, in a starting chart has developed images strictly inside the enlarged terminal
chart with the original flat matrix, then it stays in that chart with this matrix. Otherwise, follow
the path to its first exit, using the inverse chart on the closed inner region."

`σ` is the path in the marked cover (the image of the prescribed path under the flow), `O` the
enlarged terminal chart (an open set on which the developing map is injective), `K ⊂ O` its closed
inner region.  Charts of `M` with a flat matrix are the deck translates of charts of the marked
cover, so the matrix is part of the choice of `O`.  If the path starts in `K` and its developed
image stays in the developed image of `K` up to the time `t₀`, then the path stays in `K` up to
`t₀`, and it is the inverse chart applied to the developed path.  With `t₀ = 1` this is the first
sentence; with `t₀` the first exit of the developed path it is the second.

The statement is on the area-one locus; the remark on the cone (tex 2196–2198) is
`Setting.convention_7_1_cone` (`Statements/Sec07_Convention71_Cone`). -/
theorem convention_7_1 {O K : Set S.I.G.Mt} (hO : IsOpen O) (hinj : InjOn S.I.G.dev O)
    (hK : IsCompact K) (hKO : K ⊆ O) {σ : ℝ → S.I.G.Mt} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hσ : ContinuousOn σ (Icc 0 t₀)) (h0 : σ 0 ∈ K)
    (hdev : ∀ t ∈ Icc 0 t₀, S.I.G.dev (σ t) ∈ S.I.G.dev '' K) :
    ∀ t ∈ Icc 0 t₀, σ t ∈ K ∧ ∀ p ∈ O, S.I.G.dev p = S.I.G.dev (σ t) → σ t = p := by
  have key : Icc 0 t₀ ⊆ σ ⁻¹' K := by
    have hU : ∀ t ∈ Icc 0 t₀, σ t ∈ O → σ t ∈ K := fun t ht h => by
      obtain ⟨k, hk, hkd⟩ := hdev t ht
      rwa [← hinj (hKO hk) h hkd]
    have hpre : IsPreconnected (Icc (0 : ℝ) t₀) := isPreconnected_Icc
    have him : IsPreconnected (σ '' Icc 0 t₀) := hpre.image σ hσ
    have h1 : σ '' Icc 0 t₀ ⊆ O := by
      refine (isPreconnected_iff_subset_of_disjoint.1 him O Kᶜ hO hK.isClosed.isOpen_compl
        (fun p _ => ?_) ?_).resolve_right fun h => h ⟨0, ⟨le_rfl, ht₀⟩, rfl⟩ h0
      · by_cases hp : p ∈ K
        exacts [Or.inl (hKO hp), Or.inr hp]
      · refine eq_empty_of_forall_notMem ?_
        rintro _ ⟨⟨t, ht, rfl⟩, h2, h3⟩
        exact h3 (hU t ht h2)
    exact fun t ht => hU t ht (h1 ⟨t, ht, rfl⟩)
  exact fun t ht => ⟨key ht, fun p hp h => (hinj (hKO (key ht)) hp h.symm)⟩

/-- **Convention 7.1, the inverse chart on the closed inner region**: a developed path in the image
of `K` is followed from every start in `K`. -/
theorem convention_7_1_lift {K : Set S.I.G.Mt} (hK : IsCompact K) (hinj : InjOn S.I.G.dev K)
    {t₀ : ℝ} {c : ℝ → (Fin S.I.G.V.dV → ℝ) × (Fin S.I.G.V.dV → ℝ)}
    (hc : ContinuousOn c (Icc 0 t₀)) (hcK : ∀ t ∈ Icc 0 t₀, c t ∈ S.I.G.dev '' K)
    {p : S.I.G.Mt} (hp : p ∈ K) (hp0 : S.I.G.dev p = c 0) (ht₀ : 0 ≤ t₀) :
    ∃ σ : ℝ → S.I.G.Mt, ContinuousOn σ (Icc 0 t₀) ∧ σ 0 = p ∧
      ∀ t ∈ Icc 0 t₀, σ t ∈ K ∧ S.I.G.dev (σ t) = c t := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hemb : IsClosedEmbedding (K.domRestrict S.I.G.dev) :=
    (S.I.G.dev_cont.comp continuous_subtypeVal).isClosedEmbedding
      fun a b h => Subtype.ext (hinj a.2 b.2 h)
  have : Nonempty S.I.G.Mt := ⟨p⟩
  choose! k hk using hcK
  let s : ℝ → K := fun t => if h : t ∈ Icc 0 t₀ then ⟨k t, (hk t h).1⟩ else ⟨p, hp⟩
  have hs : ∀ t ∈ Icc 0 t₀, S.I.G.dev (s t) = c t := fun t ht => by
    simp only [s, dite_eq_left ht]; exact (hk t ht).2
  have h0 : (0 : ℝ) ∈ Icc 0 t₀ := ⟨le_rfl, ht₀⟩
  refine ⟨fun t => (s t : S.I.G.Mt), ?_, hinj (s 0).2 hp (by rw [hs 0 h0, hp0]),
    fun t ht => ⟨(s t).2, hs t ht⟩⟩
  refine continuous_subtypeVal.comp_continuousOn (hemb.isInducing.continuousOn_iff.2 ?_)
  exact hc.congr fun t ht => hs t ht

/-! ### Lemma 7.2 -/

/-- (D) `y^⊥ = {w ∈ V : Ω(w, y) = 0}` for the second row `y` of `p` -/
noncomputable def yPerp (p : S.I.G.Mt) : Submodule ℝ (Fin S.I.G.V.dV → ℝ) :=
  LinearMap.ker (S.I.G.V.Ωf.flip (S.I.G.dev p).2)

theorem mem_yPerp {p : S.I.G.Mt} {w : Fin S.I.G.V.dV → ℝ} :
    w ∈ S.yPerp p ↔ S.I.G.V.Ωf w (S.I.G.dev p).2 = 0 := Iff.rfl

/-- (D) the fiber of the second row through `p` -/
def fiberY (p : S.I.G.Mt) : Set S.I.G.Mt := {q | (S.I.G.dev q).2 = (S.I.G.dev p).2}

/-- (D) **the map `Φ` of Lemma 7.2 at `p = (x, y)`** (tex 2207–2215): "an injective local
homeomorphism `Φ : y^⊥ → {fiber of the second row through p}`, `Φ(0) = p`, whose developed rows are
exactly `(x + w, y)`, and whose image is the component of `p`" -/
structure IsLeafMap (p : S.I.G.Mt) (Φ : S.yPerp p → S.fiberY p) : Prop where
  inj : Function.Injective Φ
  loc : IsLocalHomeomorph Φ
  zero : (Φ 0 : S.I.G.Mt) = p
  dev : ∀ w, S.I.G.dev (Φ w) = ((S.I.G.dev p).1 + w, (S.I.G.dev p).2)
  range : range (fun w => (Φ w : S.I.G.Mt)) = connectedComponentIn (S.fiberY p) p

variable {S}

/-- a point of a complete component has a map `Φ` -/
theorem exists_leafMap {p : S.I.G.Mt} (hp : S.I.G.comp p ∈ S.I.G.completeC) :
    ∃ Φ, S.IsLeafMap p Φ := by
  obtain ⟨x, y, ι, hι, hxy, hιy, hdev⟩ := S.I.G.dev_Φ _ hp
  obtain ⟨w₀, hw₀⟩ := S.I.G.surj_Φ _ hp p rfl
  have hpd : S.I.G.dev p = (x + ι w₀, y) := by rw [← hdev, hw₀]
  obtain ⟨l, hl⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)
  have hr : ∀ v, S.I.G.V.Ωf v y = 0 → ι (l v) = v := by
    intro v hv
    have h1 : v ∈ LinearMap.ker (S.I.G.V.Ωf.flip y) := hv
    rw [← S.I.G.range_ι_eq hι hxy hιy] at h1
    obtain ⟨u, rfl⟩ := h1
    exact congrArg ι (LinearMap.congr_fun hl u)
  let f : S.yPerp p → S.I.G.Mt := fun w => S.I.G.Φ (S.I.G.comp p) (w₀ + l w)
  have hfd : ∀ w, S.I.G.dev (f w) = ((S.I.G.dev p).1 + w, (S.I.G.dev p).2) := fun w => by
    have hw : S.I.G.V.Ωf w y = 0 := by have := w.2; rwa [mem_yPerp, hpd] at this
    simp only [f]
    rw [hdev, map_add, hr w hw, ← add_assoc, hpd]
  have hfc : Continuous f := (S.i7.continuous_Φ _ hp).comp
    (continuous_const.add (l.continuous_of_finiteDimensional.comp continuous_subtypeVal))
  have hf0 : f 0 = p := by simp only [f, Submodule.coe_zero, map_zero, add_zero, hw₀]
  let Φ : S.yPerp p → S.fiberY p := fun w => ⟨f w, by
    change (S.I.G.dev (f w)).2 = (S.I.G.dev p).2; rw [hfd]⟩
  have hΦc : Continuous Φ := hfc.subtype_mk _
  let D : S.fiberY p → S.yPerp p := fun q => ⟨(S.I.G.dev q).1 - (S.I.G.dev p).1, by
    rw [mem_yPerp, map_sub, LinearMap.sub_apply, S.I.G.dev_area]
    have h1 := S.I.G.dev_area q
    rw [show (S.I.G.dev q).2 = (S.I.G.dev p).2 from q.2] at h1
    rw [h1, sub_self]⟩
  have hDc : Continuous D := ((continuous_fst.comp (S.I.G.dev_cont.comp continuous_subtypeVal)).sub
    continuous_const).subtype_mk _
  have hDΦ : Function.LeftInverse D Φ := fun w => Subtype.ext (by
    change (S.I.G.dev (f w)).1 - (S.I.G.dev p).1 = w
    rw [hfd]; simp)
  have hdD : ∀ q : S.fiberY p, S.I.G.dev (Φ (D q)) = S.I.G.dev q := fun q => by
    change S.I.G.dev (f (D q)) = _
    rw [hfd]
    refine Prod.ext ?_ (show (S.I.G.dev p).2 = (S.I.G.dev q).2 from q.2.symm)
    change (S.I.G.dev p).1 + ((S.I.G.dev q).1 - (S.I.G.dev p).1) = _
    abel
  have hopen : IsOpen (Set.range Φ) := by
    have e : Set.range Φ = {q | Φ (D q) = q} := by
      ext q
      exact ⟨by rintro ⟨w, rfl⟩; exact congrArg Φ (hDΦ w), fun h => ⟨_, h⟩⟩
    rw [e, isOpen_iff_mem_nhds]
    intro q hq
    obtain ⟨E, hqE, hE⟩ := S.I.G.dev_local (q : S.I.G.Mt)
    have hc : Continuous fun q' : S.fiberY p => (Φ (D q') : S.I.G.Mt) :=
      continuous_subtypeVal.comp (hΦc.comp hDc)
    have h1 : ∀ᶠ q' : S.fiberY p in 𝓝 q, (Φ (D q') : S.I.G.Mt) ∈ E.source :=
      hc.continuousAt.eventually_mem (E.open_source.mem_nhds (by
        rw [show Φ (D q) = q from hq]; exact hqE))
    have h2 : ∀ᶠ q' : S.fiberY p in 𝓝 q, (q' : S.I.G.Mt) ∈ E.source :=
      continuous_subtypeVal.continuousAt.eventually_mem (E.open_source.mem_nhds hqE)
    filter_upwards [h1, h2] with q' h3 h4
    refine Subtype.ext (E.injOn h3 h4 ?_)
    rw [← hE]
    exact Subtype.ext (hdD q')
  have hemb : IsOpenEmbedding Φ :=
    ⟨hDΦ.isEmbedding hDc hΦc, hopen⟩
  refine ⟨Φ, hDΦ.injective, hemb.isLocalHomeomorph, hf0, hfd, ?_⟩
  ext q
  rw [show (q ∈ connectedComponentIn (S.fiberY p) p) = (S.I.G.comp q = S.I.G.comp p) from
    propext (S.I.G.comp_iff p q).symm]
  constructor
  · rintro ⟨w, rfl⟩
    exact S.I.G.comp_Φ _ hp _
  · intro hq
    obtain ⟨w, hw⟩ := S.I.G.surj_Φ _ hp q hq
    have hqy : (S.I.G.dev q).2 = (S.I.G.dev p).2 := S.I.G.comp_fiber _ _ hq
    refine ⟨D ⟨q, hqy⟩, ?_⟩
    have hp' := hp
    obtain ⟨-, -, -, hinj⟩ := hp'
    exact hinj _ _ (S.I.G.comp_Φ _ hp _) hq (hdD ⟨q, hqy⟩)

/-- a point with a map `Φ` lies on a complete component -/
theorem IsLeafMap.complete {p : S.I.G.Mt} {Φ : S.yPerp p → S.fiberY p} (h : S.IsLeafMap p Φ) :
    S.I.G.comp p ∈ S.I.G.completeC := by
  have hc : ∀ q, S.I.G.comp q = S.I.G.comp p ↔ ∃ w, (Φ w : S.I.G.Mt) = q := fun q => by
    rw [S.I.G.comp_iff p q]
    change q ∈ connectedComponentIn (S.fiberY p) p ↔ _
    rw [← h.range]; rfl
  refine ⟨p, rfl, fun w hw => ⟨Φ ⟨w, hw⟩, (hc _).2 ⟨_, rfl⟩, h.dev _⟩, fun q q' hq hq' hd => ?_⟩
  obtain ⟨w, rfl⟩ := (hc q).1 hq
  obtain ⟨w', rfl⟩ := (hc q').1 hq'
  rw [h.dev, h.dev, Prod.mk.injEq] at hd
  rw [Subtype.ext (add_left_cancel hd.1)]

/-- the points with a map `Φ` are the points of the complete components (tex 2217) -/
theorem exists_leafMap_iff {p : S.I.G.Mt} :
    (∃ Φ, S.IsLeafMap p Φ) ↔ S.I.G.comp p ∈ S.I.G.completeC :=
  ⟨fun ⟨_, h⟩ => h.complete, exists_leafMap⟩

variable (S)

/-- **Lemma 7.2 (Complete leaves)** (tex 2206–2217): "For almost every point `p = (x, y)` of the
marked cover there is an injective local homeomorphism `Φ : y^⊥ → {fiber of the second row through
p}`, `Φ(0) = p`, whose developed rows are exactly `(x + w, y)`, and whose image is the component of
`p`. The set of points with this property is a Borel union of entire components, and the evaluation
map `(p, w) ↦ Φ_p(w)` on it is Borel."

"Almost every" refers to the counting lift of any measure `ν` with the hypotheses of Theorem 1.10
(the proof in the paper uses the moment bounds, tex 2221–2224); the other assertions concern no
measure.  `Φ_p` is unique, by the last assertion; `ev` is the evaluation map, extended to all pairs
as a Borel map. -/
theorem lemma_7_2 :
    (∀ ν : Measure (unitAreaLocus S.P.A), S.Initial ν →
      ∀ᵐ p ∂(S.I.G.lift ν), ∃ Φ, S.IsLeafMap p Φ) ∧
    MeasurableSet {p | ∃ Φ, S.IsLeafMap p Φ} ∧
    (∀ p q, q ∈ connectedComponentIn (S.fiberY p) p →
      ((∃ Φ, S.IsLeafMap p Φ) ↔ ∃ Φ, S.IsLeafMap q Φ)) ∧
    ∃ ev : S.I.G.Mt × (Fin S.I.G.V.dV → ℝ) → S.I.G.Mt, Measurable ev ∧
      ∀ p Φ, S.IsLeafMap p Φ → ∀ w : S.yPerp p, (Φ w : S.I.G.Mt) = ev (p, w) := by
  have := S.i7.standardBorel
  have := S.i7.measurableEq
  refine ⟨fun ν h => ?_, ?_, fun p q hq => ?_, ?_⟩
  · exact (S.I.ae_lift_of_ae ν h.ae_complete).mono fun p hp => exists_leafMap hp
  · simp_rw [exists_leafMap_iff]
    exact S.I.G.measurable_comp S.I.G.measurableSet_completeC
  · rw [exists_leafMap_iff, exists_leafMap_iff, (S.I.G.comp_iff p q).2 hq]
  · -- the graph of the evaluation map
    let Gr : Set ((S.I.G.Mt × (Fin S.I.G.V.dV → ℝ)) × S.I.G.Mt) :=
      {z | S.I.G.comp z.1.1 ∈ S.I.G.completeC ∧ S.I.G.comp z.2 = S.I.G.comp z.1.1 ∧
        S.I.G.dev z.2 = ((S.I.G.dev z.1.1).1 + z.1.2, (S.I.G.dev z.1.1).2)}
    have hd := S.I.G.dev_cont.measurable
    have hc := S.I.G.measurable_comp
    have m1 : Measurable fun z : (S.I.G.Mt × (Fin S.I.G.V.dV → ℝ)) × S.I.G.Mt => z.1.1 :=
      measurable_fst.comp measurable_fst
    have hGr : MeasurableSet Gr := by
      refine ((hc.comp m1) S.I.G.measurableSet_completeC).inter
        ((measurableSet_eq_fun (hc.comp measurable_snd) (hc.comp m1)).inter
          (measurableSet_eq_fun (hd.comp measurable_snd) ?_))
      exact ((measurable_fst.comp (hd.comp m1)).add (measurable_snd.comp measurable_fst)).prodMk
        (measurable_snd.comp (hd.comp m1))
    have : StandardBorelSpace Gr := hGr.standardBorel
    have hinj : Function.Injective fun z : Gr => z.1.1 := by
      rintro ⟨⟨a, q⟩, h1, h2, h3⟩ ⟨⟨a', q'⟩, h1', h2', h3'⟩ h
      obtain rfl : a = a' := h
      have hq : q = q' := h1.choose_spec.2.2 _ _ h2 h2' (h3.trans h3'.symm)
      subst hq; rfl
    have hemb : MeasurableEmbedding fun z : Gr => z.1.1 :=
      (measurable_fst.comp measurable_subtypeVal).measurableEmbedding hinj
    obtain ⟨ev, hev, he⟩ := hemb.exists_measurable_extend (g := fun z : Gr => z.1.2)
      (measurable_snd.comp measurable_subtypeVal) fun a => ⟨a.1⟩
    refine ⟨ev, hev, fun p Φ h w => ?_⟩
    have hmem : ((p, (w : Fin S.I.G.V.dV → ℝ)), (Φ w : S.I.G.Mt)) ∈ Gr :=
      ⟨h.complete, (S.I.G.comp_iff _ _).2 (by
        change _ ∈ connectedComponentIn (S.fiberY p) p
        rw [← h.range]; exact ⟨w, rfl⟩), h.dev w⟩
    exact (congrFun he ⟨_, hmem⟩).symm

/-! ### Lemma 7.7 on the marked cover -/

variable {S}

/-- the data (7.1) exist on the marked cover: a weight, the transverse measure on the components and
the leaf measures, for the counting lift of a probability measure carried by `M` (tex 2372–2378) -/
theorem exists_weightDisint {ρ : Measure (unitAreaLocus S.P.A)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, x ∈ S.μ.support) : ∃ w β κ',
      WeightDisint (S.I.G.lift ρ) S.I.G.comp w β κ' := by
  have := S.i7.standardBorel
  have := S.i7.measurableEq
  have := S.I.isLocallyFiniteMeasure_lift S.i7 ρ
  have hne : S.I.G.lift ρ ≠ 0 := by
    intro h0
    have h1 := S.I.G.lift_apply ρ univ MeasurableSet.univ
    rw [h0, FunLike.coe_zero, Pi.zero_apply] at h1
    have h2 : (1 : ℝ≥0∞) ≤ ∫⁻ x, ((S.I.G.pr ⁻¹' {x} ∩ univ).encard : ℝ≥0∞) ∂ρ := by
      calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂ρ := by simp
        _ ≤ _ := lintegral_mono_ae (hρ.mono fun x hx => by
          obtain ⟨p, hp⟩ := S.I.G.pr_surj x hx
          have h3 : (1 : ℕ∞) ≤ (S.I.G.pr ⁻¹' {x} ∩ univ).encard :=
            Set.one_le_encard_iff_nonempty.2 ⟨p, hp, trivial⟩
          exact_mod_cast ENat.toENNReal_le.2 h3)
    rw [← h1] at h2
    exact absurd h2 (by simp)
  obtain ⟨u, hu0, hum, hul⟩ := exists_pos_lintegral_lt_of_sigmaFinite (S.I.G.lift ρ)
    (one_ne_zero (α := ℝ≥0∞))
  set I₀ := ∫⁻ x, (u x : ℝ≥0∞) ∂(S.I.G.lift ρ) with hI₀
  have hI0 : I₀ ≠ 0 := by
    intro h0
    rw [hI₀, lintegral_eq_zero_iff hum.coe_nnreal_ennreal] at h0
    have h1 : ∀ᵐ x ∂(S.I.G.lift ρ), False := h0.mono fun x hx => by
      simp [(hu0 x).ne'] at hx
    exact hne (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h1))
  have hIt : I₀ ≠ ∞ := (hul.trans ENNReal.one_lt_top).ne
  have hwm : Measurable fun x => I₀⁻¹ * (u x : ℝ≥0∞) := hum.coe_nnreal_ennreal.const_mul _
  have h1 : ∫⁻ x, I₀⁻¹ * (u x : ℝ≥0∞) ∂(S.I.G.lift ρ) = 1 := by
    rw [lintegral_const_mul _ hum.coe_nnreal_ennreal, ← hI₀, ENNReal.inv_mul_cancel hI0 hIt]
  have hfin : IsFiniteMeasure ((S.I.G.lift ρ).withDensity fun x => I₀⁻¹ * (u x : ℝ≥0∞)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]
        exact ENNReal.one_lt_top⟩
  have hw0 : ∀ x, I₀⁻¹ * (u x : ℝ≥0∞) ≠ 0 := fun x =>
    mul_ne_zero (ENNReal.inv_ne_zero.2 hIt) (by simpa using (hu0 x).ne')
  have hwt : ∀ x, I₀⁻¹ * (u x : ℝ≥0∞) ≠ ∞ := fun x =>
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hI0) ENNReal.coe_ne_top
  obtain ⟨κ', hκ, -, -⟩ := exists_isFiberDisintegration_of_weight (S.I.G.lift ρ)
    S.I.G.measurable_comp hwm hw0 hwt
  exact ⟨_, _, κ', hwm, hw0, hwt, h1, rfl, hκ⟩

/-- **Lemma 7.7 for deck changes** (tex 2388–2390): "In particular it applies to deck changes and to
diagonal transport at integer times, retaining the original label."

`ρ` is a measure downstairs whose points lie on complete components, for instance the label of
almost every point, or `ν` itself.  The counting lift is invariant under the deck map `γ`; the
transverse measure and the leaf measures change under `γ` as in `lemma_7_7_iso`, at almost every
point `p`.  `Top35.cmpDeck γ` is the action of `γ` on the components.  The label is retained
because the statement is for one label at a time. -/
theorem lemma_7_7_deck {ρ : Measure (unitAreaLocus S.P.A)} [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, ∀ p : S.I.G.Mt, S.I.G.pr p = x → S.I.G.comp p ∈ S.I.G.completeC)
    (γ : S.I.G.Γ) {w w' β β' κ₁ κ₂} (h : WeightDisint (S.I.G.lift ρ) S.I.G.comp w β κ₁)
    (h' : WeightDisint (S.I.G.lift ρ) S.I.G.comp w' β' κ₂) :
    (S.I.G.lift ρ).map (γ • ·) = S.I.G.lift ρ ∧
    (∀ᵐ b ∂β, ∫⁻ q, w' (γ • q) ∂(κ₁ b) ≠ 0 ∧ ∫⁻ q, w' (γ • q) ∂(κ₁ b) ≠ ∞) ∧
    β' = (β.withDensity fun b => ∫⁻ q, w' (γ • q) ∂(κ₁ b)).map (Top35.cmpDeck γ) ∧
    ∀ᵐ p ∂(S.I.G.lift ρ), κ₂ (S.I.G.comp (γ • p)) =
      (∫⁻ q, w' (γ • q) ∂(κ₁ (S.I.G.comp p)))⁻¹ • (κ₁ (S.I.G.comp p)).map (γ • ·) := by
  have := S.i7.standardBorel
  have := S.i7.measurableEq
  have hinv := StratumInputs.map_lift_deckEquiv (I := S.I) ρ γ
  have hc := S.I.ae_lift_of_ae ρ hρ
  have hc' : ∀ᵐ p ∂(S.I.G.lift ρ), S.I.G.comp (γ • p) ∈ S.I.G.completeC := by
    have h1 := hc
    rw [← hinv] at h1
    exact ae_of_ae_map (StratumInputs.deckEquiv S.I γ).measurable.aemeasurable h1
  rw [← hinv] at h'
  have key := lemma_7_7_iso (StratumInputs.deckEquiv S.I γ)
    (Top35.measurable_cmpDeck S.gd γ) (Top35.measurable_cmpDeck S.gd γ⁻¹)
    (hc.mono fun p hp => (Top35.cmpDeck_comp S.deckPerm γ hp).symm)
    (hc'.mono fun p hp => by
      change _ = Top35.cmpDeck γ⁻¹ (S.I.G.comp (γ • p))
      rw [Top35.cmpDeck_comp S.deckPerm γ⁻¹ hp, inv_smul_smul]) h h'
  exact ⟨hinv, key⟩

/-- **Lemma 7.7 for the diagonal transport** (tex 2388–2392): "… and to diagonal transport at
integer times, retaining the original label.  The latter takes complete components to complete
components."  Here for every real time `t`.  The transport carries the counting lift of `ρ` to the
counting lift of `(a_t)_* ρ`, and the component `b` to the component `a_t b` (`τa t`). -/
theorem lemma_7_7_flow {ρ : Measure (unitAreaLocus S.P.A)} (t : ℝ) {w w' β β' κ₁ κ₂}
    (h : WeightDisint (S.I.G.lift ρ) S.I.G.comp w β κ₁)
    (h' : WeightDisint (S.I.G.lift (ρ.map (SL2.aSL t • ·))) S.I.G.comp w' β' κ₂) :
    S.I.G.lift (ρ.map (SL2.aSL t • ·)) = (S.I.G.lift ρ).map (SL2.aSL t • ·) ∧
    (∀ b ∈ S.I.G.completeC, S.I.G.τa t b ∈ S.I.G.completeC) ∧
    (∀ᵐ b ∂β, ∫⁻ q, w' (SL2.aSL t • q) ∂(κ₁ b) ≠ 0 ∧ ∫⁻ q, w' (SL2.aSL t • q) ∂(κ₁ b) ≠ ∞) ∧
    β' = (β.withDensity fun b => ∫⁻ q, w' (SL2.aSL t • q) ∂(κ₁ b)).map (S.I.G.τa t) ∧
    ∀ᵐ p ∂(S.I.G.lift ρ), κ₂ (S.I.G.comp (SL2.aSL t • p)) =
      (∫⁻ q, w' (SL2.aSL t • q) ∂(κ₁ (S.I.G.comp p)))⁻¹ •
        (κ₁ (S.I.G.comp p)).map (SL2.aSL t • ·) := by
  have := S.i7.standardBorel
  have := S.i7.measurableEq
  have hm := S.I.G.lift_map_smul (SL2.aSL t) ρ
  let T : S.I.G.Mt ≃ᵐ S.I.G.Mt :=
    { toEquiv := MulAction.toPerm (SL2.aSL t)
      measurable_toFun := (S.I.G.continuous_smul_const _).measurable
      measurable_invFun := (S.I.G.continuous_smul_const (SL2.aSL t)⁻¹).measurable }
  have h2 : WeightDisint ((S.I.G.lift ρ).map T) S.I.G.comp w' β' κ₂ := by
    rw [hm] at h'; exact h'
  exact ⟨hm, S.I.G.complete_τa t, lemma_7_7_iso T (S.I.G.τa t).measurable
    (S.I.G.τa t).symm.measurable (Eventually.of_forall fun p => S.I.G.comp_a t p)
    (Eventually.of_forall fun p => by
      change _ = (S.I.G.τa t).symm (S.I.G.comp (SL2.aSL t • p))
      rw [S.I.G.comp_a, MeasurableEquiv.symm_apply_apply]) h h2⟩

end Setting
end Sat21
end RationalBilliards

