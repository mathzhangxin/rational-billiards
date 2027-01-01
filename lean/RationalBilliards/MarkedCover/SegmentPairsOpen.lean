/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.LiftedSegment

/-!
# The pairs of marked points joined by a lifted segment form an open set

Paper, tex 3135–3150, 4269–4271 ("Chart continuation gives the common matrix").  `LiftSeg q q'`
(`Sat17Com`): the straight segment between the developed rows lifts to a curve of the cover from `q`
to
`q'`.  It is a part of the conclusion of Lemma 8.5 at the terminal ends of a pair.  To use it at
almost
every pair of the experiment it has to be a Borel condition:

* `lift_near`: a compact curve of a local homeomorphism is lifted by all curves near its projection,
with
  ends near the ends;
* `isOpen_liftSeg`: `{(q, q') | LiftSeg q q'}` is open.
-/

open Set Filter Topology MeasureTheory
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat18Mix

/-- **curves near the projection of a compact curve lift** -/
theorem lift_near {E B A J : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace A]
    [TopologicalSpace J] [CompactSpace J] [T2Space E] [T2Space B] [T2Space J] {f : E → B}
    (hf : IsLocalHomeomorph f) {c : J → E} (hc : Continuous c) {φ : A → J → B} {a₀ : A}
    (h₀ : ∀ s, f (c s) = φ a₀ s) (hφ : ∀ s, ContinuousAt (fun x : A × J => φ x.1 x.2) (a₀, s))
    (hφc : ∀ᶠ a in 𝓝 a₀, Continuous (φ a)) :
    ∃ T : Set (J × E), IsOpen T ∧ (∀ s, (s, c s) ∈ T) ∧ ∀ᶠ a in 𝓝 a₀, ∃ c' : J → E, Continuous c' ∧
      (∀ s, f (c' s) = φ a s) ∧ ∀ s x, (s, x) ∈ T → f x = φ a s → c' s = x := by
  let F : J × E → J × B := fun x => (x.1, f x.2)
  have hF : IsLocalHomeomorph F := by
    intro x
    obtain ⟨e, he, hfe⟩ := hf x.2
    refine ⟨(OpenPartialHomeomorph.refl J).prod e, ⟨mem_univ _, he⟩, ?_⟩
    funext y
    simp [F, hfe]
  have hS : IsCompact (range fun s => (s, c s)) := isCompact_range (continuous_id.prodMk hc)
  obtain ⟨T, hTo, hST, hTi⟩ := InjOn.exists_isOpen_superset (f := F)
    (s := range fun s => (s, c s)) (by
      rintro _ ⟨s, rfl⟩ _ ⟨s', rfl⟩ h
      have : s = s' := congrArg Prod.fst h
      rw [this]) hS (fun x _ => hF.continuous.continuousAt) fun x _ => by
        obtain ⟨u, hu, hx, h⟩ := hF.isLocallyInjective x
        exact ⟨u, hu.mem_nhds hx, h⟩
  have hTm : ∀ s, (s, c s) ∈ T := fun s => hST ⟨s, rfl⟩
  refine ⟨T, hTo, hTm, ?_⟩
  -- the restriction to `T` is an open embedding
  have hemb : IsOpenEmbedding fun x : T => F x := by
    refine IsLocalHomeomorph.isOpenEmbedding_of_injective
      (hF.comp hTo.isOpenEmbedding_subtypeVal.isLocalHomeomorph) ?_
    exact fun x y h => Subtype.ext (hTi x.2 y.2 h)
  have hU : IsOpen (F '' T) := by
    have := hemb.isOpen_range
    rwa [show range (fun x : T => F x) = F '' T by ext; simp] at this
  have h1 : ∀ᶠ a in 𝓝 a₀, ∀ s ∈ (univ : Set J), (s, φ a s) ∈ F '' T := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
    have h2 : ContinuousAt (fun x : A × J => (x.2, φ x.1 x.2)) (a₀, s) :=
      continuousAt_snd.prodMk (hφ s)
    exact h2.eventually (hU.mem_nhds ⟨(s, c s), hTm s, by simp [F, h₀]⟩)
  filter_upwards [h1, hφc] with a ha hac
  choose x hxT hx using fun s => ha s (mem_univ s)
  let y : J → T := fun s => ⟨x s, hxT s⟩
  have hy : Continuous y := by
    refine hemb.isInducing.continuous_iff.2 ?_
    exact (continuous_id.prodMk hac).congr fun s => (hx s).symm
  refine ⟨fun s => (x s).2, (continuous_snd.comp continuous_subtypeVal).comp hy, fun s =>
    congrArg Prod.snd (hx s), fun s z hz h => ?_⟩
  have h2 : F (x s) = F (s, z) := by rw [hx s]; simp [F, h]
  exact congrArg Prod.snd (hTi (hxT s) hz h2)

open Dynamics Moduli Thm18 Sat11Com Sat17Com

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the area along the segment between the rows of two marked points -/
noncomputable def segA (G : Cover (g := g) (κ := κ) μ) (z : G.Mt × G.Mt) (s : ℝ) : ℝ :=
  G.V.Ωf (segX (G.dev z.1) (G.dev z.2) s) (segY (G.dev z.1) (G.dev z.2) s)

lemma continuous_segX (G : Cover (g := g) (κ := κ) μ) :
    Continuous fun x : (G.Mt × G.Mt) × Icc (0 : ℝ) 1 => segX (G.dev x.1.1) (G.dev x.1.2) x.2 := by
  have h1 := G.dev_cont
  unfold segX; fun_prop

lemma continuous_segY (G : Cover (g := g) (κ := κ) μ) :
    Continuous fun x : (G.Mt × G.Mt) × Icc (0 : ℝ) 1 => segY (G.dev x.1.1) (G.dev x.1.2) x.2 := by
  have h1 := G.dev_cont
  unfold segY; fun_prop

lemma continuous_segA (G : Cover (g := g) (κ := κ) μ) :
    Continuous fun x : (G.Mt × G.Mt) × Icc (0 : ℝ) 1 => segA G x.1 x.2 := by
  have h := (Sat9Top.cont_Ω G.V).comp ((continuous_segX G).prodMk (continuous_segY G))
  rw [Function.comp_def] at h
  exact h

open Classical in
/-- the segment in the space of rows of area one, where the area is positive -/
noncomputable def segH (G : Cover (g := g) (κ := κ) μ) (q : G.Mt) (z : G.Mt × G.Mt)
    (s : Icc (0 : ℝ) 1) : HH G.V :=
  if h : 0 < segA G z s then ⟨segP G.V (G.dev z.1) (G.dev z.2) s, by
    show G.V.Ωf ((segA G z s)⁻¹ • _) _ = 1
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ h.ne'⟩ else dH G q

lemma segH_val {G : Cover (g := g) (κ := κ) μ} (q : G.Mt) {z : G.Mt × G.Mt} {s : Icc (0 : ℝ) 1}
    (h : 0 < segA G z s) : (segH G q z s).1 = segP G.V (G.dev z.1) (G.dev z.2) s := by
  simp only [segH, h, ↓reduceDIte]

lemma continuousAt_segH {G : Cover (g := g) (κ := κ) μ} (q : G.Mt)
    {x : (G.Mt × G.Mt) × Icc (0 : ℝ) 1} (hx : 0 < segA G x.1 x.2) :
    ContinuousAt (fun x : (G.Mt × G.Mt) × Icc (0 : ℝ) 1 => segH G q x.1 x.2) x := by
  have a1 : ContinuousAt (fun x : (G.Mt × G.Mt) × Icc (0 : ℝ) 1 =>
      (segA G x.1 x.2)⁻¹ • segX (G.dev x.1.1) (G.dev x.1.2) x.2) x :=
    ((continuous_segA G).continuousAt.inv₀ hx.ne').smul (continuous_segX G).continuousAt
  have a2 : ContinuousAt (fun x : (G.Mt × G.Mt) × Icc (0 : ℝ) 1 =>
      segY (G.dev x.1.1) (G.dev x.1.2) x.2) x := (continuous_segY G).continuousAt
  have a3 := a1.prodMk a2
  refine tendsto_subtype_rng.2 ?_
  rw [segH_val q hx]
  refine Tendsto.congr' ?_ a3
  filter_upwards [(continuous_segA G).continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact (segH_val q hy).symm

lemma segP_zero (V : VModel) {u v : (Fin V.dV → ℝ) × (Fin V.dV → ℝ)} (h : V.Ωf u.1 u.2 = 1) :
    segP V u v 0 = u := by
  simp [segP, segX, segY, h]

lemma segP_one (V : VModel) {u v : (Fin V.dV → ℝ) × (Fin V.dV → ℝ)} (h : V.Ωf v.1 v.2 = 1) :
    segP V u v 1 = v := by
  simp [segP, segX, segY, h]

/-- **"the segment lifts" is an open condition on the two ends** (tex 3146–3150) -/
theorem isOpen_liftSeg (G : Cover (g := g) (κ := κ) μ) :
    IsOpen {z : G.Mt × G.Mt | LiftSeg z.1 z.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨q, q'⟩ ⟨c, hc, hc0, hc1, hcs⟩
  dsimp only at hc0 hc1 hcs
  have ha : ∀ s : Icc (0 : ℝ) 1, 0 < segA G (q, q') s := fun s => (hcs s).1
  have hev : ∀ᶠ z in 𝓝 (q, q'), ∀ s ∈ (univ : Set (Icc (0 : ℝ) 1)), 0 < segA G z s :=
    isCompact_univ.eventually_forall_of_forall_eventually fun s _ =>
      (continuous_segA G).continuousAt.eventually (lt_mem_nhds (ha s))
  obtain ⟨T, hTo, hTc, hT⟩ := lift_near (dH_local G) (c := c) hc (φ := segH G q) (a₀ := (q, q'))
    (fun s => Subtype.ext ((hcs s).2.trans (segH_val q (ha s)).symm))
    (fun s => continuousAt_segH q (ha s))
    (hev.mono fun z hz => continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (f := fun s => (z, s)) (x := s) (continuousAt_segH q (hz s (mem_univ _)))
        (continuous_const.prodMk continuous_id).continuousAt)
  have e0 := hTc ⟨0, by simp⟩
  have e1 := hTc ⟨1, by simp⟩
  rw [hc0] at e0
  rw [hc1] at e1
  have h0 : ∀ᶠ z : G.Mt × G.Mt in 𝓝 (q, q'), ((⟨0, by simp⟩ : Icc (0 : ℝ) 1), z.1) ∈ T := by
    have h1 : ContinuousAt (fun z : G.Mt × G.Mt => ((⟨0, by simp⟩ : Icc (0 : ℝ) 1), z.1))
      (q, q') := (continuous_const.prodMk continuous_fst).continuousAt
    exact h1.eventually (hTo.mem_nhds e0)
  have h1 : ∀ᶠ z : G.Mt × G.Mt in 𝓝 (q, q'), ((⟨1, by simp⟩ : Icc (0 : ℝ) 1), z.2) ∈ T := by
    have h1 : ContinuousAt (fun z : G.Mt × G.Mt => ((⟨1, by simp⟩ : Icc (0 : ℝ) 1), z.2))
      (q, q') := (continuous_const.prodMk continuous_snd).continuousAt
    exact h1.eventually (hTo.mem_nhds e1)
  filter_upwards [hT, hev, h0, h1] with z ⟨c', hc', k1, k2⟩ hz k3 k4
  refine ⟨c', hc', k2 _ _ k3 (Subtype.ext ?_), k2 _ _ k4 (Subtype.ext ?_), fun s =>
    ⟨hz s (mem_univ _), (congrArg Subtype.val (k1 s)).trans (segH_val q (hz s (mem_univ _)))⟩⟩
  · rw [segH_val q (hz _ (mem_univ _))]
    exact (segP_zero G.V (G.dev_area _)).symm
  · rw [segH_val q (hz _ (mem_univ _))]
    exact (segP_one G.V (G.dev_area _)).symm

end Sat18Mix
end RationalBilliards
