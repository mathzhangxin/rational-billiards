/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.DiscreteDepth
import RationalBilliards.Sec08_Matching.HistoryResampling

/-!
# The depth and the first-row estimate of a discrete stage

The norms of a discrete stage (tex 1942–1960, 2994–3002; `DepthData`) and the depth from them
(`FlatDepth`); the flat transports compose (`flatTr_mul`), so the comparison of the histories of
two points with one record (tex 3006–3041) gives Lemma 8.2 on a patch (`PatchRowIn.toRow`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat8Depth

open StratumDisc StratumSkel PatchCharts DiscreteLoss

section Abstract

variable {Z 𝒜 𝒜p Xs : Type} [mZ : MeasurableSpace Z] [MeasurableSpace 𝒜] [MeasurableSpace 𝒜p]
  [MeasurableSpace Xs] [Nonempty 𝒜p] [StandardBorelSpace Xs] [Nonempty Xs] {n : ℕ}

/-- **What the builder knows of the depth** (conclusions (0), (3), (4) of `exists_depth`; tex
2994–3004, 3043–3044): `hod j` is the logarithm of the Hodge norm at the earlier end -/
structure FlatDepth (L : FlatLineIn Z 𝒜 n) (hod : ℕ → Z → ℝ) (W : ℕ → Z → ℝ) : Prop where
  hW : ∀ j, Measurable (W j)
  hW0 : ∀ x, W 0 x = 0
  hsub : ∀ J j, 1 ≤ j → j ≤ J → ∀ x ∈ L.H j, x ∈ L.H J → W j x - W J x =
    (j : ℝ) - J + L.ratLog (L.lbl j x) (L.lbl J x) (L.Tm J j x)
  hrange : ∀ (Hs : ℕ → Set Z) (C : ℝ), (∀ j, Hs j ⊆ L.H j) →
    (∀ j, ∀ x ∈ Hs j, |L.flatLog j x - hod j x| ≤ C) →
    ∃ c C' : ℝ, 0 ≤ c ∧ 0 ≤ C' ∧ ∀ j, ∀ x ∈ Hs j, |W j x| ≤ c * j + C'
  /-- the transports compose at the complete visits ("by composing the matrices to the present", tex
3033–3034); on the stage, by the cocycle property -/
  coc : Sat10Res.IsCoc L.Tm L.H

/-- **The data of the first-row estimate on one patch** (Lemma 8.2; tex 2937–3041), for
the reading `ι`, `Hc` of the patch, the flat line data `L` and the Hodge norms `hod` of the depth,
and
the global plaque label `gl` of a patch label. -/
structure PatchRowIn (ρ : Measure Z) [IsFiniteMeasure ρ] (Bst : ℝ) (ι : ℕ → Z → 𝒜p × Xs)
    (hι : ∀ j, Measurable (ι j)) (Hc : ℕ → Set (𝒜p × Xs)) (L : FlatLineIn Z 𝒜 n)
    (hod : ℕ → Z → ℝ) (d : ℕ) where
  /-- (D) the hits of the patch are complete visits with a genuine flag (the exceptional null set is
  taken out of the hit region, tex 3687–3689) -/
  hHL : ∀ j, patchHs ι Hc j ⊆ L.H j
  /-- (G) the flat and the Hodge norms are comparable on the patch ("uniformly comparable to the
  ordinary quotient norm on compact boxes", tex 1950–1951; "using frame patches of compact closure",
  tex 2955) -/
  Cn : ℝ
  /-- (G) the comparison (tex 1950–1951, 2955) -/
  hCn : ∀ j, ∀ x ∈ patchHs ι Hc j, |L.flatLog j x - hod j x| ≤ Cn
  /-- (G) "At a source `ω = (a,x)` the trajectory, hence its history, is determined by transport to
  time zero" (tex 2905–2906): the inverse of the reading on the hits -/
  θ : ℕ → 𝒜p × Xs → Z
  /-- (G) -/
  hθm : ∀ j, Measurable (θ j)
  /-- (G) the inverse at the hits -/
  hθ : ∀ j, ∀ ω ∈ ι j ⁻¹' Hc j, θ j (ι j ω) = ω
  /-- (G) the inverse on the hit region -/
  hιθ : ∀ j, ∀ q ∈ Hc j, ι j (θ j q) = q
  /-- The cube coordinate, uniform given the label (tex 2937–2945), and the contraction of the
  section between two visits (tex 3018–3029).  this replaces the fields `cc`, `hcc` and `hdiff`
  (`Pr(H_j, f_j ≠ f̃_j) ≪ N^{-2}`, tex 3006–3041), which are constructed and proved from it
  (`Sat10Res.SecContr.resampleDiff_le`) -/
  Sc : Sat10Res.SecContr ρ Bst ι hι Hc θ L.Tm d

/-- "Subdivide `I` into `N^p` equal cubes" (tex 2972): the cell of a hit coordinate -/
noncomputable def PatchRowIn.cc {ρ : Measure Z} [IsFiniteMeasure ρ] {Bst : ℝ}
    {ι : ℕ → Z → 𝒜p × Xs} {hι : ∀ j, Measurable (ι j)} {Hc : ℕ → Set (𝒜p × Xs)}
    {L : FlatLineIn Z 𝒜 n} {hod : ℕ → Z → ℝ} {d : ℕ} (R : PatchRowIn ρ Bst ι hι Hc L hod d)
    (N : ℕ) (_ : ℕ) (s : Xs) : Fin d → Fin (N + 1) := GeomPatches.cubeCells N (R.Sc.zc s)

lemma measurable_cubeCells {d : ℕ} (N : ℕ) :
    Measurable (GeomPatches.cubeCells N : (Fin d → ℝ) → Fin d → Fin (N + 1)) := by
  refine measurable_pi_iff.2 fun k => ?_
  have h : Measurable fun t : ℝ => ⌊((N : ℝ) + 1) * t⌋₊ :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  have h2 : Measurable (StageChartsV2.cubeCell N) :=
    (measurable_of_countable fun m : ℕ =>
      (⟨min N m, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (N + 1))).comp h
  exact h2.comp (measurable_pi_apply k)

/-- **the cells are equidistributed given the label** -/
theorem PatchRowIn.huni {ρ : Measure Z} [IsFiniteMeasure ρ] {Bst : ℝ}
    {ι : ℕ → Z → 𝒜p × Xs} {hι : ∀ j, Measurable (ι j)} {Hc : ℕ → Set (𝒜p × Xs)}
    {L : FlatLineIn Z 𝒜 n} {hod : ℕ → Z → ℝ} {d : ℕ} (R : PatchRowIn ρ Bst ι hι Hc L hod d)
    (N j : ℕ) : ∀ᵐ a ∂(hitLaw ρ (ι j) (Hc j)).fst, ∀ c,
      (hitLaw ρ (ι j) (Hc j)).condKernel a (R.cc N j ⁻¹' {c}) =
        (Fintype.card (Fin d → Fin (N + 1)) : ℝ≥0∞)⁻¹ := by
  filter_upwards [R.Sc.huni j] with a ha c
  rw [← GeomPatches.volume_cubeCells N c, ← ha, Measure.map_apply R.Sc.hzc
    (measurable_cubeCells N (measurableSet_singleton c))]
  rfl

/-- **the first-row estimate of a patch** from `PatchRowIn` and the depth of the stage -/
noncomputable def PatchRowIn.toRow {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ} {Bst : ℝ}
    {ι : ℕ → Z → 𝒜p × Xs} {hι : ∀ j, Measurable (ι j)} {Hc : ℕ → Set (𝒜p × Xs)}
    {L : FlatLineIn Z 𝒜 n} {hod : ℕ → Z → ℝ} {d : ℕ} (R : PatchRowIn ρ Bst ι hι Hc L hod d)
    (hHc : ∀ j, MeasurableSet (Hc j)) (hD : FlatDepth L hod W) (gl : 𝒜p → 𝒜) (hgl : Measurable gl)
    (hglL : ∀ j, ∀ x ∈ patchHs ι Hc j, x ∈ L.H j → gl (ι j x).1 = L.lbl j x) :
    PatchFirstRow ρ W Bst ι Hc d :=
  firstRowOfFlat hι hHc R.θ R.hθm R.hθ R.hιθ hD.hW hD.hW0 R.cc
    (fun N _ => (measurable_cubeCells N).comp R.Sc.hzc) L.hTm hgl (R := L.ratLog)
    (L.measurable_ratLog (f := fun q : 𝒜 × 𝒜 × (Fin n → Fin n → ℝ) => q.1) (g := fun q => q.2.1)
      (T := fun q => Matrix.of q.2.2) measurable_fst (measurable_fst.comp measurable_snd)
      fun i k => (measurable_pi_apply k).comp
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
    (fun J j hj hjJ x hx hx' => by
      rw [hD.hsub J j hj hjJ x (R.hHL j hx) (R.hHL J hx'), hglL j x hx (R.hHL j hx),
        hglL J x hx' (R.hHL J hx')])
    (hD.hrange _ R.Cn R.hHL R.hCn).choose_spec.choose_spec.1
    (hD.hrange _ R.Cn R.hHL R.hCn).choose_spec.choose_spec.2.1
    (hD.hrange _ R.Cn R.hHL R.hCn).choose_spec.choose_spec.2.2 R.Sc.Chist_nonneg
    fun N j hN => R.Sc.resampleDiff_le hHc R.hθm R.hθ R.hιθ (hD.coc.mono R.hHL) N j hN

end Abstract

section Stage

open Dynamics Moduli StratumDisc2 Thm18 Thm18.StratumInputs StratumCharts StageChartsV2
open FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the logarithm of the Hodge norm of the class of the transported terminal representative of
`F_Y/G_Y` at the visit `j` -/
noncomputable def hodLog (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) {r : ℕ}
    (Fg : FlatBundle FI 0 → bSub FI r) (Fk : FlatBundle FI 0 → bSub FI (r + 1)) (j : ℕ)
    (x : unitAreaLocus A) : ℝ :=
  Real.log (DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) (I.wCan FI Fg Fk) j (τB FI x))

/-- **`U` is the plane `z` in the flat coordinates at the marked point `p`** (D): `z` is a point of
the flat bundle of planes, `z = [p, Q]`, and `U` the image of the projector `Q`.  The deck group
acts freely, so `U` is determined by `z` and `p` (`FlatPlaneAt.unique`). -/
def FlatPlaneAt {G : Cover (g := g) (κ := κ) μ} (FI : FlatInputs G) {k : ℕ} (z : FlatBundle FI k)
    (p : G.Mt) (U : Submodule ℝ (Fin G.V.N → ℝ)) : Prop :=
  ∃ Q : Gr G.V.N k, FlatBundle.mk FI k (p, Q) = z ∧ U = LinearMap.range Q.1.mulVecLin

theorem FlatPlaneAt.unique {G : Cover (g := g) (κ := κ) μ} {FI : FlatInputs G} {k : ℕ}
    {z : FlatBundle FI k} {p : G.Mt} {U U' : Submodule ℝ (Fin G.V.N → ℝ)}
    (h : FlatPlaneAt FI z p U) (h' : FlatPlaneAt FI z p U') : U = U' := by
  obtain ⟨Q, hQ, rfl⟩ := h
  obtain ⟨Q', hQ', rfl⟩ := h'
  obtain ⟨γ, hγ⟩ := Quotient.exact (hQ.trans hQ'.symm)
  have h1 : γ • p = p := congrArg Prod.fst hγ
  have h2 : γ • Q' = Q := congrArg Prod.snd hγ
  rw [G.deck_free γ p h1, one_smul] at h2
  rw [h2]

/-- **The flat transport `T_{J,j} = 𝖠(a_{J-j}, Z_J)`** (tex 2994–2995) on `𝒱_a`: planes and vectors
do not move in the marked cover, so in the flat coordinates at the marked lifts of `a_{-J} x` and
`a_{-j} x` it is a deck matrix -/
noncomputable def flatTr (G : Cover (g := g) (κ := κ) μ) (J j : ℕ) (x : unitAreaLocus A) :
    Matrix (Fin G.V.N) (Fin G.V.N) ℝ :=
  G.ρabs (G.deckElt (SL2.aSL ((J : ℝ) - j)) (SL2.aSL (-(J : ℝ)) • x))⁻¹

/-- **The terminal representative of `F_Y/G_Y` at the visit `j`** (`I.wCan`, tex 1946–1956), in the
flat coordinates of `𝒱_a` at the marked lift of `a_{-j} x` -/
noncomputable def flatRep (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) {r : ℕ}
    (Fg : FlatBundle FI 0 → bSub FI r) (Fk : FlatBundle FI 0 → bSub FI (r + 1)) (j : ℕ)
    (x : unitAreaLocus A) : Fin I.G.V.N → ℝ :=
  I.G.ρabs (I.G.deckElt (SL2.aSL (-(j : ℝ))) x)⁻¹ *ᵥ (I.G.ρabs (dkB FI (I.G.sec x))⁻¹ *ᵥ
    (I.G.bframe (secB FI (τB FI x)) *ᵥ I.wCan FI Fg Fk (τB FI x)))

/-- **the flat transports compose** ("By multiplication of the revealed matrices one knows
`T_{J,j}`", tex 2994) -/
theorem flatTr_mul (G : Cover (g := g) (κ := κ) μ) (J i j : ℕ) {x : unitAreaLocus A}
    (hx : x ∈ G.good) : flatTr G J j x = flatTr G i j x * flatTr G J i x := by
  have h1 : SL2.aSL ((J : ℝ) - j) = SL2.aSL ((i : ℝ) - j) * SL2.aSL ((J : ℝ) - i) := by
    rw [SL2.aSL_mul]; congr 1; ring
  have h2 : SL2.aSL ((J : ℝ) - i) • SL2.aSL (-(J : ℝ)) • x = SL2.aSL (-(i : ℝ)) • x := by
    rw [← mul_smul, SL2.aSL_mul]; congr 2; ring
  rw [flatTr, flatTr, flatTr, h1, G.deckElt_mul _ _ ((G.smul_mem_good_iff _ _).2 hx), h2,
    _root_.mul_inv_rev, G.ρabs_mul]

theorem flatTr_isUnit (G : Cover (g := g) (κ := κ) μ) (J j : ℕ) (x : unitAreaLocus A) :
    IsUnit (flatTr G J j x) := by
  refine IsUnit.of_mul_eq_one (G.ρabs (G.deckElt (SL2.aSL ((J : ℝ) - j))
    (SL2.aSL (-(J : ℝ)) • x))) ?_
  rw [flatTr, ← G.ρabs_mul, inv_mul_cancel, G.ρabs_one]

/-- **The norms of a discrete stage** ((G)/(D); tex 1942–1960, 2994–3002), asked after the plaque
atlas
`P` and the compact restriction `Kr`.  Nothing here mentions the stage measure.

With the pins the content is that of tex 2894, 1946–1947: **the projected flag planes at a visit
are functions of the plaque label**, and the norm of the label is comparable to the Hodge norm on
`Kr`. The comparison of the terminal norm is asked **everywhere** ("Outside the working terminal
chart use a measurable bounded comparison with Hodge norms", tex 1951–1952): with a comparison on a
set `Kt` only, `W` would be free off `Kt`. -/
structure DepthData (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) {r : ℕ}
    (Fg : FlatBundle FI 0 → bSub FI r) (Fk : FlatBundle FI 0 → bSub FI (r + 1))
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (P : PlaqueAtlas I.G Wf p) (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) where
  L : FlatLineIn (unitAreaLocus A) (ℕ × P.𝒜) I.G.V.N
  /-- (D) the complete visits are visits of single-branch sources (conull) -/
  hHg : ∀ j, L.H j ⊆ I.G.good
  /-- (D) the label of the line data is the timed plaque label -/
  hlbl : ∀ j, ∀ x ∈ L.H j, L.lbl j x = (PlaqueAtlasT.earlyPt P j x).1
  /-- (Lemma 5.7, tex 1946–1947, 2894) the planes of the label are the planes `G_j`, `F_j` of the
  canonical flag at `a_{-j} x`, in the flat coordinates at the marked lift -/
  hGpP : ∀ j, ∀ x ∈ L.H j, FlatPlaneAt FI (Fg (τB FI (SL2.aSL (-(j : ℝ)) • x))).1
    (I.G.sec (SL2.aSL (-(j : ℝ)) • x)) (L.Gp (L.lbl j x))
  hFpP : ∀ j, ∀ x ∈ L.H j, FlatPlaneAt FI (Fk (τB FI (SL2.aSL (-(j : ℝ)) • x))).1
    (I.G.sec (SL2.aSL (-(j : ℝ)) • x)) (L.Fp (L.lbl j x))
  /-- (D) the matrices are those of the flat transport (tex 2994–2995) -/
  hTmP : ∀ J j, j ≤ J → ∀ x ∈ L.H j, x ∈ L.H J → L.Tm J j x = flatTr I.G J j x
  /-- (D) the representative is the terminal one -/
  hvP : ∀ j, ∀ x ∈ L.H j, L.v j x = flatRep I FI Fg Fk j x
  /-- (G) the quotient line is not degenerate at the visits in `L.H` (`G_Y ⊊ F_Y`, almost
  everywhere,
  `ae_nested_stratum`) -/
  hpos : ∀ j, ∀ x ∈ L.H j, 0 < eucl (I.wCan FI Fg Fk (τB FI x)) ∧
    0 < DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) (I.wCan FI Fg Fk) j (τB FI x)
  /-- (D) the logarithm of the terminal norm "in a fixed flat chart" (tex 1948–1949), and outside
  the working terminal chart of a norm comparable to the Hodge norm (tex 1951–1952) -/
  tF : unitAreaLocus A → ℝ
  htF : Measurable tF
  Ct : ℝ
  /-- (G) "uniformly comparable to the ordinary quotient norm on compact boxes.  Outside the working
  terminal chart use a measurable bounded comparison with Hodge norms" (tex 1950–1952) -/
  hCt : ∀ x, |tF x - Real.log (eucl (I.wCan FI Fg Fk (τB FI x)))| ≤ Ct
  Ce : ℝ
  /-- (G) the same at the earlier end, on the compact restriction -/
  hCe : ∀ j, ∀ x ∈ L.H j, PlaqueAtlasT.earlyPt P j x ∈ Kr →
    |L.flatLog j x - hodLog I FI Fg Fk j x| ≤ Ce

/-- the matrices of the line data compose -/
theorem DepthData.isCoc {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {r : ℕ}
    {Fg : FlatBundle FI 0 → bSub FI r} {Fk : FlatBundle FI 0 → bSub FI (r + 1)}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (DD : DepthData I FI Fg Fk P Kr) : Sat10Res.IsCoc DD.L.Tm DD.L.H where
  mul j i J h1 h2 x hj hi hJ := by
    rw [DD.hTmP J j (h1.trans h2) x hj hJ, DD.hTmP i j h1 x hj hi, DD.hTmP J i h2 x hi hJ]
    exact flatTr_mul I.G J i j (DD.hHg j hj)
  unit j i h x hj hi := by
    rw [DD.hTmP i j h x hj hi]; exact flatTr_isUnit I.G i j x

/-- **what is said of the depth at the stage**: the conclusions of `exists_depth_stage` -/
structure DepthData.IsDepth {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {r : ℕ}
    {Fg : FlatBundle FI 0 → bSub FI r} {Fk : FlatBundle FI 0 → bSub FI (r + 1)}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (DD : DepthData I FI Fg Fk P Kr) (W : ℕ → unitAreaLocus A → ℝ) : Prop where
  flat : FlatDepth DD.L (hodLog I FI Fg Fk) W
  cmp : Sat6Depth.DepthCmp P Kr W (Disc38Mesh.stageDepthP I FI Fg (I.wCan FI Fg Fk))
  /-- at every complete visit the depth is `-log D_j` in the norms of both ends: `W` is determined
  there by the data -/
  term : ∀ j, 1 ≤ j → ∀ x ∈ DD.L.H j, W j x = (j : ℝ) - DD.tF x + DD.L.flatLog j x

/-- **the depth exists** for all data of the norms (`exists_depth_stage`) -/
theorem DepthData.exists_isDepth {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {r : ℕ}
    {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg)
    {Fk : FlatBundle FI 0 → bSub FI (r + 1)} (hFk : Measurable Fk)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (DD : DepthData I FI Fg Fk P Kr) : ∃ W : ℕ → unitAreaLocus A → ℝ, DD.IsDepth W := by
  obtain ⟨W, h1, h2, h3, h4, h5, h6⟩ := exists_depth_stage I FI hFg hFk P Kr
    DD.L DD.hpos DD.htF MeasurableSet.univ (fun x _ => DD.hCt x) DD.hCe
  exact ⟨W, ⟨⟨h1, h2, h5, fun Hs C hH hC => ⟨hodgeRate I, |C| + |DD.Ct|, hodgeRate_nonneg I,
    by positivity, h6 Hs C hH hC⟩, DD.isCoc⟩, h3, fun j hj x hx => h4 j hj x ⟨hx, mem_univ x⟩⟩⟩

end Stage

end Sat8Depth
end RationalBilliards
