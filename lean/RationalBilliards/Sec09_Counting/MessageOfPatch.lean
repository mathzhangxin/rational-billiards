/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.GlobalCharts
import RationalBilliards.Sec09_Counting.DiscreteSkeleton

/-!
# The message of the selected patch (discrete case)

The matching data of a patch are read at the integer (8.4) computed from the hits of that patch
("form the hit processes and the integers (8.4) separately in a finite family of cube patches", tex
3682–3687). The message determines the patch and its matching data (`PatchLayer.binP_sel`), and
`s ≤ q^suc` for its kernel (`sP_le_at`).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat7DiscMsg

open DiscreteBuilder21 PatchCharts StratumSkel

section Generic

variable {X Msg Pt : Type} [MeasurableSpace X] [MeasurableSpace Pt]
  {W : ℕ → X → ℝ} {Bst : ℝ} {Hs : ℕ → Set X} {msg : ℕ → ℕ → X → Msg}
  {lab : X → Measure X} {p : ℕ} {Y : Type} [MeasurableSpace Y]

/-- **`s ≤ q^suc` for the kernel of the message, at one source** (`PatchMsg.sP_le`, where the
retained sources are asked to be hits only at this source). -/
theorem sP_le_at (M : PatchMsg (Pt := Pt) W Bst Hs msg lab p Y) (G : ℕ → ℕ → Set X)
    (SucT : ℕ → ℕ → Set (X × Pt)) (Bad : Set Y) (N : ℕ) (ζ : X) (j : ℕ) (ω : X)
    (hω : lab ω = lab ζ) (hGH : ω ∈ G N j → ω ∈ Hs j) :
    ENNReal.ofReal (M.sP G SucT Bad N j ω) ≤
      M.κm N ζ j (msg N j ω) (⋃ i, Prod.mk ω ⁻¹' M.SucP SucT Bad i N j) := by
  have h := M.sP_le (fun N j => G N j ∩ Hs j) (fun _ _ => inter_subset_right) SucT Bad N ζ j ω hω
  have e : ∀ i, selInd (M.A j) (G N j ∩ Hs j) i ω = selInd (M.A j) (G N j) i ω := fun i => by
    have h1 : ω ∈ G N j ∩ Hs j ↔ ω ∈ G N j := ⟨fun h => h.1, fun h => ⟨h, hGH h⟩⟩
    refine indicator_eq_indicator ?_ rfl
    exact and_congr_left' (and_congr_left' h1)
  have e2 : M.sP (fun N j => G N j ∩ Hs j) SucT Bad N j ω = M.sP G SucT Bad N j ω := by
    simp only [PatchMsg.sP, e]
  rwa [e2] at h

/-- the code of the first patch of a finite family hitting a source, with a discrete datum `c i`
of that patch: `0` when no patch is hit -/
noncomputable def firstCode {K : ℕ} (H : Fin K → Set X) (c : Fin K → X → ℤ × ℕ) (ω : X) : ℕ := by
  classical
  exact ∑ i, if ω ∈ H i ∧ ∀ i' < i, ω ∉ H i' then
    Encodable.encode ((i : ℕ), c i ω) + 1 else 0

/-- the decoding of `firstCode` -/
def firstDec (n : ℕ) : Option (ℕ × ℤ × ℕ) :=
  if n = 0 then none else Encodable.decode (n - 1)

omit [MeasurableSpace X] in
theorem firstDec_firstCode {K : ℕ} (H : Fin K → Set X) (c : Fin K → X → ℤ × ℕ) {ω : X}
    {i : Fin K} (hi : ω ∈ H i) (hlt : ∀ i' < i, ω ∉ H i') :
    firstDec (firstCode H c ω) = some ((i : ℕ), c i ω) := by
  classical
  have h : firstCode H c ω = Encodable.encode ((i : ℕ), c i ω) + 1 := by
    unfold firstCode
    rw [Finset.sum_eq_single i, ite_eq_left ⟨hi, hlt⟩]
    · intro b _ hb
      refine ite_eq_right fun h => ?_
      rcases lt_or_gt_of_ne hb with h1 | h1
      · exact hlt b h1 h.1
      · exact h.2 i h1 hi
    · exact fun h => absurd (Finset.mem_univ i) h
  rw [h, firstDec, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, Encodable.encodek]

theorem measurable_firstCode {K : ℕ} {H : Fin K → Set X} (hH : ∀ i, MeasurableSet (H i))
    {c : Fin K → X → ℤ × ℕ} (hc : ∀ i, Measurable (c i)) : Measurable (firstCode H c) := by
  classical
  unfold firstCode
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
  · have : {ω | ω ∈ H i ∧ ∀ i' < i, ω ∉ H i'} = H i ∩ ⋂ i', ⋂ (_ : i' < i), (H i')ᶜ := by
      ext ω; simp
    rw [this]
    exact (hH i).inter (MeasurableSet.iInter fun i' => MeasurableSet.iInter fun _ => (hH i').compl)
  · have : Measurable fun q : ℤ × ℕ => Encodable.encode ((i : ℕ), q) + 1 :=
      Measurable.of_discrete
    exact this.comp (hc i)

end Generic

section Stage

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 ChartRestStage

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **The patches of the stage** (tex 3680–3691), chosen after the budget ("The number of patches
is fixed before the fine scales are chosen"):
* `Kp, 𝒜p, ιp, Hcp` (D/G): the number of patches, the reading of the earlier point in each patch
  and its hit region ("A hit `H_j` requires that the earlier label belongs to the patch and
  `z ∈ I`", tex 2944), as in `PatchMsg`;
* `glp`, `hgl` (G): **the plaque label read in a patch determines the global plaque label**, which
  at the hits of the patch is that of the source ("Denote by `𝒜` the standard Borel space of
  plaque data `a`", tex 2894: the plaque datum is intrinsic, the patches differ by their cube
  coordinates).  It was the field `hglS` of the builder;
* `cp` (D): the discrete matching cells of the patch at a prescribed integer `m` ("the plane and
  graph cells used by the matching kernel", tex 3603–3604; "finite patches for the
  Grassmannians", tex 2848), coded by a natural number;
* `κc` (D): the associated outer label measure, as a kernel of (label code, integer, cell) ("At
  each prescribed index, patch and scale use one Borel version of the kernel", tex 3688–3689);
* `Φp` (D): the earlier point of the corrected partner read in the patch.
No field speaks of messages: that the message determines the kernel is proved (`hbinP`). -/
structure PatchLayer (P : PlaqueAtlas G Wf p) where
  Kp : ℕ
  𝒜p : Type
  [m𝒜p : MeasurableSpace 𝒜p]
  [n𝒜p : Nonempty 𝒜p]
  ιp : Fin Kp → ℕ → unitAreaLocus A → 𝒜p × (Fin p → ℝ)
  hιp : ∀ i j, Measurable (ιp i j)
  Hcp : Fin Kp → ℕ → Set (𝒜p × (Fin p → ℝ))
  hHcp : ∀ i j, MeasurableSet (Hcp i j)
  glp : Fin Kp → 𝒜p → ℕ × P.𝒜
  hglp : ∀ i, Measurable (glp i)
  hgl : ∀ i j ω, ω ∈ patchHs (ιp i) (Hcp i) j →
    glp i (ιp i j ω).1 = (PlaqueAtlasT.earlyPt P j ω).1
  cp : Fin Kp → ℕ → ℕ → ℤ × 𝒜p → ℕ
  hcp : ∀ i N j, Measurable (cp i N j)
  κc : Fin Kp → ℕ → ℕ → Kernel (ℝ × ℤ × ℕ) (ℕ × P.𝒜)
  [κcm : ∀ i N j, IsMarkovKernel (κc i N j)]
  Φp : Fin Kp → ℕ → ℕ → unitAreaLocus A × (ℕ × P.𝒜) → (ℕ × P.𝒜) × (Fin p → ℝ)
  hΦp : ∀ i N j, Measurable (Φp i N j)

attribute [instance] PatchLayer.m𝒜p PatchLayer.n𝒜p PatchLayer.κcm

namespace PatchLayer

variable {P : PlaqueAtlas G Wf p} (L : PatchLayer P) (W : ℕ → unitAreaLocus A → ℝ) (Bst : ℝ)

/-- the integer of the patch `i` and its discrete cell at this integer -/
noncomputable def mc (N j : ℕ) (i : Fin L.Kp) (ω : unitAreaLocus A) : ℤ × ℕ :=
  ((patchV W Bst (L.ιp i) (L.Hcp i) N j ω).1, L.cp i N j (patchV W Bst (L.ιp i) (L.Hcp i) N j ω))

/-- **the entry of the message of the selected patch**, at a source: the patch first hit, its
integer, and its cell at this integer (tex 3600–3605) -/
noncomputable def selW (N j : ℕ) (ω : unitAreaLocus A) : ℕ :=
  firstCode (fun i => patchHs (L.ιp i) (L.Hcp i) j) (L.mc W Bst N j) ω

/-- the entry as a function of the plaque datum: at a hit the datum determines the source -/
noncomputable def sel (N j : ℕ) (y : (ℕ × P.𝒜) × (Fin p → ℝ)) : ℕ :=
  L.selW W Bst N j (PlaqueAtlasT.toZero P j y)

variable {W}

lemma measurable_patchV (hW : ∀ i, Measurable (W i)) (i : Fin L.Kp) (N j : ℕ) :
    Measurable (patchV W Bst (L.ιp i) (L.Hcp i) N j) :=
  (measurable_mjOf hW Bst (fun i' => L.hιp i i' (L.hHcp i i')) N j).prodMk
    (measurable_fst.comp (L.hιp i j))

theorem measurable_sel (hW : ∀ i, Measurable (W i)) (N j : ℕ) : Measurable (L.sel W Bst N j) :=
  (measurable_firstCode (fun i => L.hιp i j (L.hHcp i j)) fun i =>
    (measurable_fst.comp (L.measurable_patchV Bst hW i N j)).prodMk
      ((L.hcp i N j).comp (L.measurable_patchV Bst hW i N j))).comp
    (PlaqueAtlasT.measurable_toZero P j)

theorem sel_earlyPt (N j : ℕ) (ω : unitAreaLocus A)
    (h : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j) :
    L.sel W Bst N j (PlaqueAtlasT.earlyPt P j ω) = L.selW W Bst N j ω := by
  rw [sel, PlaqueAtlasT.toZero_earlyPt P j ω h]

variable (C : CodeIn P)

/-- the matching data of a patch: label code, integer, cell at this integer -/
noncomputable def ψp (i : Fin L.Kp) (N j : ℕ) (q : ℤ × L.𝒜p) : ℝ × ℤ × ℕ :=
  (C.LC.code (C.lblR (L.glp i q.2)), q.1, L.cp i N j q)

lemma measurable_ψp (i : Fin L.Kp) (N j : ℕ) : Measurable (L.ψp C i N j) :=
  ((C.LC.hcode.comp C.hlblR).comp ((L.hglp i).comp measurable_snd)).prodMk
    (measurable_fst.prodMk (L.hcp i N j))

/-- the decoding of the patch and of its matching data from the entry and the side information -/
noncomputable def binP (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (ζ : unitAreaLocus A)
    (s : ℕ) : Option (Fin L.Kp × (ℝ × ℤ × ℕ)) :=
  (firstDec s).bind fun t =>
    if h : t.1 < L.Kp then some (⟨t.1, h⟩, (C.LC.code (lab ζ), t.2)) else none

/-- **The message determines the patch and its matching data** (tex 3687–3689), proved: at a global
hit, first covered by the patch `i`, whose carried label is the label of the source. -/
theorem binP_sel (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (N j : ℕ)
    (ζ ω : unitAreaLocus A) (i : Fin L.Kp) (hl : lab ω = lab ζ)
    (hH : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j)
    (hlR : C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω)
    (hi : ω ∈ patchHs (L.ιp i) (L.Hcp i) j) (hlt : ∀ i' < i, ω ∉ patchHs (L.ιp i') (L.Hcp i') j) :
    L.binP C lab ζ (L.sel W Bst N j (PlaqueAtlasT.earlyPt P j ω)) =
      some (i, L.ψp C i N j (patchV W Bst (L.ιp i) (L.Hcp i) N j ω)) := by
  rw [L.sel_earlyPt Bst N j ω hH, binP, selW,
    firstDec_firstCode (fun i => patchHs (L.ιp i) (L.Hcp i) j) (L.mc W Bst N j) hi hlt]
  simp only [Option.bind_some, i.2, dite_true, Fin.eta]
  have h1 : C.lblR (L.glp i (patchV W Bst (L.ιp i) (L.Hcp i) N j ω).2) = lab ζ := by
    show C.lblR (L.glp i (L.ιp i j ω).1) = lab ζ
    rw [L.hgl i j ω hi, hlR, hl]
  rw [ψp, h1]
  rfl

/-- **The patch layer of the messages and kernels** (`DiscreteBuilder21.PatchMsg`) of the patches,
for any message whose last entry is `sel` of the plaque datum: `Hs` is a family of sets of global
hits at which the carried label is the label of the source. -/
noncomputable def toMsg {Msg : Type} (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    {Hs : ℕ → Set (unitAreaLocus A)} {msg : ℕ → ℕ → unitAreaLocus A → Msg} (en : Msg → ℕ)
    (hen : ∀ N j ω, en (msg N j ω) = L.sel W Bst N j (PlaqueAtlasT.earlyPt P j ω))
    (hHs : ∀ j, ∀ ω ∈ Hs j, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j ∧
      C.lblR (PlaqueAtlasT.earlyPt P j ω).1 = lab ω) :
    PatchMsg (Pt := ℕ × P.𝒜) W Bst Hs msg lab p ((ℕ × P.𝒜) × (Fin p → ℝ)) where
  Kp := L.Kp
  𝒜p := L.𝒜p
  ιp := L.ιp
  hιp := L.hιp
  Hcp := L.Hcp
  hHcp := L.hHcp
  𝒲p := ℝ × ℤ × ℕ
  ψp := L.ψp C
  hψp := L.measurable_ψp C
  κc := L.κc
  binP := fun _ _ ζ mc => L.binP C lab ζ (en mc)
  hbinP := fun N j ζ i ω hl hH hi hlt => by
    rw [hen]
    exact L.binP_sel Bst C lab N j ζ ω i hl (hHs j ω hH).1 (hHs j ω hH).2 hi hlt
  Φp := L.Φp
  hΦp := L.hΦp

end PatchLayer

end Stage

end Sat7DiscMsg
end RationalBilliards
