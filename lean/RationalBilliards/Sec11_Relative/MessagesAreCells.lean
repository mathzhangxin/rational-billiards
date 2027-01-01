/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.SkeletonOnAtlas
import RationalBilliards.Sec11_Relative.PatchesConstructed

/-!
# The messages of the constructed patches are cells of the plane

Paper, Definition 9.1(c) (tex 3600–3612), tex 4783–4784, 4935–4936.

* `matchCode` (`Sec11_Relative/PatchesConstructed.lean`): the matching cell of the relative stage:
  "resample from the
  outer plaque measure in the
  same cell of `D` of side `cd`, with no random depth", at fixed patches (tex 4782–4784);
* `Rel24.PatchIn.CodeTie`: the choices of the message code: it names the visit and the patch
  index of the continuation, and has one group of cells, that of the plane `D` (fields of
  `PatchIn`);
* `msgCells`: the messages of the skeleton of the stage are read by `MsgCells` with the plane `D` of
  the source, at the side `c e^{-j}`, with at most `Nr` remainders at a visit: the patch index, the
  coarse first-row cell, the selected patch ("Only the original coarse patches and graph and row
  messages are counted", tex 4935–4936).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Rel24

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StratumSkel StratumDisc StratumDisc2
  DiscreteAssembly Thm18 Thm18.StratumInputs LabelMeas PatchCharts DiscreteBuilder21
  DiscreteBuilder24 StageMixedV6 ChartRestStage GeomAtlas GeomCharts Sat10Inc Sat11Com Sat12Rel
  PlaqueLabel StageIncV3 ExperimentCore Sat13Rel MixRel21 StageRelV6 StratumRel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {εunc : ℝ≥0∞}
  {Cr : Set (unitAreaLocus A)} {nP : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {P57 : Sat11Rel.Plane57 I.G PS}
  {s : ℕ} {Lo : Sat15Rel.SrcLo I.G PS (stageMeas ν lab S)}

/-- **The choices of the message code of a relative stage** (C/D; Definition 9.1(c), tex 3600–3612,
4782–4784), for a patch index `pidx` and a first-row mesh `δ` of the continuation and the side `c`
of
the cells of the planes.  All are equations for objects that the prover of `PatchIn` defines:

* `hpix`: the message names the visit ("The time … \[is\] common side information", tex 3611–3612)
  and
  the chart patch; `hδ`: "a coarse first-row cell";
* `hr`: no second group of cells ("with no random depth", tex 4784);
* `hcr`: the side of the cells of the planes; that these cells are those of the plane `D`, read by
  the
  entries of its projector, and that the matching cells are the same cells are fields of `PatchIn`
  (`hr', hgc, hcpm`).

Classes: `hpix, hδ, hr, hcr` (D) -/
structure PatchIn.CodeTie (Q : PatchIn D Wf ν S Cr P57 s Lo) (pidx : Code I.G → ℕ)
    (δ c : ℝ) : Prop where
  hpix : ∀ a, Q.C.pidx a = Nat.pair a.1 (pidx a.2)
  hδ : Q.C.δ = δ
  hr : Q.C.r = 0
  hcr : Q.C.cr = c

/-- the ties do not see the null set that `PatchIn.shr` leaves out -/
theorem PatchIn.CodeTie.shr {Q : PatchAsk D Wf ν S εunc Cr P57 s Lo} {pidx : Code I.G → ℕ}
    {δ c : ℝ} (T : Q.CodeTie pidx δ c) {F : StageFacts D Wf ν S PS s εunc Cr}
    {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {I7 : Sec7Inputs I.G} {hL : LabelData ν lab} :
    (Q.shr F hνM hνC I7 hL).CodeTie pidx δ c := ⟨T.hpix, T.hδ, T.hr, T.hcr⟩

/-- the number of remainders of the messages at one visit: patch indices, coarse first-row cells,
selected patches -/
noncomputable def Nrem (p : ℕ) (pidx : Code I.G → ℕ) (δ : ℝ) (Kp : ℕ) : ℕ :=
  (Set.range pidx).ncard * ((⌈1 / δ⌉.toNat + 1) ^ p * (Kp + 1))

/-- the remainder of a message: patch index, coarse first-row cell, selected patch and its integer
-/
def remOf (C : CodeIn (atl D Wf)) (c : ℤ × (C.Cell × ℕ)) :
    ℤ × ℕ × (Fin p → ℤ) × Option (ℕ × ℤ) :=
  (c.1, (Nat.unpair c.2.1.1).2, c.2.1.2.2.2,
    (Sat7DiscMsg.firstDec c.2.2).map fun q => (q.1, q.2.1))

variable (Q : PatchIn D Wf ν S Cr P57 s Lo)

/-- the message of a hit, written out -/
lemma msg_eq (N j : ℕ) (ω : unitAreaLocus A)
    (h : PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j) :
    ∃ n, Q.layer.sel (W0 A) Q.Bst N j (PlaqueAtlasT.earlyPt (atl D Wf) j ω) = n ∧
      (n = 0 ∨ ∃ i : Fin Q.Kp, n = Encodable.encode ((i : ℕ), ((0 : ℤ),
        Q.cp i N j (0, (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1))) + 1) := by
  refine ⟨_, rfl, ?_⟩
  rw [Sat7DiscMsg.PatchLayer.sel_earlyPt _ _ _ _ _ h]
  rcases Sat12Disc.firstCode_cases (fun i => patchHs (Q.layer.ιp i) (Q.layer.Hcp i) j)
    (Q.layer.mc (W0 A) Q.Bst N j) ω with h1 | ⟨i, h1⟩
  · exact Or.inl h1
  · refine Or.inr ⟨i, h1.trans ?_⟩
    have h2 : mjOf (W0 A) Q.Bst (patchHs (Q.layer.ιp i) (Q.layer.Hcp i)) N j ω = 0 := by
      simp [mjOf, matchIdx, W0]
    have h3 : Q.layer.mc (W0 A) Q.Bst N j i ω =
        (mjOf (W0 A) Q.Bst (patchHs (Q.layer.ιp i) (Q.layer.Hcp i)) N j ω,
          Q.cp i N j (mjOf (W0 A) Q.Bst (patchHs (Q.layer.ιp i) (Q.layer.Hcp i)) N j ω,
            (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)) := rfl
    rw [h3, h2]

/-- the message of a source written out: with the zero depth the matching integer is `0` -/
lemma msgS_eq {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    (Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (W0 A) Q.Bst) (N j : ℕ)
    (ω : unitAreaLocus A) :
    msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) (cellX Q.C (Q.layer.sel (W0 A) Q.Bst)) N j ω =
      ((0 : ℤ), (Q.C.cellS N j 0 (PlaqueAtlasT.earlyPt (atl D Wf) j ω),
        Q.layer.sel (W0 A) Q.Bst N j (PlaqueAtlasT.earlyPt (atl D Wf) j ω))) := by
  have h : (stageCR (atl D Wf) ν hνM hνC lab S Rc).mj N j ω = 0 := mj_W0 _ N j ω
  unfold msgS
  rw [h]
  rfl

/-- the cube coordinates of a hit are in `[0, 1)` (tex 2943–2945) -/
lemma earlyPt_snd_mem {j : ℕ} {ω : unitAreaLocus A}
    (h : PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j) (k : Fin p) :
    (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 k ∈ Ico (0 : ℝ) 1 := by
  have hg : ω ∈ goodAt I.G j := ((atl D Wf).earlyPt_mem_iff j ω).1 h.2
  have h2 : (atl D Wf).earlyPt j ω = D.rd (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by
    simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
  rw [D.rd_of_complete hg.2] at h2
  have h3 : (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 =
      D.zq (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := congrArg Prod.snd h2
  rw [h3]
  exact D.zq_mem _ k

variable {Q}

/-- **the remainders at one visit** (tex 4935–4936) -/
lemma remOf_mem {pidx : Code I.G → ℕ} {δ c : ℝ} (T : Q.CodeTie pidx δ c)
    (hf : (Set.range pidx).Finite) (j : ℕ) : ∃ F : Finset (ℤ × ℕ × (Fin p → ℤ) × Option (ℕ × ℤ)),
    F.card ≤ Nrem p pidx δ Q.Kp ∧ ∀ N (ω : unitAreaLocus A),
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      remOf Q.C ((0 : ℤ), (Q.C.cellS N j 0 (PlaqueAtlasT.earlyPt (atl D Wf) j ω),
        Q.layer.sel (W0 A) Q.Bst N j (PlaqueAtlasT.earlyPt (atl D Wf) j ω))) ∈ F := by
  classical
  refine ⟨{0} ×ˢ hf.toFinset ×ˢ (Finset.univ.image fun f : Fin p → Fin (⌈1 / δ⌉.toNat + 1) =>
    fun k => ((f k : ℕ) : ℤ)) ×ˢ insert none ((Finset.range Q.Kp).image fun i => some (i, (0 : ℤ))),
    ?_, fun N ω h => ?_⟩
  · simp only [Finset.card_product, Finset.card_singleton, one_mul, Nrem]
    rw [Set.ncard_eq_toFinset_card _ hf]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
    · refine Finset.card_image_le.trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    · refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      exact Finset.card_image_le.trans (Finset.card_range _).le
  · obtain ⟨n, hn, hn'⟩ := msg_eq Q N j ω h
    rw [hn]
    refine Finset.mem_product.2 ⟨Finset.mem_singleton_self _, Finset.mem_product.2 ⟨?_,
      Finset.mem_product.2 ⟨?_, ?_⟩⟩⟩
    · show (Nat.unpair (Q.C.pidx (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)).2 ∈ _
      rw [T.hpix, Nat.unpair_pair]
      exact hf.mem_toFinset.2 ⟨_, rfl⟩
    · show cellZ Q.C.δ (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 ∈ _
      have h1 := fun k => Sat12Disc.cellZ_mem Q.C.hδ (earlyPt_snd_mem h k)
      rw [T.hδ] at h1 ⊢
      refine Finset.mem_image.2 ⟨fun k => ⟨(cellZ δ (PlaqueAtlasT.earlyPt
          (atl D Wf) j ω).2 k).toNat,
        Nat.lt_succ_of_le (Int.toNat_le_toNat (h1 k).2)⟩, Finset.mem_univ _, funext fun k => ?_⟩
      exact Int.toNat_of_nonneg (h1 k).1
    · show (Sat7DiscMsg.firstDec n).map (fun q => (q.1, q.2.1)) ∈ _
      rcases hn' with rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_range.2 i.2, ?_⟩)
        rw [Sat7DiscMsg.firstDec, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
          Encodable.encodek]
        rfl

/-- **the remainder, the visit and the cell of the plane determine the message of a hit** -/
lemma msg_inj {pidx : Code I.G → ℕ} {δ c : ℝ} (T : Q.CodeTie pidx δ c) {N N' j : ℕ}
    {ω ω' : unitAreaLocus A}
    (h : PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j)
    (h' : PlaqueAtlasT.earlyPt (atl D Wf) j ω' ∈ PlaqueAtlasT.hitReg (atl D Wf) j)
    (h1 : remOf Q.C ((0 : ℤ), (Q.C.cellS N j 0 (PlaqueAtlasT.earlyPt (atl D Wf) j ω),
        Q.layer.sel (W0 A) Q.Bst N j (PlaqueAtlasT.earlyPt (atl D Wf) j ω))) =
      remOf Q.C ((0 : ℤ), (Q.C.cellS N' j 0 (PlaqueAtlasT.earlyPt (atl D Wf) j ω'),
        Q.layer.sel (W0 A) Q.Bst N' j (PlaqueAtlasT.earlyPt (atl D Wf) j ω'))))
    (h2 : cellZ (Q.C.cr * Real.exp (-(j : ℝ))) (Q.C.gc (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) =
      cellZ (Q.C.cr * Real.exp (-(j : ℝ))) (Q.C.gc (PlaqueAtlasT.earlyPt (atl D Wf) j ω').1)) :
    (Q.C.cellS N j 0 (PlaqueAtlasT.earlyPt (atl D Wf) j ω),
        Q.layer.sel (W0 A) Q.Bst N j (PlaqueAtlasT.earlyPt (atl D Wf) j ω)) =
      (Q.C.cellS N' j 0 (PlaqueAtlasT.earlyPt (atl D Wf) j ω'),
        Q.layer.sel (W0 A) Q.Bst N' j (PlaqueAtlasT.earlyPt (atl D Wf) j ω')) := by
  obtain ⟨n, hn, hn1⟩ := msg_eq Q N j ω h
  obtain ⟨n', hn', hn1'⟩ := msg_eq Q N' j ω' h'
  rw [hn, hn'] at h1 ⊢
  have a1 : (Nat.unpair (Q.C.pidx (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)).2 =
      (Nat.unpair (Q.C.pidx (PlaqueAtlasT.earlyPt (atl D Wf) j ω').1)).2 :=
    congrArg (fun q => q.2.1) h1
  have a2 : cellZ Q.C.δ (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 =
      cellZ Q.C.δ (PlaqueAtlasT.earlyPt (atl D Wf) j ω').2 := congrArg (fun q => q.2.2.1) h1
  have a3 : (Sat7DiscMsg.firstDec n).map (fun q => (q.1, q.2.1)) =
      (Sat7DiscMsg.firstDec n').map (fun q => (q.1, q.2.1)) := congrArg (fun q => q.2.2.2) h1
  have a4 : Q.C.pidx (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 =
      Q.C.pidx (PlaqueAtlasT.earlyPt (atl D Wf) j ω').1 := by
    rw [T.hpix, T.hpix, Nat.unpair_pair, Nat.unpair_pair] at a1
    rw [T.hpix, T.hpix]
    exact congrArg (Nat.pair j) a1
  have a5 : ∀ i i' : Fin Q.Kp, Q.cp i N j (0, (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) =
      Q.cp i' N' j (0, (PlaqueAtlasT.earlyPt (atl D Wf) j ω').1) := fun i i' => by
    rw [Q.hcpm, Q.hcpm]
    show Encodable.encode _ = Encodable.encode _
    rw [a4, h2]
  have hd : ∀ (i : ℕ) (q : ℤ × ℕ), Sat7DiscMsg.firstDec (Encodable.encode (i, q) + 1) =
      some (i, q) := fun i q => by
    rw [Sat7DiscMsg.firstDec, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
      Encodable.encodek]
  have h0 : Sat7DiscMsg.firstDec 0 = none := by simp [Sat7DiscMsg.firstDec]
  refine Prod.ext ?_ ?_
  · refine Prod.ext a4 (Prod.ext ?_ (Prod.ext h2 a2))
    funext k
    exact absurd (k.2.trans_eq T.hr) (Nat.not_lt_zero _)
  · show n = n'
    rcases hn1 with rfl | ⟨i, rfl⟩ <;> rcases hn1' with rfl | ⟨i', rfl⟩
    · rfl
    · rw [h0, hd] at a3; simp at a3
    · rw [h0, hd] at a3; simp at a3
    · rw [hd, hd] at a3
      have a6 : (i : ℕ) = i' := congrArg Prod.fst (Option.some_injective _ a3)
      rw [a6, a5 i i']

section Skel

variable {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab} {hS : MeasurableSet S}
  {Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (W0 A) Q.Bst}
  {hcell : ∀ N j m, Measurable (cellX Q.C (Q.layer.sel (W0 A) Q.Bst) N j m)}
  {binOf : ℕ → ℕ → unitAreaLocus A → ℤ × (Q.C.Cell × ℕ) → Rc.𝒲}
  {hbin : ∀ N j (ζ : unitAreaLocus A),
    ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs j,
      binOf N j ζ (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc)
        (cellX Q.C (Q.layer.sel (W0 A) Q.Bst)) N j ω) =
        (stageCR (atl D Wf) ν hνM hνC lab S Rc).ψ N j
          ((stageCR (atl D Wf) ν hνM hνC lab S Rc).mj N j ω)
          ((stageCR (atl D Wf) ν hνM hνC lab S Rc).ι j ω).1}
  {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {E : Set (unitAreaLocus A)}
  {hE : MeasurableSet E} {O : RelTestObj (stageCR (atl D Wf) ν hνM hνC lab S Rc) K.d K.m} {h : ℕ}
  {hOK : ∀ j, MeasurableSet {w | O.OK h j w}}
  {Gb : ℕ → Set (unitAreaLocus A)} {hGbm : ∀ j, MeasurableSet (Gb j)} {jl : ℕ}
  {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}
  {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
  {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hBad : MeasurableSet Bad}
  {M : PatchMsg (Pt := ℕ × (atl D Wf).𝒜) (W0 A) Q.Bst
    (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs
    (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) (cellX Q.C (Q.layer.sel (W0 A) Q.Bst))) lab p
    ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
  {OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × (ℕ × (atl D Wf).𝒜) → Prop}
  {hOKp : ∀ i j, MeasurableSet {l | OKp i j l}}

/-- **The messages of the skeleton of the relative stage are cells of the plane of the source**
(Definition 9.1(c), tex 3600–3612, 4783–4784), see the module docstring -/
noncomputable def msgCells {pidx : Code I.G → ℕ} {δ c : ℝ} (T : Q.CodeTie pidx δ c)
    (hf : (Set.range pidx).Finite) :
    MsgCells (relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc
        (cellX Q.C (Q.layer.sel (W0 A) Q.Bst)) hcell binOf hbin hd hE O h hOK hGbm jl hKc hGs hBad M
        OKp hOKp) (EplS I.G (atl D Wf) hd) c (Nrem p pidx δ Q.Kp) where
  hc := T.hcr ▸ Q.C.hcr
  α := ℤ × ℕ × (Fin p → ℤ) × Option (ℕ × ℤ)
  rm := fun c => remOf Q.C c
  hrm := fun N j => by
    obtain ⟨F, h1, h2⟩ := remOf_mem T hf j
    refine ⟨F, h1, fun ω hω => ?_⟩
    have h3 := h2 N ω (ret_relSkel21 hω).1
    rwa [← msgS_eq Q (hνM := hνM) (hνC := hνC) Rc N j ω] at h3
  vis := fun c : ℤ × (Q.C.Cell × ℕ) => (Nat.unpair c.2.1.1).1
  hvis := fun N j ω hω => by
    show (Nat.unpair (Q.C.pidx (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)).1 = j
    rw [T.hpix, Nat.unpair_pair]
    exact (ret_relSkel21 hω).1.1
  cl := fun (c : ℤ × (Q.C.Cell × ℕ)) i => c.2.1.2.2.1
    (Fin.cast (by rw [Q.hr', hd] : K.d * K.d = Q.C.r') i)
  hcl := fun N j ω _ => by
    funext i
    show ⌊Q.C.gc (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 _ / (Q.C.cr * Real.exp (-(j : ℝ)))⌋ = _
    rw [Q.hgc, T.hcr]
    rw [projCoord_planeOf_cast (atl D Wf) hd Q.hr' _ _ i]
    rfl
  hinj := fun N N' j j' ω hω ω' hω' h1 h2 h3 => by
    have k1 := (ret_relSkel21 hω).1
    have k2 := (ret_relSkel21 hω').1
    have hj : j = j' := by
      have h4 : (Nat.unpair (Q.C.pidx (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)).1 =
        (Nat.unpair (Q.C.pidx (PlaqueAtlasT.earlyPt (atl D Wf) j' ω').1)).1 := h2
      rw [T.hpix, T.hpix, Nat.unpair_pair, Nat.unpair_pair] at h4
      exact k1.1.symm.trans (h4.trans k2.1)
    subst hj
    have h1' : remOf Q.C (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc)
        (cellX Q.C (Q.layer.sel (W0 A) Q.Bst)) N j ω) =
        remOf Q.C (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc)
        (cellX Q.C (Q.layer.sel (W0 A) Q.Bst)) N' j ω') := h1
    rw [msgS_eq Q (hνM := hνM) (hνC := hνC) Rc N j ω,
      msgS_eq Q (hνM := hνM) (hνC := hνC) Rc N' j ω'] at h1'
    show msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc)
        (cellX Q.C (Q.layer.sel (W0 A) Q.Bst)) N j ω =
        msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc)
        (cellX Q.C (Q.layer.sel (W0 A) Q.Bst)) N' j ω'
    rw [msgS_eq Q (hνM := hνM) (hνC := hνC) Rc N j ω,
      msgS_eq Q (hνM := hνM) (hνC := hνC) Rc N' j ω']
    refine congrArg (Prod.mk (0 : ℤ)) (msg_inj T k1 k2 h1' ?_)
    funext i
    have h5 := congrFun h3 (Fin.cast (by rw [Q.hr', hd] : Q.C.r' = K.d * K.d) i)
    exact h5

end Skel

/-- the message cells name the source patch and the coarse first-row cell (`Sat12Rel.CellTie`) -/
theorem PatchIn.CodeTie.cellTie {pidx : Code I.G → ℕ} {δ c : ℝ} (T : Q.CodeTie pidx δ c) :
    CellTie (cellX Q.C (Q.layer.sel (W0 A) Q.Bst)) pidx δ := by
  intro N j m y y' h
  have h3 := congrArg (fun q : Q.C.Cell × ℕ => (q.1.1, q.1.2.2.2)) h
  refine ⟨?_, ?_⟩
  · have h4 : Q.C.pidx y.1 = Q.C.pidx y'.1 := congrArg Prod.fst h3
    rw [T.hpix, T.hpix] at h4
    exact (Nat.pair_eq_pair.1 h4).2
  · have h4 : cellZ Q.C.δ y.2 = cellZ Q.C.δ y'.2 := congrArg Prod.snd h3
    rwa [T.hδ] at h4

/-! ## The patches of the clause and the sources with transported planes -/

variable (D Wf ν S) in
/-- (D) **the patches come from a `PatchIn` whose message code satisfies the ties**: the predicate
`Tie` of `Rel24.exists_relStage` for the clause `hgeomRel` -/
def PatTie (P57 : Sat11Rel.Plane57 I.G PS) (F : StageFacts D Wf ν S PS s εunc Cr)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hna : Sat7Rel.SecNoAtom (atl D Wf) (stageMeas ν lab S)) (I7 : Sec7Inputs I.G)
    (hL : LabelData ν lab) (Pt : RelPatch I (atl D Wf) ν hνM hνC lab S s hna εunc)
    (pidx : (atl D Wf).𝒜 → ℕ) (δ c : ℝ) (Nk : ℕ) : Prop :=
  ∃ Q : PatchAsk D Wf ν S εunc Cr P57 s F.lo, Q.pt F hνM hνC hna I7 hL = Pt ∧ Q.CodeTie pidx δ c ∧
    Nk = Nrem p pidx δ Q.Kp

/-- **The sources whose planes are transported by the block matrices** (tex 2486–2490, 3719–3721):
`D_{j+l} = ρ(γ) D_j` at all pairs of complete visits -/
def TrSet (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    (P : PlaqueAtlas G Wf p) : Set (unitAreaLocus A) :=
  {ω | ∀ j l : ℕ, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
    PlaqueAtlasT.earlyPt P (j + l) ω ∈ PlaqueAtlasT.hitReg P (j + l) →
    LinearMap.range (coneV G P (PlaqueAtlasT.earlyPt P (j + l) ω).1.2) =
      (LinearMap.range (coneV G P (PlaqueAtlasT.earlyPt P j ω).1.2)).map
        (G.ρ (γint G j (j + l) ω)).toLinearMap}

/-- **The sources whose planes contain the current second row** at all complete visits (tex
2457–2490,
2821) -/
def RowSet (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    (P : PlaqueAtlas G Wf p) : Set (unitAreaLocus A) :=
  {ω | ∀ j : ℕ, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
    (rows G j ω).2 ∈ LinearMap.range (coneV G P (PlaqueAtlasT.earlyPt P j ω).1.2)}

/-- the planes in the coordinates of the skeleton -/
lemma eplS_transport {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {P : PlaqueAtlas G Wf p}
    {K : DiscreteConstants} (hd : K.d = G.V.dV) {ω : unitAreaLocus A} (h : ω ∈ TrSet G P)
    (N : ℕ) {j l : ℕ} (h1 : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j)
    (h2 : PlaqueAtlasT.earlyPt P (j + l) ω ∈ PlaqueAtlasT.hitReg P (j + l)) :
    EplS G P hd N (j + l) ω = (EplS G P hd N j ω).map
      (flatCast G hd (flatOf G (γint G j (j + l) ω)⁻¹)).mulVecLin := by
  unfold EplS planeOf
  rw [h j l h1 h2, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun v => ?_
  exact (flatCast_mulVec hd _ v).symm

end Rel24
end RationalBilliards
