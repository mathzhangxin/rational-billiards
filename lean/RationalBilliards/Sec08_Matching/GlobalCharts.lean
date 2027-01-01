/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.AtlasOfStage

/-!
# The global charts of a stage: bins, cells and the depth at the partner

Section 8.1 (the matching rule, tex 2845–2925), Section 8.4 (Lemmas 8.4 and 8.5, tex 3157–3292),
Definition 9.1 (tex 3593–3618) and the counting paragraph (tex 3680–3691): the plaque datum for
aligned cubes (`glCode`), the depth exponent at the partner (`betaS`), and the record of the global
charts from them (`ChartRestIn.toV2`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace ChartRestStage

section Cubes

variable {n p : ℕ}

/-- the base point of the plaque cube of side `L` containing `w`, in the frame `f` -/
noncomputable def cubeBase (f : Fin p → Fin n → ℝ) (L : ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  w - L • ∑ k, Int.fract ((f k ⬝ᵥ w) / L) • f k

theorem fract_add_mul_fract_floor_div (u : ℝ) {N : ℕ} (hN : 0 < N) :
    Int.fract u + N * Int.fract ((⌊u⌋ : ℝ) / N) = N * Int.fract (u / N) := by
  have hN' : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  have h1 : ⌊((⌊u⌋ : ℤ) : ℝ) / (N : ℝ)⌋ = ⌊u / N⌋ := by
    rw [Int.floor_div_natCast, Int.floor_intCast, Int.floor_div_natCast]
  rw [Int.fract, Int.fract, Int.fract, h1]
  field_simp
  ring

theorem dot_cubeBase (f : Fin p → Fin n → ℝ)
    (hf : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0) (L : ℝ) (w : Fin n → ℝ) (l : Fin p) :
    f l ⬝ᵥ cubeBase f L w = f l ⬝ᵥ w - L * Int.fract ((f l ⬝ᵥ w) / L) := by
  rw [cubeBase, dotProduct_sub, dotProduct_smul, GeomAtlas.dot_lincomb f hf, smul_eq_mul]

theorem cubeBase_aligned (f : Fin p → Fin n → ℝ)
    (hf : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0) {L' : ℝ} (hL' : 0 < L') {N : ℕ}
    (hN : 0 < N) (w : Fin n → ℝ) :
    cubeBase f (N * L') (cubeBase f L' w) = cubeBase f (N * L') w := by
  have hN' : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  set u : Fin p → ℝ := fun k => (f k ⬝ᵥ w) / L' with hu
  have key : ∀ k, (f k ⬝ᵥ cubeBase f L' w) / (N * L') = (⌊u k⌋ : ℝ) / N := by
    intro k
    rw [dot_cubeBase f hf, ← Int.self_sub_fract (u k)]
    simp only [hu]
    field_simp
  have key2 : ∀ k, (f k ⬝ᵥ w) / (N * L') = u k / N := by
    intro k
    simp only [hu]
    field_simp
  have hc : ∀ k, L' * Int.fract (u k) + (N * L') * Int.fract ((⌊u k⌋ : ℝ) / N) =
      (N * L') * Int.fract (u k / N) := by
    intro k
    have := fract_add_mul_fract_floor_div (u k) hN
    linear_combination L' * this
  have e1 : cubeBase f (N * L') (cubeBase f L' w) =
      w - ∑ k, (L' * Int.fract (u k) + (N * L') * Int.fract ((⌊u k⌋ : ℝ) / N)) • f k := by
    rw [cubeBase]
    simp only [key]
    simp only [cubeBase, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, hu]
    abel
  rw [e1]
  simp only [hc]
  simp only [cubeBase, key2, Finset.smul_sum, smul_smul]

end Cubes

section Align

open Dynamics Moduli StratumCharts StageChartsV2 Thm18 GeomAtlas PlaqueLabel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable {G : Cover (g := g) (κ := κ) μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- the atlas data `D` with the cube side `L'` -/
def sideAtlas (D : AtlasData G lab Wst p) (L' : ℝ) (hL' : 0 < L') : AtlasData G lab Wst p :=
  { D with L := L', hL := hL' }

/-- **the global plaque datum of a datum read with a finer aligned cube side**: same component,
label code, flag and fallback; the cube base point is moved to the base point of the coarse cube
of side `D.L` containing it, in the frame of the datum -/
noncomputable def glCode (D : AtlasData G lab Wst p) (c : Code G) : Code G :=
  (c.1, cubeBase (D.frm c) D.L c.2.1, c.2.2)

theorem measurable_glCode (D : AtlasData G lab Wst p) : Measurable (glCode D) := by
  have hcb : Measurable fun q : (Fin p → Fin (G.V.dV - 1) → ℝ) × (Fin (G.V.dV - 1) → ℝ) =>
      cubeBase q.1 D.L q.2 := by
    unfold cubeBase
    fun_prop
  exact measurable_fst.prodMk ((hcb.comp (D.measurable_frm.prodMk
    (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))

/-- the base point of the plaque cube of a point is `cubeBase` of its section coordinate -/
theorem w0q_eq_cubeBase (D : AtlasData G lab Wst p) (q : G.Mt) :
    D.w0q q = cubeBase (D.frq q) D.L (D.wq q) := rfl

/-- **Aligned cubes: the plaque datum of a point for the cube side `L = N L'` is a function of
its plaque datum for the side `L'`** (every cube of side `L'` of the lattice lies in exactly one
cube of side `L`, `cubeBase_aligned`).  This is the arithmetic core of the identification of the
patch labels with global labels (`hglS`) for patches read with aligned cube sides. -/
theorem codeOf_eq_glCode (D : AtlasData G lab Wst p) {L' : ℝ} (hL' : 0 < L') {N : ℕ}
    (hN : 0 < N) (hL : D.L = N * L') {q : G.Mt} (hq : G.comp q ∈ G.completeC) :
    D.codeOf q = glCode D ((sideAtlas D L' hL').codeOf q) := by
  have hfr : D.frm ((sideAtlas D L' hL').codeOf q) = D.frq q :=
    (sideAtlas D L' hL').frm_codeOf hq
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show D.w0q q = cubeBase (D.frm ((sideAtlas D L' hL').codeOf q)) D.L
    ((sideAtlas D L' hL').w0q q)
  rw [hfr, w0q_eq_cubeBase, w0q_eq_cubeBase, hL]
  exact (cubeBase_aligned (D.frq q) (D.F.orth _ _) hL' hN (D.wq q)).symm

/-- the same for the plaque readings at a point of a complete component -/
theorem rd_eq_glCode (D : AtlasData G lab Wst p) {L' : ℝ} (hL' : 0 < L') {N : ℕ}
    (hN : 0 < N) (hL : D.L = N * L') {q : G.Mt} (hq : G.comp q ∈ G.completeC) :
    (D.rd q).1 = glCode D ((sideAtlas D L' hL').rd q).1 := by
  rw [D.rd_of_complete hq, (sideAtlas D L' hL').rd_of_complete hq]
  exact codeOf_eq_glCode D hL' hN hL hq

end Align

section Coding

open Dynamics Moduli Thm18 StratumSkel StratumDisc StratumDisc2 StratumCharts ExperimentCore
  DiscreteAssembly StageChartsV2 StageCodingV3 GeomAtlas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ}

/-- the cell of side `s` of a vector: `⌊v / s⌋` in each coordinate ("Use dyadic plane cells by
rounding the depths", tex 2876) -/
noncomputable def cellZ {r : ℕ} (s : ℝ) (v : Fin r → ℝ) : Fin r → ℤ := fun k => ⌊v k / s⌋

theorem measurable_cellZ {α : Type*} [MeasurableSpace α] {r : ℕ} (s : ℝ) {f : α → Fin r → ℝ}
    (hf : Measurable f) : Measurable fun a => cellZ s (f a) :=
  measurable_pi_iff.2 fun k => (((measurable_pi_apply k).comp hf).div_const s).floor

/-- **The data of the matching bins and of the message cells** (Definition 9.1(c), tex 2866–2877,
3600–3610).  All fields are (D) or (G) as marked:
* `LC` (D, proved: `GeomAtlas.labelCode_unitAreaLocus`): a measurable code of the probability
  measures, injective on them (`dec ∘ code = id`), by which the bins carry the label exactly;
* `lblR` (D): the ergodic label carried by a timed plaque datum ("Denote by `𝒜` the standard Borel
  space of plaque data `a` … one may take the ambient product of row, component, probability,
  plane and frame spaces", tex 2885–2888; "the old label is identical, including the original
  ergodic label and all transported data constant on that section", tex 3023–3025);
* `pidx` (D/G): the index of the Grassmannian/frame patch of the datum ("finite patches for the
  Grassmannians, including that of `G`, with continuous local choices of complements",
  tex 2848–2850);
* `pc` (G): smooth local coordinates of the plane `P = F^⊥` in that patch ("the same cell of the
  plane `P = F^⊥`, of side comparable to `c e^{-m}` in smooth local coordinates", tex 2868–2870);
* `gc` (G): coordinates of the graph `D/S` over `P` into `Q` ("if `Q ≠ 0`, the same cell of the
  graph `D/S` over `P` into `Q`, at side `c_r d`", tex 2871–2872; take `r' = 0` when `Q = 0`:
  "When `Q = 0` all `Q` terms and meshes disappear", tex 2879);
* `c, cr` (D): the widths ("The widths `c, c_r` are small and fixed", tex 2877);
* `δ` (D): the side of the coarse first-row cell of the message ("a coarse first-row cell of fixed
  diameter below the continuation margin", Def 9.1(c)(1), tex 3601–3602). -/
structure CodeIn (P : PlaqueAtlas G Wf p) where
  LC : LabelCode (unitAreaLocus A)
  lblR : ℕ × P.𝒜 → Measure (unitAreaLocus A)
  hlblR : Measurable lblR
  pidx : ℕ × P.𝒜 → ℕ
  hpidx : Measurable pidx
  r : ℕ
  pc : ℕ × P.𝒜 → Fin r → ℝ
  hpc : Measurable pc
  r' : ℕ
  gc : ℕ × P.𝒜 → Fin r' → ℝ
  hgc : Measurable gc
  c : ℝ
  hc : 0 < c
  cr : ℝ
  hcr : 0 < cr
  δ : ℝ
  hδ : 0 < δ

namespace CodeIn

variable {P : PlaqueAtlas G Wf p} (C : CodeIn P)

/-- the space of matching bins: label code, patch index, plane cell, graph cell -/
abbrev Bin : Type := ℝ × ℕ × (Fin C.r → ℤ) × (Fin C.r' → ℤ)

/-- the space of message cells: patch index, plane cell, graph cell, coarse first-row cell -/
abbrev Cell : Type := ℕ × (Fin C.r → ℤ) × (Fin C.r' → ℤ) × (Fin p → ℤ)

instance : StandardBorelSpace C.Bin := inferInstance
instance : Countable C.Cell := inferInstance
instance : MeasurableSingletonClass C.Cell := inferInstance

/-- **the matching bins `ψ_m(a)`** ("Write `ψ_m(a)` for the tuple consisting of `η`, the common
patch indices and the matching bins at the prescribed integer `m`", tex 2897–2899): the label
code, the patch index, the plane cell of side `c e^{-m}` and the graph cell of side `c_r e^{-j}` -/
noncomputable def ψS (_N j : ℕ) (m : ℤ) (a : ℕ × P.𝒜) : C.Bin :=
  (C.LC.code (C.lblR a), C.pidx a, cellZ (C.c * Real.exp (-(m : ℝ))) (C.pc a),
    cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc a))

theorem measurable_ψS (N j : ℕ) (m : ℤ) : Measurable (C.ψS N j m) :=
  (C.LC.hcode.comp C.hlblR).prodMk (C.hpidx.prodMk
    ((measurable_cellZ _ C.hpc).prodMk (measurable_cellZ _ C.hgc)))

/-- **the cell of the message** (Definition 9.1(c)(1)–(2)): patch index, the plane and graph cells
used by the matching kernel at the integer `m`, and the coarse first-row cell of side `δ` -/
noncomputable def cellS (_N j : ℕ) (m : ℤ) (y : (ℕ × P.𝒜) × (Fin p → ℝ)) : C.Cell :=
  (C.pidx y.1, cellZ (C.c * Real.exp (-(m : ℝ))) (C.pc y.1),
    cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc y.1), cellZ C.δ y.2)

theorem measurable_cellS (N j : ℕ) (m : ℤ) : Measurable (C.cellS N j m) :=
  (C.hpidx.comp measurable_fst).prodMk ((measurable_cellZ _ (C.hpc.comp measurable_fst)).prodMk
    ((measurable_cellZ _ (C.hgc.comp measurable_fst)).prodMk (measurable_cellZ _ measurable_snd)))

/-- **the bin decoded from the message and the side information** ("The data defining `ψ_m` in
(eq:experiment) are determined by the message and the side information", tex 3687–3688; "The
time, the terminal chart and the ergodic label are common side information", Def 9.1(c)) -/
noncomputable def binOfS (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (_N _j : ℕ)
    (ζ : unitAreaLocus A) (mc : ℤ × C.Cell) : C.Bin :=
  (C.LC.code (lab ζ), mc.2.1, mc.2.2.1, mc.2.2.2.1)

/-- the bin decoded from the message of a datum is its matching bin, once the label of the datum
is the side-information label -/
theorem binOfS_cellS (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (N j : ℕ)
    (ζ : unitAreaLocus A) (m : ℤ) (y : (ℕ × P.𝒜) × (Fin p → ℝ))
    (hl : C.lblR y.1 = lab ζ) :
    C.binOfS lab N j ζ (m, C.cellS N j m y) = C.ψS N j m y.1 := by
  simp only [binOfS, cellS, ψS, hl]

end CodeIn

end Coding

section Rest

open Dynamics Moduli Thm18 StratumSkel StratumDisc StratumDisc2 StratumCharts ExperimentCore
  DiscreteAssembly StageChartsV2 StageCodingV3 GeomAtlas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ}

/-- **the depth exponent at the partner**, pinned: `β_j(y) = -W_j(θ_j y) = log D_j` at the point
`θ_j y` reached by transport of the timed datum `y` to time zero ("Here `b_j'` is computed on the
actual partner orbit in the fixed frames", tex 3264; "Let `W_j = -log D_j`", tex 2862; "At a source
`ω = (a, x)` the trajectory, hence its history, is determined by transport to time zero",
tex 2905) -/
noncomputable def betaS (P : PlaqueAtlas G Wf p) (W : ℕ → unitAreaLocus A → ℝ) (_N j : ℕ)
    (y : (ℕ × P.𝒜) × (Fin p → ℝ)) : ℝ :=
  -W j (PlaqueAtlasT.toZero P j y)

theorem measurable_betaS (P : PlaqueAtlas G Wf p) {W : ℕ → unitAreaLocus A → ℝ}
    (hW : ∀ i, Measurable (W i)) (N j : ℕ) : Measurable (betaS P W N j) :=
  ((hW j).comp (PlaqueAtlasT.measurable_toZero P j)).neg

/-- **The part of the global charts that the proof of Theorem 1.10 uses**. The global charts supply
the readings of the earlier points, the retained set with its two losses, the bound on `q_j`, the
first visit `j₀` and the depth at the earlier point (`betaS`). The matching of labels, the
corrected partner (Section 8.3), the branch cover of Lemma 8.5 and the depth configuration of Lemma
8.4 are used **patch by patch** ("Fix `j`, `N` and one chart patch", tex 2887; "Use one fixed patch
at a time", tex 2937; "Fix the earlier and terminal marked charts throughout", tex 3227) and are
asked in `DiscreteBuilder24.PatchBranchIn`.

* `hW` (D): the depth exponent `W_j = -log D_j` is measurable (tex 2862);
* `j₀` (D): late visits (tex 4068–4070);
* `qn, hqn, Cq` (D): the norm `‖q_j‖` at the visit and its bound (tex 3364);
* `Rg, hRg` (D): the retained compact, margin and operator bounds (tex 3355–3363);
* `hqn1`: `‖q_j‖ ≥ dist(q_j, G) = 1` at the retained data (tex 3167; after a restriction of `Rg` it
  follows from the almost sure statement, `Sat6Charts.loss_geOne`);
* `ηq, hηq`: Corollary 5.9 for the stage measure ("Bound `q_j` using Corollary 5.9", tex 3364);
* `εG, hεG`: the loss of the retained set ("Their simultaneous retention costs arbitrarily little,
  by inner regularity and Lemma 8.5", tex 3361–3363), at every visit; the paper asks its average
  (Convention 8.1, tex 2926–2933; averaged form: `Sec08_Matching/ChartLayer.lean`).

`Sat6Charts.exists_chartRestIn` constructs it on a real plaque atlas for every `μ`.  The
parameters `_Bst`, `_C` (block length of the depth rule, cells of the message) do not occur in the
fields; they are kept so that the signature of the builders is unchanged. -/
structure ChartRestIn (P : PlaqueAtlas G Wf p) (ρ : Measure (unitAreaLocus A))
    [IsFiniteMeasure ρ] (W : ℕ → unitAreaLocus A → ℝ) (_Bst : ℝ) (_C : CodeIn P) where
  hW : ∀ i, Measurable (W i)
  j₀ : ℕ
  qn : ℕ → unitAreaLocus A → ℝ
  hqn : ∀ j, Measurable (qn j)
  Cq : ℝ
  Rg : Set ((ℕ × P.𝒜) × (Fin p → ℝ))
  hRg : MeasurableSet Rg
  hqn1 : ∀ y ∈ Rg, 1 ≤ qn y.1.1 (PlaqueAtlasT.toZero P y.1.1 y)
  ηq : ℝ≥0∞
  hηq : ∀ j, ρ {ω | Cq < qn j ω} ≤ ηq
  εG : ℝ≥0∞
  hεG : ∀ j, ρ (PlaqueAtlasT.earlyPt P j ⁻¹' Rgᶜ) ≤ εG

namespace ChartRestIn

variable {P : PlaqueAtlas G Wf p} {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ]
  {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {C : CodeIn P}

/-- **The chart record of the builders over the used part**: the record type `ChartRestV2` has
fields for a matching of the global labels which the discrete case does not use; they are filled
here with exact bins (`ψ = id`), the source itself as partner and one branch, and **carry no
information** (the matching of the proof is that of the patches).  `β = betaS`. -/
noncomputable def toV2 (CI : ChartRestIn P ρ W Bst C) : ChartRestV2 P ρ W Bst where
  𝒲 := ℕ × P.𝒜
  Outer := fun _ => univ
  hO := fun _ => MeasurableSet.univ
  hHO := fun _ => subset_univ _
  hW := CI.hW
  ψ := fun _ _ _ a => a
  hψ := fun _ _ _ => measurable_id
  j₀ := CI.j₀
  Φp := fun _ _ q => q.1.2
  hΦp := fun _ _ => measurable_snd.comp measurable_fst
  𝒯 := Unit
  C₁ := 1
  hC₁ := ENNReal.one_ne_top
  qn := CI.qn
  hqn := CI.hqn
  Cq := CI.Cq
  Rg := CI.Rg
  hRg := CI.hRg
  hbranch := fun N j m _ => by
    filter_upwards [ae_matchKernel_fiber _ (measurable_id : Measurable fun a : ℕ × P.𝒜 => a)]
      with q hq
    refine ⟨fun _ => univ, fun _ x => x, fun _ => univ, fun _ => MeasurableSet.univ,
      fun T T' hTT' => absurd (Subsingleton.elim T T') hTT', fun _ x _ => mem_univ x,
      fun _ E _ => ?_, fun x _ _ _ => ⟨(), mem_univ x, rfl⟩⟩
    rw [univ_inter, preimage_id', one_mul, show q.2 = q.1 from hq]
  β := betaS P W
  hβ := measurable_betaS P CI.hW
  Nexc := fun _ _ => ∅
  hNexc := fun _ _ => measure_empty
  E₀ := ℝ
  E := ℝ
  depth := fun N j _ q hH hg _ hψq _ => by
    have he : q.2 = q.1.1 := hψq
    have hj : q.1.1.1 = j := hH.1
    refine ⟨trivialDepthPre CI.Cq, Real.exp (-W j (PlaqueAtlasT.toZero P j q.1)), rfl, ?_,
      Real.exp_pos _, ?_, ?_⟩
    · show ‖(1 : ℝ)‖ ≤ _
      rw [norm_one]; have h := CI.hqn1 _ hg; rwa [hj] at h
    · show _ = -Real.log (_ * 1)
      rw [mul_one, Real.log_exp, neg_neg]
    · show -W j (PlaqueAtlasT.toZero P j (q.2, q.1.2)) = Real.log (_ * 1)
      rw [mul_one, Real.log_exp, he]
  ηq := CI.ηq
  hηq := CI.hηq
  εG := CI.εG
  hεG := CI.hεG

@[simp] theorem toV2_β (CI : ChartRestIn P ρ W Bst C) : CI.toV2.β = betaS P W := rfl

end ChartRestIn

end Rest

section Stage

open Dynamics Moduli Thm18 StratumSkel StratumDisc StratumDisc2 StratumCharts ExperimentCore
  DiscreteAssembly StageChartsV2 StageCodingV3 GeomAtlas PlaqueLabel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ}

/-- the label carried by a timed plaque datum of an atlas with labels: the label of the plaque,
transported to time zero, `(a_j)_* lbl(a)` -/
noncomputable def lblR_of_atlas {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    (LA : LabelAtlasL G lab Wst p) (a : ℕ × LA.𝒜) : Measure (unitAreaLocus A) :=
  (LA.lbl a.2).map fun y => SL2.aSL (a.1 : ℝ) • y

theorem measurable_lblR_of_atlas {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    (LA : LabelAtlasL G lab Wst p) : Measurable (lblR_of_atlas LA) := by
  refine measurable_from_prod_countable_right fun n => ?_
  have h1 : Measurable fun η : Measure (unitAreaLocus A) =>
      η.map fun y : unitAreaLocus A => SL2.aSL (n : ℝ) • y :=
    Measure.measurable_map _ (measurable_smul_unitArea (A := A) _)
  exact h1.comp LA.hlbl

end Stage

end ChartRestStage
end RationalBilliards
