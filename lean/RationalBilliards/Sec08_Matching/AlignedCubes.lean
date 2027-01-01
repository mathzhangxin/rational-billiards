/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.GlobalCharts
import RationalBilliards.Sec08_Matching.PatchesCoverHits
import RationalBilliards.Sec09_Counting.EarlierLawsDisintegration
import RationalBilliards.Sec08_Matching.CommonDepth

/-!
# Fine aligned cubes: the reading of a patch and the global plaque datum

Paper, tex 2894 ("the plaque datum is intrinsic"), 2937–2957 (cubes of a small side in inner
patches).  The plaque atlas of a discrete stage is fixed before the compact restriction, so its
cubes
may be larger than the margin of the section over that restriction.  A patch reads the earlier point
with cubes of the side `L/(n+1)`, aligned with those of the atlas:

* `sub D n`: the atlas with this side; `glT`: the global (timed) plaque datum of a fine one;
  `glT_earlyPt`: at a hit it is the datum of the source (`ChartRestStage.rd_eq_glCode`);
* `toZ`, `fromZ`: the change of the cube coordinate; `toZ_earlyPt`: the global coordinate of the
  source from its fine one.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Disc

open Sat10Inc ChartRestStage
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (n : ℕ)

/-- **the atlas with aligned cubes of the side `L/(n+1)`** (D; tex 2943–2950) -/
noncomputable def sub : AtlasData I.G lab Wst p :=
  withSide D (D.L / ((n + 1 : ℕ) : ℝ)) (div_pos D.hL (Nat.cast_pos.2 n.succ_pos))

lemma sub_L : D.L = ((n + 1 : ℕ) : ℝ) * (sub D n).L := by
  show D.L = ((n + 1 : ℕ) : ℝ) * (D.L / ((n + 1 : ℕ) : ℝ))
  have : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  field_simp

/-- **the global timed plaque datum of a fine one** (tex 2894) -/
noncomputable def glT (a : ℕ × (atl (sub D n) Wf).𝒜) : ℕ × (atl D Wf).𝒜 := (a.1, glCode D a.2)

lemma measurable_glT : Measurable (glT D Wf n) :=
  measurable_fst.prodMk ((measurable_glCode D).comp measurable_snd)

/-- at a hit the global datum of the fine label is the datum of the source -/
theorem glT_earlyPt (j : ℕ) {ω : unitAreaLocus A} (h : ω ∈ goodAt I.G j) :
    glT D Wf n (PlaqueAtlasT.earlyPt (atl (sub D n) Wf) j ω).1 =
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 := by
  have h1 : (atl (sub D n) Wf).earlyPt j ω = (sub D n).rd (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by
    simp only [PlaqueAtlas.earlyPt, h, ↓reduceIte]; rfl
  have h2 : (atl D Wf).earlyPt j ω = D.rd (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by
    simp only [PlaqueAtlas.earlyPt, h, ↓reduceIte]; rfl
  show ((j, glCode D ((atl (sub D n) Wf).earlyPt j ω).1) : ℕ × Code I.G) =
    (j, ((atl D Wf).earlyPt j ω).1)
  rw [h1, h2]
  exact congrArg (Prod.mk j) (rd_eq_glCode D (sub D n).hL n.succ_pos (sub_L D n) h.2).symm

/-- the place of a fine cube in the global cube that contains it -/
noncomputable def off (a : ℕ × (atl (sub D n) Wf).𝒜) (k : Fin p) : ℝ :=
  Int.fract ((D.frm a.2 k ⬝ᵥ (a.2 : Code I.G).2.1) / D.L)

/-- the global cube coordinate from the fine one -/
noncomputable def toZ (a : ℕ × (atl (sub D n) Wf).𝒜) (z : Fin p → ℝ) : Fin p → ℝ :=
  fun k => z k / ((n + 1 : ℕ) : ℝ) + off D Wf n a k

/-- the fine cube coordinate from the global one -/
noncomputable def fromZ (a : ℕ × (atl (sub D n) Wf).𝒜) (z : Fin p → ℝ) : Fin p → ℝ :=
  fun k => ((n + 1 : ℕ) : ℝ) * (z k - off D Wf n a k)

lemma toZ_fromZ (a : ℕ × (atl (sub D n) Wf).𝒜) (z : Fin p → ℝ) :
    toZ D Wf n a (fromZ D Wf n a z) = z := by
  funext k
  have : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  simp only [toZ, fromZ]
  field_simp
  ring

lemma measurable_off : Measurable (off D Wf n) := by
  refine measurable_pi_iff.2 fun k => ?_
  have h1 : Measurable fun a : ℕ × (atl (sub D n) Wf).𝒜 => D.frm a.2 k :=
    (measurable_pi_apply k).comp (D.measurable_frm.comp measurable_snd)
  have h2 : Measurable fun a : ℕ × (atl (sub D n) Wf).𝒜 => (a.2 : Code I.G).2.1 :=
    (measurable_fst.comp measurable_snd).comp measurable_snd
  exact measurable_fract.comp ((Sat8Depth.FlatLineIn.measurable_dot h1 h2).div_const _)

lemma measurable_toZ : Measurable fun y : (ℕ × (atl (sub D n) Wf).𝒜) × (Fin p → ℝ) =>
    toZ D Wf n y.1 y.2 :=
  measurable_pi_iff.2 fun k => (((measurable_pi_apply k).comp measurable_snd).div_const _).add
    ((measurable_pi_apply k).comp ((measurable_off D Wf n).comp measurable_fst))

lemma measurable_fromZ : Measurable fun y : (ℕ × (atl (sub D n) Wf).𝒜) × (Fin p → ℝ) =>
    fromZ D Wf n y.1 y.2 :=
  measurable_pi_iff.2 fun k => (((measurable_pi_apply k).comp measurable_snd).sub
    ((measurable_pi_apply k).comp ((measurable_off D Wf n).comp measurable_fst))).const_mul _

/-- **the global coordinate of a hit from its fine coordinate** -/
theorem toZ_earlyPt (j : ℕ) {ω : unitAreaLocus A} (h : ω ∈ goodAt I.G j) :
    toZ D Wf n (PlaqueAtlasT.earlyPt (atl (sub D n) Wf) j ω).1
      (PlaqueAtlasT.earlyPt (atl (sub D n) Wf) j ω).2 =
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 := by
  set q := I.G.sec (SL2.aSL (-(j : ℝ)) • ω) with hq
  have h1 : (atl (sub D n) Wf).earlyPt j ω = ((sub D n).codeOf q, (sub D n).zq q) := by
    simp only [PlaqueAtlas.earlyPt, h, ↓reduceIte]
    exact (sub D n).rd_of_complete h.2
  have h2 : (atl D Wf).earlyPt j ω = (D.codeOf q, D.zq q) := by
    simp only [PlaqueAtlas.earlyPt, h, ↓reduceIte]
    exact D.rd_of_complete h.2
  have e1 : (PlaqueAtlasT.earlyPt (atl (sub D n) Wf) j ω).1 = (j, (sub D n).codeOf q) :=
    congrArg (fun x : Code I.G × (Fin p → ℝ) => ((j, x.1) : ℕ × Code I.G)) h1
  have e2 : (PlaqueAtlasT.earlyPt (atl (sub D n) Wf) j ω).2 = (sub D n).zq q :=
    congrArg (fun x : Code I.G × (Fin p → ℝ) => x.2) h1
  have e3 : (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 = D.zq q :=
    congrArg (fun x : Code I.G × (Fin p → ℝ) => x.2) h2
  rw [e1, e2, e3]
  funext k
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  have hL0 : D.L ≠ 0 := D.hL.ne'
  have hfr : D.frm ((sub D n).codeOf q) = D.frq q := (sub D n).frm_codeOf h.2
  have hw : D.frq q k ⬝ᵥ (sub D n).w0q q = D.frq q k ⬝ᵥ D.wq q -
      (sub D n).L * Int.fract ((D.frq q k ⬝ᵥ D.wq q) / (sub D n).L) :=
    dot_cubeBase (D.frq q) (D.F.orth _ _) (sub D n).L (D.wq q) k
  have hs : (sub D n).L = D.L / ((n + 1 : ℕ) : ℝ) := rfl
  set t := (D.frq q k ⬝ᵥ D.wq q) / D.L with ht
  have ht' : (D.frq q k ⬝ᵥ D.wq q) / (sub D n).L = ((n + 1 : ℕ) : ℝ) * t := by
    rw [hs, ht]; field_simp
  show (Int.fract ((D.frq q k ⬝ᵥ D.wq q) / (sub D n).L)) / ((n + 1 : ℕ) : ℝ) +
    Int.fract ((D.frm ((sub D n).codeOf q) k ⬝ᵥ (sub D n).w0q q) / D.L) = Int.fract t
  rw [hfr, hw, ht']
  have h3 := fract_add_mul_fract_floor_div (((n + 1 : ℕ) : ℝ) * t) n.succ_pos
  have h4 : (D.frq q k ⬝ᵥ D.wq q - (sub D n).L * Int.fract (((n + 1 : ℕ) : ℝ) * t)) / D.L =
      (⌊((n + 1 : ℕ) : ℝ) * t⌋ : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    rw [← Int.self_sub_fract (((n + 1 : ℕ) : ℝ) * t), hs, ht]
    field_simp
  rw [h4]
  have h5 : ((n + 1 : ℕ) : ℝ) * t / ((n + 1 : ℕ) : ℝ) = t := by field_simp
  rw [show n.succ = n + 1 from rfl, h5] at h3
  field_simp
  linarith

end Sat14Disc
end RationalBilliards
