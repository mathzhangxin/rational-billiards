/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PatchesCoverBoxes
import RationalBilliards.Sec09_Counting.DiscreteMessageCode

/-!
# The patches of the relative stage exist

`exists_patchAsk`: patches of the plaque atlas with cubes of small side, with a message code that
determines a given coarse patch index (tex 2942–2957, 3101, 4056–4057, 4745–4751, 4783–4785,
4886–4887). The constants are chosen in one order: the compact set, the side of the cubes and the
margins, the bound of the rows, the shares of the loss, and last the first visit.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat16Rel

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StratumSkel StratumDisc StratumDisc2
  DiscreteAssembly Thm18 Thm18.StratumInputs LabelMeas PatchCharts DiscreteBuilder21
  DiscreteBuilder24 StageMixedV6 ChartRestStage GeomAtlas GeomCharts GeomPatches Sat10Inc Sat11Com
  Sat12Rel PlaqueLabel Rel24

/-- a positive number below `a / A` -/
lemma exists_mul_le {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) : ∃ x : ℝ, 0 < x ∧ x * A ≤ a := by
  refine ⟨a / (A + 1), by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **The compact bounds of Lemma 8.5** (C; "Choose compact transverse bounds before a sufficiently
small fixed `c`", tex 4784–4785): the size `ηp` (below a further bound `e₁`) and the slope `β` after
`M, Cx, Cy, c₁, C₂, ηm` -/
theorem exists_bd85 {ω₀ M Cx Cy c₁ C₂ ηm e₁ : ℝ} (hω : 0 ≤ ω₀) (hM : 0 ≤ M) (hx : 0 ≤ Cx)
    (hy : 0 ≤ Cy) (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) (hm : 0 < ηm) (he : 0 < e₁) :
    ∃ B : Sat13Rel.Bd85 ω₀, B.M = M ∧ B.Cx = Cx ∧ B.Cy = Cy ∧ B.c₁ = c₁ ∧ B.C₂ = C₂ ∧ B.ηm = ηm ∧
      0 < B.ηp ∧ 0 < B.β ∧ ω₀ * (3 * Cx) * B.ηp ≤ e₁ := by
  have ha : 0 < min (1 / 2) (c₁ * ηm / 2) := lt_min (by norm_num) (by positivity)
  obtain ⟨β, hβ, h1⟩ := exists_mul_le (A := (1 + 2 * M) + ω₀ * (M * (2 * Cx)) * Cy +
    4 * (1 + M) * Cx) (by positivity) ha
  obtain ⟨ηp, hηp, h2⟩ := exists_mul_le (A := ω₀ * (3 * Cx) + (1 + 2 * (ω₀ * (3 * Cx)) * (3 * Cx)))
    (by positivity) (lt_min ha he)
  have k1 := h1.trans (min_le_left _ _)
  have k2 := h1.trans (min_le_right _ _)
  have k3 := (h2.trans (min_le_left _ _)).trans (min_le_left _ _)
  have k4 := (h2.trans (min_le_left _ _)).trans (min_le_right _ _)
  have k5 := h2.trans (min_le_right _ _)
  have n1 : 0 ≤ β * (1 + 2 * M) := by positivity
  have n2 : 0 ≤ β * (ω₀ * (M * (2 * Cx)) * Cy) := by positivity
  have n3 : 0 ≤ β * (4 * (1 + M) * Cx) := by positivity
  have n4 : 0 ≤ ηp * (ω₀ * (3 * Cx)) := by positivity
  have n5 : 0 ≤ ηp * (1 + 2 * (ω₀ * (3 * Cx)) * (3 * Cx)) := by positivity
  rw [mul_add, mul_add] at k1 k2
  rw [mul_add] at k3 k4 k5
  exact ⟨{ M := M, β := β, Cx := Cx, Cy := Cy, ηp := ηp, ηm := ηm, c₁ := c₁, C₂ := C₂
           pos := ⟨hM, hβ.le, hx, hy, hc₁, hC₂⟩
           small := ⟨by linarith, by nlinarith, by nlinarith, by nlinarith⟩ },
    rfl, rfl, rfl, rfl, rfl, rfl, hηp, hβ, by show ω₀ * (3 * Cx) * ηp ≤ e₁; nlinarith⟩

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **The message code of a relative stage** (D; tex 4783–4784, 4935–4936): the label of the plaque
with a Borel code of the labels, the visit and the coarse patch index, no cells of an absolute plane
(`W = 0`), the cells of side `cr` of the plane `D` read by the entries of its projector, the coarse
first-row cells of side `δ` -/
noncomputable def relCode (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {pidx : Code I.G → ℕ}
    (hp : Measurable pidx) {cr δ : ℝ} (hcr : 0 < cr) (hδ : 0 < δ) : CodeIn (atl D Wf) where
  LC := labelCode_unitAreaLocus (g := g) (κ := κ)
  lblR := lblR_of_atlas D.toLabelAtlasL
  hlblR := measurable_lblR_of_atlas D.toLabelAtlasL
  pidx := fun a => Nat.pair a.1 (pidx a.2)
  hpidx := (Measurable.of_discrete (f := fun q : ℕ × ℕ => Nat.pair q.1 q.2)).comp
    (measurable_fst.prodMk (hp.comp measurable_snd))
  r := 0
  pc := fun _ => 0
  hpc := measurable_const
  r' := I.G.V.dV * I.G.V.dV
  gc := fun a => StageIncV3.projCoord rfl (StageIncV3.planeOf I.G (atl D Wf) rfl a)
  hgc := Sat15Disc.measurable_prD I.G (atl D Wf) (K := Sat13Rel.K85 I.G) rfl
  c := 1
  hc := one_pos
  cr := cr
  hcr := hcr
  δ := δ
  hδ := hδ

set_option maxHeartbeats 1000000 in
/-- **The patches of a relative stage exist** (C, constructed; tex 2942–2957, 4056–4057,
4783–4785), see the head of the file.

`hTm`: the terminal cutoff at any loss (`Sat14Rel.exists_term_loss`); `hLs`: the marked terminal
points in a compact set inside the fundamental domain at any loss (`SecRegAt.exists_compact`). -/
theorem exists_patchAsk (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G) (hιs : Sat11Mix.SecIso I.G)
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
    (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)] {ε εunc : ℝ≥0∞}
    {Cr : Set (unitAreaLocus A)} (hC : Sat13Rel.RegCpt I.G ν lab S ε Cr) (hε : εunc ≠ 0) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (hL : 0 < L), L ≤ L₀ → ∀ {nP : ℕ}
      {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ}
      (P57 : Sat11Rel.Plane57 I.G PS) (s : ℕ) (Lo : Sat15Rel.SrcLo I.G PS (stageMeas ν lab S)),
      (∀ e : ℝ≥0∞, e ≠ 0 → ∃ C : ℝ, stageMeas ν lab S (Sat14Rel.TmC PS P57 C)ᶜ ≤ e) →
      (∀ e : ℝ≥0∞, e ≠ 0 → ∃ Ls : Set I.G.Mt, IsCompact Ls ∧ Ls ⊆ interior (fdom I.G) ∧
        stageMeas ν lab S {Y | I.G.sec Y ∉ Ls} ≤ e) →
      ∀ {pidx : Code I.G → ℕ}, Measurable pidx → ∀ {δ : ℝ}, 0 < δ →
        ∃ Q : PatchAsk (withSide D L hL) Wf ν S εunc Cr P57 s Lo, Q.CodeTie pidx δ Q.C.cr := by
  obtain ⟨U, hU, hUc, hCU⟩ := hC.reg
  obtain ⟨Kb, hKb, -, L₀, h0, h⟩ :=
    Sat15Com.exists_relPatches I7 hι hιs D Wf hU hUc hC.cpt hCU
  refine ⟨L₀, h0, fun L hL hLL nP PS P57 s Lo hTm hLs pidx hpx δ hδ => ?_⟩
  obtain ⟨ρ, hρ, δ₀, hδ₀, c₁, hc₁, C₂, hC₂, hP⟩ := h L hL hLL
  have hd0 : (0 : ℝ) ≤ I.G.V.dV := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  -- the bounds over the compact set
  have hcx := (Sat15Rel.cptC_spec (G := I.G) hKb).1
  have hcx0 : 0 ≤ Sat15Rel.cptC I.G hKb := zero_le_one.trans hcx
  -- the shares
  obtain ⟨e, he0, het, he⟩ : ∃ e : ℝ≥0∞, e ≠ 0 ∧ e ≠ ⊤ ∧ 4 * (0 + e + e + e + (e + e)) ≤ εunc := by
    refine ⟨min (εunc / 24) 1, (lt_min (ENNReal.div_pos hε (by norm_num)) one_pos).ne',
      (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne, ?_⟩
    calc 4 * (0 + min (εunc / 24) 1 + min (εunc / 24) 1 + min (εunc / 24) 1 +
          (min (εunc / 24) 1 + min (εunc / 24) 1)) = 20 * min (εunc / 24) 1 := by ring
      _ ≤ 24 * (εunc / 24) := mul_le_mul' (by norm_num) (min_le_left _ _)
      _ ≤ εunc := ENNReal.mul_div_le
  have her : 0 < e.toReal := ENNReal.toReal_pos he0 het
  -- the terminal cutoff, the compact set of terminal points, the transverse bound
  obtain ⟨Cσ, hCσ⟩ := hTm e he0
  obtain ⟨Ls, hLs, hLf, hLe⟩ := hLs e he0
  set M := max (Sat15Rel.trM (Sat15Rel.cptC I.G hKb) (Lo.C (2 * (Cσ ^ 3) ^ 2) e).1
    (Lo.C (2 * (Cσ ^ 3) ^ 2) e).2) 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  -- the margin of the cube coordinates
  obtain ⟨m₁, hm₁, hm₁'⟩ := exists_mul_le (A := 2 * (p : ℝ)) (by positivity) her
  have hmp : 0 < min m₁ δ₀ := lt_min hm₁ hδ₀
  -- the numbers of the continuation
  obtain ⟨hη₁, hβ₁, -⟩ := Lo.cont.num_spec hKb hLs hLf hρ hM0 hcx0 (le_max_right Cσ 0)
  -- the size of the patches and the slope
  obtain ⟨B, b1, b2, b3, b4, b5, b6, hηp, hβ, b7⟩ := exists_bd85
    (ω₀ := ‖Sat6RelRankOne.formCLM (StageDiscV7.omK I.G (K := Sat13Rel.K85 I.G) rfl)‖)
    (ContinuousLinearMap.opNorm_nonneg _) hM0 hcx0 hcx0 hc₁ (C₂ := (I.G.V.dV + 1) * C₂)
    (by positivity) hmp hη₁
  have hbox : 0 < (Sat15Rel.boxNum hKb hρ).2 :=
    (Sat15Rel.exists_patchBox_num hKb hρ).choose_spec.2.1
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_mul_le (A := (I.G.V.dV : ℝ) + 1) (by positivity) hηp
  set r := min (min r₁ (Lo.cont.num Kb Ls ρ M (Sat15Rel.cptC I.G hKb) (max Cσ 0)).1)
    (Sat15Rel.boxNum hKb hρ).2 with hr
  have hr0 : 0 < r := lt_min (lt_min hr₁ hη₁) hbox
  obtain ⟨Kp, Ap, hAp, hfull, hcub, hcov, hpair⟩ := hP δ₀ le_rfl r hr0
  -- the side of the cells
  obtain ⟨cr, hcr, hcr'⟩ := exists_mul_le (A := 2 * ((I.G.V.dV : ℝ) * I.G.V.dV)) (by positivity)
    (lt_min hβ hβ₁)
  have hexp : Real.exp (-((Lo.J (2 * (Cσ ^ 3) ^ 2) e : ℕ) : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg _))
  let C := relCode (withSide D L hL) Wf hpx hcr hδ
  refine ⟨{
    Bst := 0
    Rc := Sat7Rel.RelRet.trivial _ _ (Lo.J (2 * (Cσ ^ 3) ^ 2) e)
    C := C
    hC := rfl
    Kp := Kp
    Ap := Ap
    hAp := hAp
    hfull := hfull
    cp := fun _ _ j q => matchCode C j q.2
    hcp := fun _ _ j => (measurable_matchCode C j).comp measurable_snd
    hr' := rfl
    hgc := fun _ => rfl
    hcpm := fun _ _ _ _ => rfl
    Cσ := Cσ
    B85 := B
    ρs := ρ
    hρs := hρ
    rp := r
    δs := δ₀
    hδs := by rw [b6]; exact min_le_right _ _
    hcsm := by
      have h1 : 0 ≤ 2 * ((I.G.V.dV : ℝ) * I.G.V.dV) := by positivity
      calc _ = cr * (2 * ((I.G.V.dV : ℝ) * I.G.V.dV)) *
            Real.exp (-((Lo.J (2 * (Cσ ^ 3) ^ 2) e : ℕ) : ℝ)) := by
              show 2 * ((I.G.V.dV : ℝ) * I.G.V.dV * (cr * _)) = _
              ring_nf; rfl
        _ ≤ cr * (2 * ((I.G.V.dV : ℝ) * I.G.V.dV)) * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ _ := by rw [mul_one]; exact hcr'.trans (min_le_left _ _)
    Lc := Kb
    hLc := hKb
    hpair := fun i a ha a' ha' => by
      rw [b4, b5, mul_div_cancel_left₀ _ (by positivity : ((I.G.V.dV : ℝ) + 1) ≠ 0)]
      exact hpair i a ha a' ha'
    hCy := fun q hq => by rw [b3]; exact ((Sat15Rel.cptC_spec (G := I.G) hKb).2.1 q hq).2
    hrp := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
        (by positivity)).trans hr₁'
    hrbox := min_le_right _ _
    hCx := b2.ge
    εT := e
    hεT := he0
    hM := by rw [b1]; exact le_max_left _ _
    Lσ := Ls
    hLσ := hLs
    hLσf := hLf
    hJ₀ := le_rfl
    hη₁ := by rw [b1, b2]; exact b7
    hrη := by rw [b1, b2]; exact (min_le_left _ _).trans (min_le_right _ _)
    hβ₁ := by
      rw [b1, b2]
      calc _ = cr * (2 * ((I.G.V.dV : ℝ) * I.G.V.dV)) := by
            show 2 * ((I.G.V.dV : ℝ) * I.G.V.dV * cr) = _
            ring
        _ ≤ _ := hcr'.trans (min_le_right _ _)
    hcov := hcov
    hRcl := by
      refine le_trans ?_ he
      refine mul_le_mul_right ?_ 4
      refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl hCσ) hLe) ?_) le_rfl
      rw [b6]
      refine ENNReal.ofReal_le_of_le_toReal (le_trans ?_ hm₁')
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity) }, ?_⟩
  exact ⟨fun _ => rfl, rfl, rfl, rfl⟩

end Sat16Rel
end RationalBilliards
