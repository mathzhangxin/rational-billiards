/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.LimitGeometry
import RationalBilliards.Sec08_Matching.InnerRegularity
import RationalBilliards.Sec08_Matching.LiftedSegment

/-!
# The limiting position of two terminal centres

Paper, tex 3417–3452.

* `liftSeg_shift`: the segment from `q` to `a_{-log κ} H_w q`, `w ∈ y^⊥`, lifts: "the enlarged chart
  has room to undo the small diagonal shift … the convex slice at fixed row puts the centers on the
  same marked component";
* `pos_of_shift`: `a_{-log κ} H_w q` with `w = t e + ι_Q z + M u ∈ W⁺` has the enlarged coset of `q`
  and the coordinates `(-log κ, t, z)` centred at `q`;
* `exists_close`: **compactness**: over a compact set of centres with continuous codes, coordinates
  and frames, two centres with one label whose developed rows are within `δ` of `((X + w)/κ, κ Y)`,
  `w ∈ W⁺`, joined by a lifted segment, have codes and coordinates within `e` of the limiting
  position.
-/

open MeasureTheory Set Filter Topology Matrix Metric
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open Dynamics Moduli Thm18 GeomAtlas Sat11Com Sat9Box GeomIn717 Sat15Com
open Thm18.StratumInputs Thm18.CanonStage Thm18.CanonPlanes Thm18.GeomCoords SheetInputs
  Sat10Geom StageChartsV2 Sat16Disc

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

lemma tendsto_mulVec' {ι a b : Type*} [Fintype a] [Fintype b] {l : Filter ι}
    {M : ι → Matrix a b ℝ} {v : ι → b → ℝ} {M₀ : Matrix a b ℝ} {v₀ : b → ℝ}
    (hM : Tendsto M l (𝓝 M₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i => M i *ᵥ v i) l (𝓝 (M₀ *ᵥ v₀)) := by
  have h : Continuous fun x : Matrix a b ℝ × (b → ℝ) => x.1 *ᵥ x.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  exact (h.tendsto (M₀, v₀)).comp (hM.prodMk_nhds hv)

/-- inversion of matrices is continuous at an invertible matrix -/
lemma tendsto_inv'' {ι n : Type*} [Fintype n] [DecidableEq n] {l : Filter ι}
    {M : ι → Matrix n n ℝ} {M₀ : Matrix n n ℝ} (h : Tendsto M l (𝓝 M₀)) (hF : M₀.det ≠ 0) :
    Tendsto (fun i => (M i)⁻¹) l (𝓝 M₀⁻¹) := by
  have h3 : ContinuousAt Inv.inv M₀ := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hF
  exact Filter.Tendsto.comp h3 h

lemma tendsto_mul' {ι a b c : Type*} [Fintype b] {l : Filter ι}
    {M : ι → Matrix a b ℝ} {N : ι → Matrix b c ℝ} {M₀ : Matrix a b ℝ} {N₀ : Matrix b c ℝ}
    (hM : Tendsto M l (𝓝 M₀)) (hN : Tendsto N l (𝓝 N₀)) :
    Tendsto (fun i => M i * N i) l (𝓝 (M₀ * N₀)) := by
  have h : Continuous fun x : Matrix a b ℝ × Matrix b c ℝ => x.1 * x.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact (h.tendsto (M₀, N₀)).comp (hM.prodMk_nhds hN)

lemma tendsto_tr' {ι a b : Type*} {l : Filter ι} {M : ι → Matrix a b ℝ} {M₀ : Matrix a b ℝ}
    (hM : Tendsto M l (𝓝 M₀)) : Tendsto (fun i => (M i).transpose) l (𝓝 M₀.transpose) := by
  have h : Continuous fun x : Matrix a b ℝ => x.transpose := continuous_id.matrix_transpose
  exact (h.tendsto M₀).comp hM

/-- the developed rows of `a_{-log k} H_w q` -/
lemma dev_aShift {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) {k : ℝ} (hk : 0 < k)
    {w : Fin I.G.V.dV → ℝ} (hw : I.G.V.Ωf w (I.G.dev q).2 = 0) :
    I.G.dev (SL2.aSL (-Real.log k) • shift I q w) =
      (k⁻¹ • ((I.G.dev q).1 + w), k • (I.G.dev q).2) := by
  rw [I.G.dev_aSL, dev_shift hq hw, neg_neg, Real.exp_neg, Real.exp_log hk]

/-- **the segment to `a_{-log k} H_w q` lifts** (tex 3438–3441) -/
theorem liftSeg_shift (I7 : Sec7Inputs I.G) {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) {k : ℝ}
    (hk : 0 < k) {w : Fin I.G.V.dV → ℝ} (hw : I.G.V.Ωf w (I.G.dev q).2 = 0) :
    LiftSeg q (SL2.aSL (-Real.log k) • shift I q w) := by
  set x := (I.G.dev q).1 with hx
  set y := (I.G.dev q).2 with hy
  have hxy : I.G.V.Ωf x y = 1 := I.G.dev_area q
  -- the two scalars of the segment
  let r : ℝ → ℝ := fun s => 1 + s * (k - 1)
  let b : ℝ → ℝ := fun s => 1 + s * (k⁻¹ - 1)
  have hr : ∀ s ∈ Icc (0 : ℝ) 1, 0 < r s := fun s hs => by
    have h : r s = (1 - s) + s * k := by simp only [r]; ring
    rw [h]
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have := mul_pos h0 hk; linarith [hs.2]
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, 0 < b s := fun s hs => by
    have h : b s = (1 - s) + s * k⁻¹ := by simp only [b]; ring
    rw [h]
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have := mul_pos h0 (inv_pos.2 hk); linarith [hs.2]
  let ws : ℝ → Fin I.G.V.dV → ℝ := fun s => (b s)⁻¹ • (x + s • (k⁻¹ • (x + w) - x)) - x
  have hO : ∀ s, I.G.V.Ωf (x + s • (k⁻¹ • (x + w) - x)) y = b s := fun s => by
    simp only [map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, smul_eq_mul, hxy, hw, b]
    ring
  have hws : ∀ s ∈ Icc (0 : ℝ) 1, I.G.V.Ωf (ws s) y = 0 := fun s hs => by
    simp only [ws, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hO, hxy, inv_mul_cancel₀ (hb s hs).ne', sub_self]
  have hrc : Continuous fun s : Icc (0 : ℝ) 1 => r s := by simp only [r]; fun_prop
  have hbc : Continuous fun s : Icc (0 : ℝ) 1 => b s := by simp only [b]; fun_prop
  have hwc : Continuous fun s : Icc (0 : ℝ) 1 => ws s :=
    ((hbc.inv₀ fun s => (hb s s.2).ne').smul (continuous_const.add
      (continuous_subtypeVal.smul continuous_const))).sub continuous_const
  have hlc : Continuous fun s : Icc (0 : ℝ) 1 => -Real.log (r s) :=
    (hrc.log fun s => (hr s s.2).ne').neg
  have hdev := dev_aShift hq hk hw
  refine ⟨fun s => SL2.aSL (-Real.log (r s)) • shift I q (ws s), ?_, ?_, ?_, fun s => ?_⟩
  · exact I.G.act_cont.comp ((SL2.continuous_aSL.comp hlc).prodMk ((continuous_shift I7
      hq).comp hwc))
  · have e0 : ws 0 = 0 := by simp [ws, b]
    have e1 : r 0 = 1 := by simp [r]
    show SL2.aSL (-Real.log (r 0)) • shift I q (ws 0) = q
    rw [e0, e1, Real.log_one, neg_zero, SL2.aSL_zero, one_smul]
    exact hq.choose_spec.2.2 _ _ (comp_shift hq _) rfl
      (by rw [dev_shift hq (by simp), add_zero])
  · have e0 : ws 1 = w := by
      simp only [ws, b, one_smul, one_mul, add_sub_cancel, inv_inv, smul_smul,
        mul_inv_cancel₀ hk.ne', add_sub_cancel_left]
    have e1 : r 1 = k := by simp [r]
    show SL2.aSL (-Real.log (r 1)) • shift I q (ws 1) = _
    rw [e0, e1]
  · have hs := s.2
    have eY : segY (I.G.dev q) (I.G.dev (SL2.aSL (-Real.log k) • shift I q w)) s = r s • y := by
      rw [hdev, segY]; simp only [r, ← hy]; module
    have eX : segX (I.G.dev q) (I.G.dev (SL2.aSL (-Real.log k) • shift I q w)) s =
        x + (s : ℝ) • (k⁻¹ • (x + w) - x) := by rw [hdev, segX]
    have eO : I.G.V.Ωf (segX (I.G.dev q) (I.G.dev (SL2.aSL (-Real.log k) • shift I q w)) s)
        (segY (I.G.dev q) (I.G.dev (SL2.aSL (-Real.log k) • shift I q w)) s) = r s * b s := by
      rw [eX, eY, map_smul, smul_eq_mul, hO]
    refine ⟨by rw [eO]; exact mul_pos (hr s hs) (hb s hs), ?_⟩
    rw [dev_aShift hq (hr s hs) (hws s hs), segP, eO, eX, eY]
    refine Prod.ext ?_ rfl
    show (r s)⁻¹ • (x + ws s) = _
    simp only [ws, add_sub_cancel, smul_smul]
    rw [mul_inv]

section Pos

variable {D : I.CoordData dw dq}

/-- **the position of `a_{-log k} H_w q`**, `w = t e + ι_Q z + M u` in `W⁺` (tex 3443–3452): the
same normalized component, the same enlarged coset, and the coordinates `(-log k, t, z)` centred at
`q` -/
theorem pos_of_shift {q : I.G.Mt} (hq : NFrame D q) {k : ℝ} (hk : 0 < k)
    (c : StratumInputs.IZ dw dq → ℝ) :
    I.G.comp (Z0 I (SL2.aSL (-Real.log k) • shift I q (D.Z (Z0 I q) *ᵥ c))) = I.G.comp (Z0 I q) ∧
      D.Mm (Z0 I (SL2.aSL (-Real.log k) • shift I q (D.Z (Z0 I q) *ᵥ c))) *ᵥ
        (I.G.dev (Z0 I (SL2.aSL (-Real.log k) • shift I q (D.Z (Z0 I q) *ᵥ c)))).1 =
          D.Mm (Z0 I q) *ᵥ (I.G.dev (Z0 I q)).1 ∧
      relC (coordsN D q).1
        (coordsN D (SL2.aSL (-Real.log k) • shift I q (D.Z (Z0 I q) *ᵥ c))).1 =
          (-Real.log k, c (Sum.inr (Sum.inl ())), fun i => c (Sum.inr (Sum.inr i))) := by
  set w := D.Z (Z0 I q) *ᵥ c with hw
  have hwy : I.G.V.Ωf w (I.G.dev q).2 = 0 := by
    have h1 := hq.2.2 c
    rw [dev_Z0] at h1
    simp only [map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne'
  set q' := SL2.aSL (-Real.log k) • shift I q w with hq'
  have hd := dev_aShift hq.1 hk hwy
  rw [← hq'] at hd
  have hn : nrm I q' = nrm I q + Real.log k := by
    rw [nrm, hd]
    show Real.log ‖k • (I.G.dev q).2‖ = _
    rw [norm_smul, Real.norm_of_nonneg hk.le, Real.log_mul hk.ne' (norm_dev_snd_pos q).ne', nrm,
      add_comm]
  have hcs : I.G.comp (shift I q w) = I.G.comp q := comp_shift hq.1 _
  have hcc : I.G.comp (Z0 I q') = I.G.comp (Z0 I q) := by
    rw [hq', Z0_aSL]
    exact cn_eq_of_comp hcs
  have hd0 : (I.G.dev (Z0 I q')).1 = (I.G.dev (Z0 I q)).1 + Real.exp (nrm I q) • w := by
    rw [dev_Z0, dev_Z0, hd, hn]
    show Real.exp (nrm I q + Real.log k) • k⁻¹ • ((I.G.dev q).1 + w) = _
    rw [smul_smul, Real.exp_add, Real.exp_log hk, mul_assoc, mul_inv_cancel₀ hk.ne', mul_one,
      smul_add]
  have hF := hq.2.1
  refine ⟨hcc, ?_, ?_⟩
  · rw [D.Mm_eq_of_comp hcc, hd0, mulVec_add, mulVec_smul, hw, D.Mm_Z_mulVec hF, smul_zero,
      add_zero]
  · have hc : cOf D q' = cOf D q + Real.exp (nrm I q) • c := by
      have hL : D.Lm (Z0 I q') = D.Lm (Z0 I q) := by
        simp only [StratumInputs.CoordData.Lm, D.Z_eq_of_comp hcc]
      rw [cOf, cOf, hL, hd0, mulVec_add, mulVec_smul, hw, D.Lm_Z_mulVec hF]
    have he : Real.exp (-nrm I q) * Real.exp (nrm I q) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show -nrm I q' - -nrm I q = _
      rw [hn]; ring
    · show Real.exp (-nrm I q) * (cOf D q' _ - cOf D q _) = _
      rw [hc, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul, ← mul_assoc, he,
        one_mul]
    · show Real.exp (-nrm I q) • ((fun i => cOf D q' _) - fun i => cOf D q _) = _
      funext i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hc, Pi.add_apply, add_sub_cancel_left]
      rw [← mul_assoc, he, one_mul]

end Pos

section Close

variable (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
  (lab : unitAreaLocus A → Measure (unitAreaLocus A))

/-- the frame of `W⁺` of the label of a centre, at the normalized centre: one of the Borel functions
of the centre that are continuous on the compact sets (tex 3359–3364) -/
noncomputable def frZ (q : I.G.Mt) : Matrix (Fin I.G.V.dV) (StratumInputs.IZ dw dq) ℝ :=
  (Pc.D (lab (I.G.pr q))).Z (Z0 I q)

variable {Pc lab}

lemma measurable_frZ (hlab : Measurable lab) : Measurable (frZ Pc lab) :=
  Pc.measurable_Z.comp ((hlab.comp I.G.pr_cont.measurable).prodMk measurable_Z0)

set_option maxHeartbeats 1600000 in
/-- **the limiting position by compactness** (tex 3417–3452): `T` a compact set of centres with the
frame conditions, on which the codes, the coordinates and the frame of `W⁺` are continuous.  For
every `e > 0` there is `δ > 0` such that two centres `q₁, q₂ ∈ T` with one label, joined by a lifted
segment, `dev q₂ = ((X + w)/ω, Y')`, `|ω - k| ≤ δ`, `‖Y' - k Y‖ ≤ δ`, `w` within `δ` of the vector
of `W⁺` with coordinates `c`, `‖w‖ ≤ C_w`, `k ∈ [1/2, 2]`, have the same codes up to `e` and
coordinates within `e` of `(-log k, t, z)` -/
theorem exists_close (I7 : Sec7Inputs I.G) (GD : GeomData I)
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} {T : Set I.G.Mt} (hT : IsCompact T)
    (hN : ∀ q ∈ T, NFrame (Pc.D (lab (I.G.pr q))) q ∧
      Pf (Z0 I q) = (Pc.D (lab (I.G.pr q))).Mm (Z0 I q) ∧ IsProbabilityMeasure (lab (I.G.pr q)))
    (hc1 : ContinuousOn (cenCode I GD Pf lab) T)
    (hc2 : ContinuousOn (fun q => (coordsN (Pc.D (lab (I.G.pr q))) q).1) T)
    (hc3 : ContinuousOn (frZ Pc lab) T) (Cw : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, ∀ q₁ ∈ T, ∀ q₂ ∈ T, lab (I.G.pr q₂) = lab (I.G.pr q₁) → LiftSeg q₁ q₂ →
      ∀ (k ω : ℝ) (w : Fin I.G.V.dV → ℝ) (c : StratumInputs.IZ dw dq → ℝ),
        k ∈ Icc (1 / 2 : ℝ) 2 → |ω - k| ≤ δ → ‖w‖ ≤ Cw →
        (I.G.dev q₂).1 = ω⁻¹ • ((I.G.dev q₁).1 + w) → ‖(I.G.dev q₂).2 - k • (I.G.dev q₁).2‖ ≤ δ →
        ‖w - frZ Pc lab q₁ *ᵥ c‖ ≤ δ →
        dist (cenCode I GD Pf lab q₁) (cenCode I GD Pf lab q₂) +
          dist (relC (coordsN (Pc.D (lab (I.G.pr q₁))) q₁).1
            (coordsN (Pc.D (lab (I.G.pr q₂))) q₂).1)
          (-Real.log k, c (Sum.inr (Sum.inl ())), fun i => c (Sum.inr (Sum.inr i))) ≤ e := by
  classical
  by_contra hcon
  push Not at hcon
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose a ha b hb hl hS k ω w c hk hω hw hd1 hd2 hwc hbad using fun n : ℕ => hcon _ (hpos n)
  -- a convergent subsequence
  obtain ⟨⟨⟨q, q'⟩, k₀, w₀⟩, hlim, φ, hφ, ht⟩ := ((hT.prod hT).prod ((isCompact_Icc
    (a := (1 / 2 : ℝ)) (b := 2)).prod (isCompact_closedBall (0 : Fin I.G.V.dV → ℝ) Cw))
    ).tendsto_subseq
    (x := fun n => ((a n, b n), k n, w n)) fun n => ⟨⟨ha n, hb n⟩, hk n, by
      rw [mem_closedBall_zero_iff]; exact hw n⟩
  obtain ⟨⟨hq, hq'⟩, hk₀, -⟩ := hlim
  simp only at hq hq' hk₀
  have t1 : Tendsto (fun n => a (φ n)) atTop (𝓝 q) := (continuous_fst.tendsto _).comp
    ((continuous_fst.tendsto _).comp ht)
  have t2 : Tendsto (fun n => b (φ n)) atTop (𝓝 q') := (continuous_snd.tendsto _).comp
    ((continuous_fst.tendsto _).comp ht)
  have t3 : Tendsto (fun n => k (φ n)) atTop (𝓝 k₀) := (continuous_fst.tendsto _).comp
    ((continuous_snd.tendsto _).comp ht)
  have t4 : Tendsto (fun n => w (φ n)) atTop (𝓝 w₀) := (continuous_snd.tendsto _).comp
    ((continuous_snd.tendsto _).comp ht)
  have h0 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have w1 : Tendsto (fun n => a (φ n)) atTop (𝓝[T] q) :=
    tendsto_nhdsWithin_iff.2 ⟨t1, Eventually.of_forall fun n => ha _⟩
  have w2 : Tendsto (fun n => b (φ n)) atTop (𝓝[T] q') :=
    tendsto_nhdsWithin_iff.2 ⟨t2, Eventually.of_forall fun n => hb _⟩
  have hk0 : 0 < k₀ := lt_of_lt_of_le (by norm_num) hk₀.1
  obtain ⟨n1, n2, n3⟩ := hN q hq
  obtain ⟨n1', n2', n3'⟩ := hN q' hq'
  -- the labels agree in the limit
  have hcode : ∀ q : I.G.Mt, (cenCode I GD Pf lab q).1 = codeL I (lab (I.G.pr q)) := fun q => rfl
  have hlabq : lab (I.G.pr q') = lab (I.G.pr q) := by
    have s1 := ((continuous_fst.tendsto _).comp ((hc1 q hq).tendsto.comp w1))
    have s2 := ((continuous_fst.tendsto _).comp ((hc1 q' hq').tendsto.comp w2))
    have s3 : (cenCode I GD Pf lab q').1 = (cenCode I GD Pf lab q).1 := by
      refine tendsto_nhds_unique (s2.congr fun n => ?_) s1
      show codeL I (lab (I.G.pr (b (φ n)))) = codeL I (lab (I.G.pr (a (φ n))))
      rw [hl]
    rw [hcode, hcode] at s3
    have s4 := congrArg (decT I) s3
    rwa [decT_codeL, decT_codeL] at s4
  set D := Pc.D (lab (I.G.pr q)) with hD
  have hZq : frZ Pc lab q = D.Z (Z0 I q) := rfl
  have hF : D.Full (Z0 I q) := n1.2.1
  -- the coordinates converge
  have z1 : Tendsto (fun n => frZ Pc lab (a (φ n))) atTop (𝓝 (D.Z (Z0 I q))) :=
    (hc3 q hq).tendsto.comp w1
  have z2 : Tendsto (fun n => frZ Pc lab (a (φ n)) *ᵥ c (φ n)) atTop (𝓝 w₀) := by
    have h1 : Tendsto (fun n => w (φ n) - frZ Pc lab (a (φ n)) *ᵥ c (φ n)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hwc (φ n)) h0
    simpa using t4.sub h1
  set cc := D.Lm (Z0 I q) *ᵥ w₀ with hcc
  have z3 : Tendsto (fun n => c (φ n)) atTop (𝓝 cc) := by
    refine (tendsto_mulVec' (tendsto_mul' (tendsto_inv'' (tendsto_mul' (tendsto_tr' z1) z1) hF)
      (tendsto_tr' z1)) z2).congr fun n => ?_
    exact (Pc.D (lab (I.G.pr (a (φ n))))).Lm_Z_mulVec (hN _ (ha _)).1.2.1 _
  have hw0 : w₀ = D.Z (Z0 I q) *ᵥ cc := by
    exact tendsto_nhds_unique z2 (tendsto_mulVec' z1 z3)
  have hwy : I.G.V.Ωf (D.Z (Z0 I q) *ᵥ cc) (I.G.dev q).2 = 0 := by
    have h1 := n1.2.2 cc
    rw [dev_Z0] at h1
    simp only [map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne'
  -- the limit of the second centre
  have hω0 : Tendsto (fun n => ω (φ n)) atTop (𝓝 k₀) := by
    have h1 : Tendsto (fun n => ω (φ n) - k (φ n)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hω (φ n)) h0
    simpa using h1.add t3
  have hdev : I.G.dev (SL2.aSL (-Real.log k₀) • shift I q (D.Z (Z0 I q) *ᵥ cc)) = I.G.dev q' := by
    rw [dev_aShift n1.1 hk0 hwy, ← hw0]
    have d1 := (I.G.dev_cont.tendsto _).comp t1
    have d2 := (I.G.dev_cont.tendsto _).comp t2
    refine Prod.ext ?_ ?_
    · refine tendsto_nhds_unique (((hω0.inv₀ hk0.ne').smul (((continuous_fst.tendsto _).comp
        d1).add t4)).congr fun n => ?_) ((continuous_fst.tendsto _).comp d2)
      exact (hd1 (φ n)).symm
    · have h1 : Tendsto (fun n => (I.G.dev (b (φ n))).2 - k (φ n) • (I.G.dev (a (φ n))).2) atTop
          (𝓝 0) := squeeze_zero_norm (fun n => hd2 (φ n)) h0
      have h2 := h1.add (t3.smul ((continuous_snd.tendsto _).comp d1))
      rw [zero_add] at h2
      refine tendsto_nhds_unique (h2.congr fun n => ?_) ((continuous_snd.tendsto _).comp d2)
      simp
  have hqq := liftSeg_lim t1 t2 (fun n => hS (φ n)) (liftSeg_shift I7 n1.1 hk0 hwy) hdev
  have hps := pos_of_shift n1 hk0 cc
  rw [hqq] at hps
  obtain ⟨p1, p2, p3⟩ := hps
  have hcq : cenCode I GD Pf lab q' = cenCode I GD Pf lab q := by
    have h1 : qcP Pf q' = qcP Pf q := by
      refine Prod.ext p1 ?_
      show Pf (Z0 I q') *ᵥ _ = Pf (Z0 I q) *ᵥ _
      rw [n2, n2', hlabq]; exact p2
    unfold cenCode; rw [h1, hlabq]
  -- the distances tend to zero
  have r1 : Tendsto (fun n => dist (cenCode I GD Pf lab (a (φ n))) (cenCode I GD Pf lab (b (φ n))))
      atTop (𝓝 0) := by
    have h1 := ((hc1 q hq).tendsto.comp w1).dist ((hc1 q' hq').tendsto.comp w2)
    rwa [hcq, dist_self] at h1
  have r2 : Tendsto (fun n => dist (relC (coordsN (Pc.D (lab (I.G.pr (a (φ n))))) (a (φ n))).1
      (coordsN (Pc.D (lab (I.G.pr (b (φ n))))) (b (φ n))).1)
        (-Real.log (k (φ n)), c (φ n) (Sum.inr (Sum.inl ())),
          fun i => c (φ n) (Sum.inr (Sum.inr i)))) atTop (𝓝 0) := by
    have hrc : Continuous fun x : (ℝ × ℝ × (Fin dq → ℝ)) × (ℝ × ℝ × (Fin dq → ℝ)) =>
        relC x.1 x.2 := by unfold relC; fun_prop
    have h1 := (hrc.tendsto _).comp (((hc2 q hq).tendsto.comp w1).prodMk_nhds
      ((hc2 q' hq').tendsto.comp w2))
    simp only [hlabq] at h1
    rw [p3] at h1
    have h2 : Tendsto (fun n => (-Real.log (k (φ n)), c (φ n) (Sum.inr (Sum.inl ())),
        fun i => c (φ n) (Sum.inr (Sum.inr i)))) atTop (𝓝 (-Real.log k₀,
          cc (Sum.inr (Sum.inl ())), fun i => cc (Sum.inr (Sum.inr i)))) := by
      refine (t3.log hk0.ne').neg.prodMk_nhds (((continuous_apply _).tendsto _).comp z3
        |>.prodMk_nhds
        (tendsto_pi_nhds.2 fun i => ((continuous_apply _).tendsto _).comp z3))
    have h3 := h1.dist h2
    rwa [dist_self] at h3
  have r3 := r1.add r2
  rw [add_zero] at r3
  obtain ⟨n, hn⟩ := ((tendsto_order.1 r3).2 e he).exists
  exact absurd (hbad (φ n)) (not_lt.2 hn.le)

end Close

end Sat17Com
end RationalBilliards
