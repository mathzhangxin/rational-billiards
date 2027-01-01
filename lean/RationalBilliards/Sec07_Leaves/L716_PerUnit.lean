/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L716_ShortestDirection

/-!
# Lemma 7.16 for the stage line, per unit of transported length

The deck group acts on the stage line `W⁺/W` of a component, and in general no direction on it can
be chosen equivariantly. The box argument of Lemma 7.16 (tex 2634–2657) is therefore made for the
multiplier per unit of a transported length: `ae_Mmes_eq_zero_perUnit` is the second half of the
lemma in the scalar case.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace EquivStageClass

open Dynamics Moduli CanonStage GeomCoords BoxFlow StratumInputs Units2 ShortDirBoxes

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}
  {dw dq : ℕ} {k : ℕ}

/-! ## 1. Frames of `W` -/

/-- **(D) The frame `WF` of `W` at the component of a complete centre spans exactly `W`**: the
coordinates (7.3) are full, `WF` is first-row (`Ω`-orthogonal to `y`), of full rank, and its range
is the subspace `W = span(y, A)` of the coordinate data at the centre ("All these parallel spaces
are fixed on the component, since we include `y`", tex 2470–2471: `W` is a subspace attached to
the component, read by the frame `WF` of the component and by the coordinate frame at each of
its points).  Strengthens `ShortDirBoxes.WFin` (range inclusion) to equality, which the shortest
representative modulo `W` needs. -/
def WFeq (D : I.CoordData dw dq) (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    (p : I.G.Mt) : Prop :=
  I.G.comp p ∈ I.G.completeC → D.Full p ∧
    (∀ c, I.G.V.Ωf (WF (I.G.comp p) *ᵥ c) (I.G.secY (I.G.comp p)) = 0) ∧
    IsUnit ((WF (I.G.comp p)).transpose * WF (I.G.comp p)).det ∧
    LinearMap.range (WF (I.G.comp p)).mulVecLin = LinearMap.range (Mw D p).mulVecLin

/-- `WFeq` gives `WFin` -/
lemma WFeq.toWFin {D : I.CoordData dw dq} {WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ}
    {p : I.G.Mt} (h : WFeq D WF p) : WFin D WF p := fun hc =>
  ⟨(h hc).1, (h hc).2.1, (h hc).2.2.2.le⟩

/-- **The frames of `W` are carried by the deck matrices** (linear algebra): under `WFeq` at `p`
and `γ p` and the first conjunct of `FrameDeck` (`ρ_γ W(p) ⊆ W(γp)`), `ρ_γ (range WF(comp p)) ⊆
range WF(comp γp)`. -/
lemma frame_transport (D : I.CoordData dw dq) (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    {p : I.G.Mt} {γ : I.G.Γ} {lam : ℝ}
    (hrp : LinearMap.range (WF (I.G.comp p)).mulVecLin = LinearMap.range (Mw D p).mulVecLin)
    (hrq : LinearMap.range (WF (I.G.comp (γ • p))).mulVecLin =
      LinearMap.range (Mw D (γ • p)).mulVecLin) (hfd : FrameDeck D p γ lam) :
    ∀ u, I.G.ρ γ (WF (I.G.comp p) *ᵥ u) ∈ LinearMap.range (WF (I.G.comp (γ • p))).mulVecLin := by
  intro u
  have hm : WF (I.G.comp p) *ᵥ u ∈ LinearMap.range (Mw D p).mulVecLin := by
    rw [← hrp]; exact ⟨u, rfl⟩
  obtain ⟨u', hu'⟩ := hm
  change Mw D p *ᵥ u' = _ at hu'
  rw [← hu', hrq]
  exact hfd.1 u'

/-! ## 2. The per-unit transport bound -/

/-- **The per-unit transport bound** (tex 2636, 2649–2652: "`L_j` … per unit of Euclidean quotient
length"; "pull back a shortest unit representative `v ∈ Y_2^⊥`.  The earlier class of `dT^{-1}v`
has the same logarithmic multiplier").  At complete centres `p`, `γ p`, the developed length of
the shortest representative of the stage line at `γ p`, multiplied by the multiplier per unit of
`e` at `p`, is at most `(dim V + 1)` times the multiplier at `γ p` times the length of the deck
transport `ρ_γ w` of the fixed class `w = ι shortDir(comp p)`.  The factor between `e(comp γp)`
and `ρ_γ e(comp p)` modulo `W` is arbitrary; it cancels against the ratio of the multipliers.

Hypotheses: `hWp`, `hWq` (D: `WFeq`); `hlp`, `hlq` (D: `LinkAt`, the pointwise form of `LinkE`, tex
2477, 2482); `hfd` (G/E: `FrameDeck`, deck equivariance of the stage subspaces `W ⊂ W⁺`, tex
2470–2471 and 2623, see `frameDeck_of_subspaces`); `hsc` (scalar case at `p`, tex 2584–2586); `h0`,
`hq`, `h0q` (nonzero leaves, good centre); `hgeo` (G/D: the leaves are deck equivariant with the
frame unit `λ`: "equivariance of the coordinates and of the disintegrations", tex 2623, 2532–2560,
read in frames related by `FrameDeck λ`).  No relation of the chosen direction `e` under deck maps
is assumed. -/
theorem perUnit_bound (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ) (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    {p : I.G.Mt} {γ : I.G.Γ} {lam : ℝ} (hlam : lam ≠ 0)
    (hpc : I.G.comp p ∈ I.G.completeC) (hqc : I.G.comp (γ • p) ∈ I.G.completeC)
    (hWp : WFeq D WF p) (hWq : WFeq D WF (γ • p))
    (hlp : LinkAt D e p) (hlq : LinkAt D e (γ • p)) (hfd : FrameDeck D p γ lam)
    (hsc : I.ScalC (D.zetaU η) p) (h0 : D.θc η p ≠ 0) (hq : D.Good η (γ • p))
    (h0q : D.θc η (γ • p) ≠ 0)
    (hgeo : ∃ (r : ℝ≥0∞) (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw),
      D.θc η (γ • p) = r • (D.θc η p).map (fun z => (N₁ z.1 + N₂ z.2, dilS lam z.2))) :
    ‖I.G.secι (I.G.comp (γ • p)) (shortDir WF e (I.G.comp (γ • p)))‖ * D.Mup η e p ≤
      ((I.G.V.dV : ℝ) + 1) *
        (D.Mup η e (γ • p) * ‖I.G.ρ γ (I.G.secι (I.G.comp p) (shortDir WF e (I.G.comp p)))‖) := by
  obtain ⟨hFp, hWyp, -, hrp⟩ := hWp hpc
  obtain ⟨hFq, hWyq, hfullq, hrq⟩ := hWq hqc
  obtain ⟨r, N₁, N₂, hθ⟩ := hgeo
  have hΛ := D.Λc_mul_abs_eq η hsc h0 hq h0q hlam hθ
  have hRHS : 0 ≤ ((I.G.V.dV : ℝ) + 1) * (D.Mup η e (γ • p) *
      ‖I.G.ρ γ (I.G.secι (I.G.comp p) (shortDir WF e (I.G.comp p)))‖) :=
    mul_nonneg (by positivity) (mul_nonneg (D.Mup_nonneg η e _) (norm_nonneg _))
  by_cases hc0 : D.csc e p = 0
  · have : D.Mup η e p = 0 := by simp [StratumInputs.CoordData.Mup, hc0]
    rw [this, mul_zero]
    exact hRHS
  set c := D.csc e (γ • p) / D.csc e p with hcdef
  have hcsc : D.csc e (γ • p) = c * D.csc e p := by rw [hcdef]; field_simp
  have hcl := classRel_of_link D e hFp hFq hlp hlq hfd hlam hcsc
  rw [← hrq] at hcl
  have hLW := frame_transport D WF hrp hrq hfd
  have h1 := norm_offProj_le_of_class hfullq (I.G.ρ γ).toLinearMap hLW
    (secι_shortDir_sub_mem e hpc hWyp) hcl
  rw [← secι_shortDir e hqc hWyq] at h1
  have hM : |c / lam| * D.Mup η e p = D.Mup η e (γ • p) := by
    simp only [StratumInputs.CoordData.Mup]
    rw [← hΛ, hcdef, abs_div, abs_div]
    have ha : |D.csc e p| ≠ 0 := abs_ne_zero.2 hc0
    have hl : |lam| ≠ 0 := abs_ne_zero.2 hlam
    field_simp
  calc _ ≤ ((I.G.V.dV : ℝ) + 1) * (|c / lam| *
        ‖(I.G.ρ γ).toLinearMap (I.G.secι (I.G.comp p) (shortDir WF e (I.G.comp p)))‖) *
          D.Mup η e p := mul_le_mul_of_nonneg_right h1 (D.Mup_nonneg η e p)
    _ = _ := by
        rw [← hM]
        simp only [LinearEquiv.coe_toLinearMap]
        ring

/-- **The vanishing of the multiplier is deck invariant** for a nondegenerate direction
(`csc ≠ 0` at both centres, D: `e ∉ W`): `Λc(γp) |λ| = Λc p` (`Λc_mul_abs_eq`, from `hgeo`). -/
theorem Mup_eq_zero_iff_of_deck (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) {p : I.G.Mt} {γ : I.G.Γ} {lam : ℝ}
    (hlam : lam ≠ 0) (hsc : I.ScalC (D.zetaU η) p) (h0 : D.θc η p ≠ 0)
    (hq : D.Good η (γ • p)) (h0q : D.θc η (γ • p) ≠ 0)
    (hgeo : ∃ (r : ℝ≥0∞) (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw),
      D.θc η (γ • p) = r • (D.θc η p).map (fun z => (N₁ z.1 + N₂ z.2, dilS lam z.2)))
    (hnp : D.csc e p ≠ 0) (hnq : D.csc e (γ • p) ≠ 0) :
    D.Mup η e (γ • p) = 0 ↔ D.Mup η e p = 0 := by
  obtain ⟨r, N₁, N₂, hθ⟩ := hgeo
  have hΛ := D.Λc_mul_abs_eq η hsc h0 hq h0q hlam hθ
  simp only [StratumInputs.CoordData.Mup, mul_eq_zero, abs_eq_zero, hnp, hnq, false_or]
  rw [← hΛ, mul_eq_zero, abs_eq_zero]
  simp [hlam]

/-! ## 3. Chart lengths with a floor only at zero length -/

/-- the chart length `e^{-j}(N + e^{-j} N)` of a vector of developed length `N` at time `-j`,
replaced by the floor `e^{-2j}` only when `N = 0` (positive; at most `2 e^{-j} N` when `N > 0`, so
that its ratio to the length of a transported class is controlled) -/
noncomputable def lenU (j : ℕ) (N : ℝ) : ℝ :=
  Real.exp (-(j : ℝ)) * (N + Real.exp (-(j : ℝ)) * (if N = 0 then 1 else N))

lemma lenU_pos (j : ℕ) {N : ℝ} (hN : 0 ≤ N) : 0 < lenU j N := by
  have hE := Real.exp_pos (-(j : ℝ))
  refine mul_pos hE ?_
  by_cases h : N = 0
  · simp only [h, ↓reduceIte, mul_one, zero_add]; exact hE
  · simp only [h, ↓reduceIte]
    have : 0 < N := lt_of_le_of_ne hN (Ne.symm h)
    positivity

/-- `e^{-j} ≤ 1` -/
lemma exp_neg_nat_le_one (j : ℕ) : Real.exp (-(j : ℝ)) ≤ 1 :=
  Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) j; linarith)

lemma lenU_le (j : ℕ) {N : ℝ} (hN : 0 < N) : lenU j N ≤ 2 * (Real.exp (-(j : ℝ)) * N) := by
  have hE := Real.exp_pos (-(j : ℝ))
  have h1 := exp_neg_nat_le_one j
  simp only [lenU, hN.ne', ↓reduceIte]
  have : Real.exp (-(j : ℝ)) * N ≤ N := by nlinarith
  nlinarith

/-- the translation by `δ / lenU` of a vector of developed length `N` has developed size at most
`δ` at time `-j` (the margin of `GeomData`) -/
lemma exp_mul_div_lenU_le (j : ℕ) {N δ : ℝ} (hN : 0 ≤ N) (hδ : 0 < δ) :
    Real.exp (-(j : ℝ)) * (δ / lenU j N * N) ≤ δ := by
  have hE := Real.exp_pos (-(j : ℝ))
  have hL := lenU_pos j hN
  by_cases h : N = 0
  · rw [h, mul_zero, mul_zero]; exact hδ.le
  have hge : Real.exp (-(j : ℝ)) * N ≤ lenU j N := by
    simp only [lenU, h, ↓reduceIte]
    have : 0 ≤ Real.exp (-(j : ℝ)) * N := by positivity
    nlinarith
  rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hL]
  nlinarith

lemma measurable_lenU (j : ℕ) : Measurable (lenU j) := by
  unfold lenU
  refine measurable_const.mul (measurable_id.add (measurable_const.mul ?_))
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    measurable_id

/-! ## 4. Box inputs per unit of transported length -/

/-- **The per-unit transport at a centre** (the property of `perUnit_bound`, packaged for the
boxes): at a complete centre `p`, the measurable multiplier `Mmes` agrees with `Mup` at `p` and
at its complete deck translates, the vanishing of the multiplier is deck invariant, and the
developed lengths of the directions at the translates, times `Mup p`, are bounded by `Mup(γp)`
times the transport of one class `w ⊥ y_p` (constant `C` depending on `p`, uniform in `γ`). -/
def UnitTransport (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (hcsc : AEMeasurable (D.csc e) (I.G.lift η))
    (p : I.G.Mt) : Prop :=
  I.G.comp p ∈ I.G.completeC → D.Mmes η e hcsc p = D.Mup η e p ∧
  ∃ w : Fin I.G.V.dV → ℝ, I.G.V.Ωf w (I.G.dev p).2 = 0 ∧ ∃ C : ℝ, ∀ γ : I.G.Γ,
    I.G.comp (γ • p) ∈ I.G.completeC →
      D.Mmes η e hcsc (γ • p) = D.Mup η e (γ • p) ∧
      (D.Mup η e (γ • p) = 0 ↔ D.Mup η e p = 0) ∧
      devLenD e (I.G.comp (γ • p)) * D.Mup η e p ≤ C * (D.Mup η e (γ • p) * ‖I.G.ρ γ w‖)

/-- the marked lift of box `i` at time `-j`, pulled back to time `0` -/
noncomputable def qf (GD : GeomData I) (j i : ℕ) (p : I.G.Mt) : I.G.Mt :=
  SL2.aSL (j : ℝ) • GD.s i (SL2.aSL (-(j : ℝ)) • I.G.pr p)

lemma measurable_qf (GD : GeomData I) (j i : ℕ) : Measurable (qf GD j i) :=
  (I.G.continuous_smul_const _).measurable.comp ((GD.hsm i).comp
    ((measurable_smul_unitArea _).comp I.G.pr_cont.measurable))

/-- the centres where the box length is read per unit of the transported class: good complete
centres of `S` with nonzero multiplier, whose marked lift has nonzero multiplier and nonzero
direction -/
def mainSet (GD : GeomData I) (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (hcsc : AEMeasurable (D.csc e) (I.G.lift η))
    (S : Set I.G.Mt) (j i : ℕ) : Set I.G.Mt :=
  I.goodC ∩ S ∩ {p | D.Mmes η e hcsc p ≠ 0} ∩ {p | D.Mmes η e hcsc (qf GD j i p) ≠ 0} ∩
    {p | devLenD e (I.G.comp (qf GD j i p)) ≠ 0}

lemma measurableSet_mainSet (GD : GeomData I) (D : I.CoordData dw dq)
    (η : Measure (unitAreaLocus A)) {e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ} (he : Measurable e)
    (hcsc : AEMeasurable (D.csc e) (I.G.lift η)) {S : Set I.G.Mt} (hS : MeasurableSet S)
    (j i : ℕ) : MeasurableSet (mainSet GD D η e hcsc S j i) := by
  have hM := D.measurable_Mmes η e hcsc
  have hq := measurable_qf GD j i
  have hN := (measurable_devLenD GD he).comp (I.G.measurable_comp.comp hq)
  exact (((measurableSet_goodC.inter hS).inter
    (measurableSet_eq_fun hM measurable_const).compl).inter
    (measurableSet_eq_fun (hM.comp hq) measurable_const).compl).inter
    (measurableSet_eq_fun hN measurable_const).compl

private lemma aSL_cancel₀ (j : ℝ) {Z : Type*} [MulAction SL(2, ℝ) Z] (q : Z) :
    SL2.aSL j • SL2.aSL (-j) • q = q := by
  rw [← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]

open Classical in
/-- **`BoxInputsM` for the stage line, per unit of transported length** (tex 2634–2657). The
boxes, marked lifts and margins are those of `GD` (G); the chart length of the direction at time
`-j` in box `i` is `ℓe j i b = lenU j ‖ι_b e(b)‖ / δ_i` (margin `1`, as in `toM`); the length of
the pulled-back class at a lift `p` is read at the marked lift `q = a_j s_i(a_{-j} pr p)` as
`ℓ = ℓe(comp q) · Mmes p / Mmes q` (the chart length of the transported class `ρ_γ [e_p]`) on
`mainSet`, and the floor `e^{-2j}` elsewhere. Then:
* `hsame` ("The earlier class of `dT^{-1}v` has the same logarithmic multiplier", tex 2651) is the
  identity `Mup q · ℓe(q) Mup p / Mup q = Mup p · ℓe(q)`, with the deck invariance of the zero set
  of the multiplier where `Mup p = 0`;
* `hcmp` ("its length tends to zero in probability at compact hits, by (5.4)", tex 2651–2652) is
  `GeomData.hcmp_core` applied to `Lp q = ‖ι e(comp q)‖ / Mmes q`, whose deck bound is the per-unit
  transport (`UnitTransport`). Hypotheses: `he` (D: measurable directions), `hcsc` (D: a.e.
  measurable scalar coordinate), `S`, `hSm`, `hUT`, `hS0` (a measurable conull set of centres with
  the per-unit transport; from almost sure data by `exists_unitSet`), `hgoodx` (good locus a.s.,
  `ae_good_of_heights`), `hcompl` (Lemma 7.2 a.s.). -/
noncomputable def boxMU (GD : GeomData I) (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (he : Measurable e)
    (hcsc : AEMeasurable (D.csc e) (I.G.lift η)) (S : Set I.G.Mt) (hSm : MeasurableSet S)
    (hUT : ∀ p ∈ S, UnitTransport D η e hcsc p) (hS0 : I.G.lift η Sᶜ = 0)
    (hgoodx : ∀ᵐ y ∂η, y ∈ I.G.good)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) :
    I.BoxInputsM D η e where
  hcsc := hcsc
  inner := GD.inner
  outer := GD.outer
  hinF := GD.hinF
  hout := GD.hout
  hio := GD.hio
  hcov := GD.hcov
  s := GD.s
  hsm := GD.hsm
  hspr := GD.hspr
  hsimg := GD.hsimg
  ℓe j i b := lenU j (devLenD e b) / GD.δ i
  hℓem j i := ((measurable_lenU j).comp (measurable_devLenD GD he)).div_const _
  hℓepos j i b := div_pos (lenU_pos j (devLenD_nonneg e b)) (GD.hδ i)
  δ := 1
  hδ := one_pos
  hmargin j i x hx b hb w hw sg hsg := by
    have hL := lenU_pos j (devLenD_nonneg e b)
    have he1 : (1 : ℝ) / (lenU j (devLenD e b) / GD.δ i) = GD.δ i / lenU j (devLenD e b) := by
      field_simp [(GD.hδ i).ne', hL.ne']
    rw [he1]
    refine GD.margin_time j i hx hb hw ?_
    have hN : devLenD e b = ‖I.G.secι b (e b)‖ := devLenD_eq' e hb
    have hsg' : |sg| = 1 := by rcases hsg with h | h <;> simp [h]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_mul, hsg', one_mul,
      abs_of_pos (div_pos (GD.hδ i) hL), ← hN]
    exact exp_mul_div_lenU_le j (devLenD_nonneg e b) (GD.hδ i)
  ℓ j i p := if p ∈ mainSet GD D η e hcsc S j i then
      lenU j (devLenD e (I.G.comp (qf GD j i p))) / GD.δ i *
        (D.Mmes η e hcsc p / D.Mmes η e hcsc (qf GD j i p))
    else Real.exp (-(2 * (j : ℝ)))
  hℓm j i := by
    have hM := D.measurable_Mmes η e hcsc
    have hq := measurable_qf GD j i
    have hN := (measurable_devLenD GD he).comp (I.G.measurable_comp.comp hq)
    exact Measurable.ite (measurableSet_mainSet GD D η he hcsc hSm j i)
      ((((measurable_lenU j).comp hN).div_const _).mul (hM.div (hM.comp hq))) measurable_const
  hℓpos j i p := by
    split_ifs with h
    · obtain ⟨⟨⟨⟨-, -⟩, h1⟩, h2⟩, -⟩ := h
      have h1' : 0 < D.Mmes η e hcsc p := lt_of_le_of_ne (D.Mmes_nonneg η e hcsc p) (Ne.symm h1)
      have h2' : 0 < D.Mmes η e hcsc (qf GD j i p) :=
        lt_of_le_of_ne (D.Mmes_nonneg η e hcsc _) (Ne.symm h2)
      exact mul_pos (div_pos (lenU_pos j (devLenD_nonneg e _)) (GD.hδ i)) (div_pos h1' h2')
    · exact Real.exp_pos _
  hsame j i := by
    have hlift := I.ae_lifts_notMem η hgoodx hS0
    filter_upwards [hlift, hgoodx, hcompl] with y hyS hg hyc p hp hpc hin
    subst hp
    set q := SL2.aSL (j : ℝ) • GD.s i (SL2.aSL (-(j : ℝ)) • I.G.pr p) with hqdef
    have hqq : qf GD j i p = q := rfl
    have hqpr : I.G.pr q = I.G.pr p := by
      rw [hqdef, I.G.pr_smul, GD.hspr i _ (GD.hio i hin), aSL_cancel₀]
    obtain ⟨γ, hγ⟩ := I.G.fiber p q hqpr.symm hg.1
    have hqc : I.G.comp q ∈ I.G.completeC := hyc q hqpr
    have hpS : p ∈ S := by simpa using hyS p rfl
    obtain ⟨hMp, w, hw, C, hC⟩ := hUT p hpS hpc
    obtain ⟨hMq, hzero, -⟩ := hC γ (hγ ▸ hqc)
    rw [hγ] at hMq hzero
    by_cases hm0 : D.Mup η e p = 0
    · rw [hm0, hzero.2 hm0, zero_mul, zero_mul]
    · have hmq : D.Mup η e q ≠ 0 := fun h => hm0 (hzero.1 h)
      have hcq : D.csc e q ≠ 0 := by
        intro h; apply hmq; simp [StratumInputs.CoordData.Mup, h]
      have hNq : devLenD e (I.G.comp q) ≠ 0 := by
        rw [devLenD_eq' e hqc]
        exact norm_ne_zero_iff.2 (secι_ne_zero_of_csc D hcq)
      have hmain : p ∈ mainSet GD D η e hcsc S j i := by
        refine ⟨⟨⟨⟨⟨hg, hpc⟩, hpS⟩, ?_⟩, ?_⟩, ?_⟩
        · show D.Mmes η e hcsc p ≠ 0
          rw [hMp]; exact hm0
        · show D.Mmes η e hcsc (qf GD j i p) ≠ 0
          rw [hqq, hMq]; exact hmq
        · show devLenD e (I.G.comp (qf GD j i p)) ≠ 0
          rw [hqq]; exact hNq
      simp only [hmain, ↓reduceIte, hqq]
      rw [hMp, hMq]
      field_simp
  hcmp i K hK := by
    set M := D.Mmes η e hcsc with hMdef
    set Lp : I.G.Mt → ℝ := fun q => if M q = 0 then 0 else devLenD e (I.G.comp q) / M q
      with hLpdef
    have hLp : ∀ q, 0 ≤ Lp q := by
      intro q
      simp only [hLpdef]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (devLenD_nonneg e _) (D.Mmes_nonneg η e hcsc q)
    obtain ⟨Kc, hKc, hcore⟩ := GD.hcmp_core Lp hLp i K hK
    refine ⟨Kc + 1, by positivity, fun p => ?_⟩
    by_cases hP : p ∈ I.goodC ∧ p ∈ S ∧ M p ≠ 0
    · obtain ⟨hpG, hpS, hMp0⟩ := hP
      obtain ⟨hMp, w, hw, C, hC⟩ := hUT p hpS hpG.2
      have hMpos : 0 < M p := lt_of_le_of_ne (D.Mmes_nonneg η e hcsc p) (Ne.symm hMp0)
      have hpre : ∃ w : Fin I.G.V.dV → ℝ, I.G.V.Ωf w (I.G.dev p).2 = 0 ∧
          ∃ C' : ℝ, ∀ γ : I.G.Γ, Lp (γ • p) ≤ C' * ‖I.G.ρ γ w‖ := by
        refine ⟨w, hw, max C 0 / M p, fun γ => ?_⟩
        have hR : 0 ≤ max C 0 / M p * ‖I.G.ρ γ w‖ :=
          mul_nonneg (div_nonneg (le_max_right _ _) hMpos.le) (norm_nonneg _)
        by_cases hqc : I.G.comp (γ • p) ∈ I.G.completeC
        · obtain ⟨hMq, -, hb⟩ := hC γ hqc
          by_cases hq0 : M (γ • p) = 0
          · simp only [hLpdef, hq0, ↓reduceIte]; exact hR
          · simp only [hLpdef, hq0, ↓reduceIte]
            have hqpos : 0 < M (γ • p) :=
              lt_of_le_of_ne (D.Mmes_nonneg η e hcsc _) (Ne.symm hq0)
            rw [div_le_iff₀ hqpos]
            rw [← hMp, ← hMq] at hb
            have hb' : devLenD e (I.G.comp (γ • p)) * M p ≤
                max C 0 * (M (γ • p) * ‖I.G.ρ γ w‖) :=
              hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (mul_nonneg hqpos.le (norm_nonneg _)))
            have e1 : max C 0 / M p * ‖I.G.ρ γ w‖ * M (γ • p) =
                max C 0 * (M (γ • p) * ‖I.G.ρ γ w‖) / M p := by
              field_simp
            rw [e1, le_div_iff₀ hMpos]
            exact hb'
        · have h0 : devLenD e (I.G.comp (γ • p)) = 0 := by
            simp [devLenD, devLen, hqc]
          simp only [hLpdef, h0, zero_div, ite_self]
          exact hR
      obtain ⟨w₁, hw₁, hj⟩ := hcore p hpG.1 hpre
      set t : ℝ := max 1 (2 * M p / GD.δ i) with htdef
      have ht1 : 1 ≤ t := le_max_left _ _
      refine ⟨t • w₁, by rw [map_smul, LinearMap.smul_apply, hw₁, smul_zero],
        fun j hjK hjO => ?_⟩
      have hcj := hj j hjK hjO
      set q := SL2.aSL (j : ℝ) • GD.s i (SL2.aSL (-(j : ℝ)) • I.G.pr p) with hqdef
      have hqq : qf GD j i p = q := rfl
      set E := Real.exp (-(2 * (j : ℝ)))
      set H := I.G.harmQ (SL2.aSL (-(j : ℝ)) • p) w₁
      have hH : 0 ≤ H := I.G.harmQ_nonneg _ _
      have hE1 := Real.exp_pos (-(j : ℝ))
      have hEE : Real.exp (-(j : ℝ)) * Real.exp (-(j : ℝ)) = E := by
        rw [← Real.exp_add]; congr 1; ring
      have hlenJ0 : 0 ≤ lenJ j (Lp q) := (lenJ_pos j (hLp q)).le
      have hlenJ1 : Real.exp (-(j : ℝ)) * Lp q ≤ lenJ j (Lp q) := by
        rw [lenJ]; nlinarith [hLp q]
      have hlenJ2 : E ≤ lenJ j (Lp q) := by
        rw [lenJ, ← hEE]; nlinarith [hLp q]
      have hℓle : (if p ∈ mainSet GD D η e hcsc S j i then
          lenU j (devLenD e (I.G.comp (qf GD j i p))) / GD.δ i *
            (M p / M (qf GD j i p)) else E) ≤ t * lenJ j (Lp q) := by
        split_ifs with hmain
        · obtain ⟨⟨⟨-, -⟩, h2⟩, h3⟩ := hmain
          change M (qf GD j i p) ≠ 0 at h2
          change devLenD e (I.G.comp (qf GD j i p)) ≠ 0 at h3
          rw [hqq] at h2 h3 ⊢
          have hN : 0 < devLenD e (I.G.comp q) :=
            lt_of_le_of_ne (devLenD_nonneg e _) (Ne.symm h3)
          have hqpos : 0 < M q := lt_of_le_of_ne (D.Mmes_nonneg η e hcsc _) (Ne.symm h2)
          have hLq : Lp q = devLenD e (I.G.comp q) / M q := by simp [hLpdef, h2]
          have hU := lenU_le j hN
          have hδ := GD.hδ i
          have hk : 2 * M p / GD.δ i ≤ t := le_max_right _ _
          calc lenU j (devLenD e (I.G.comp q)) / GD.δ i * (M p / M q)
              ≤ 2 * (Real.exp (-(j : ℝ)) * devLenD e (I.G.comp q)) / GD.δ i * (M p / M q) := by
                gcongr
            _ = (2 * M p / GD.δ i) * (Real.exp (-(j : ℝ)) * Lp q) := by
                rw [hLq]; field_simp
            _ ≤ t * lenJ j (Lp q) := by
                refine mul_le_mul hk hlenJ1 (by positivity) (by linarith)
        · calc E ≤ lenJ j (Lp q) := hlenJ2
            _ ≤ t * lenJ j (Lp q) := le_mul_of_one_le_left hlenJ0 ht1
      have hℓ0 : 0 ≤ (if p ∈ mainSet GD D η e hcsc S j i then
          lenU j (devLenD e (I.G.comp (qf GD j i p))) / GD.δ i *
            (M p / M (qf GD j i p)) else E) := by
        split_ifs
        · exact mul_nonneg (div_nonneg (lenU_pos j (devLenD_nonneg e _)).le (GD.hδ i).le)
            (div_nonneg (D.Mmes_nonneg η e hcsc _) (D.Mmes_nonneg η e hcsc _))
        · exact (Real.exp_pos _).le
      rw [I.G.harmQ_smul]
      calc _ ≤ (t * lenJ j (Lp q)) ^ 2 := pow_le_pow_left₀ hℓ0 hℓle 2
        _ = t ^ 2 * lenJ j (Lp q) ^ 2 := by ring
        _ ≤ t ^ 2 * (Kc * (E * H)) := mul_le_mul_of_nonneg_left hcj (sq_nonneg _)
        _ ≤ (Kc + 1) * (E * (t ^ 2 * H)) := by
            have : 0 ≤ t ^ 2 * (E * H) := by positivity
            nlinarith
    · obtain ⟨w, hw, hj⟩ := floor_cmp p
      refine ⟨w, hw, fun j _ _ => ?_⟩
      have hnm : p ∉ mainSet GD D η e hcsc S j i := fun h =>
        hP ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩
      simp only [hnm, ↓reduceIte]
      have hR : 0 ≤ Real.exp (-(2 * (j : ℝ))) * I.G.harmQ (SL2.aSL (-(j : ℝ)) • p) w :=
        mul_nonneg (Real.exp_pos _).le (I.G.harmQ_nonneg _ _)
      nlinarith [hj j]

/-! ## 5. The per-unit transport almost everywhere, from the deck data -/

/-- **A measurable conull set of centres with the per-unit transport, for the shortest
representative `shortDir WF e`**, from almost sure data: for each deck map `γ` (countably many),
at almost every complete centre `p` with `γ p` complete, `FrameDeck D p γ λ` and the leaf relation
with the same unit `λ` (`hfd`); the scalar case (`hcase`, E), good centres (`hgood`, E), `LinkE`
(`hlinkE`, D), the frames of `W` (`hW`, D), nondegeneracy of `e` (`hnd`, D: "`W^+ = W + ℝe`", tex
2466–2467, `e ∉ W`), nonzero leaves (`ae_θc_ne_zero`, proved).  Statements at `γ p` are transferred
from almost sure statements by `ae_deck_of_ae` (the counting lift is deck invariant).

Classification of `hfd`: `FrameDeck` is the deck equivariance of the stage subspaces `W ⊂ W⁺`
(Lemma 5.7 and the deck equivariance of the lifted flag, tex 2470–2471; a statement about
subspaces, not about the chosen direction, `frameDeck_of_subspaces`); (G/D) the leaf relation is
"equivariance of the coordinates and of the disintegrations" (tex 2623, 2700–2702) read in the
frames related by `FrameDeck λ`. -/
theorem exists_unitSet (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (I7 : Sec7Inputs I.G)
    (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ) (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    (hcsc' : AEMeasurable (D.csc (shortDir WF e)) (I.G.lift η))
    (hcase : I.CaseAt (I.ScalC (D.zetaU η)) η) (hgood : ∀ᵐ p ∂(I.G.lift η), D.Good η p)
    (hlinkE : I.LinkE D η e) (hW : ∀ᵐ p ∂(I.G.lift η), WFeq D WF p)
    (hnd : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → D.csc e p ≠ 0)
    (hfd : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      I.G.comp (γ • p) ∈ I.G.completeC → ∃ lam : ℝ, lam ≠ 0 ∧ FrameDeck D p γ lam ∧
        ∃ (r : ℝ≥0∞) (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw),
          D.θc η (γ • p) = r • (D.θc η p).map (fun z => (N₁ z.1 + N₂ z.2, dilS lam z.2))) :
    ∃ S : Set I.G.Mt, MeasurableSet S ∧ I.G.lift η Sᶜ = 0 ∧
      ∀ p ∈ S, UnitTransport D η (shortDir WF e) hcsc' p := by
  set P : I.G.Mt → Prop := fun p =>
    D.Mmes η (shortDir WF e) hcsc' p = D.Mup η (shortDir WF e) p ∧
      (I.G.comp p ∈ I.G.completeC → I.ScalC (D.zetaU η) p) ∧ D.θc η p ≠ 0 ∧ D.Good η p ∧
      (I.G.comp p ∈ I.G.completeC → LinkAt D e p) ∧ WFeq D WF p ∧
      (I.G.comp p ∈ I.G.completeC → D.csc e p ≠ 0) with hPdef
  have hP : ∀ᵐ p ∂(I.G.lift η), P p := by
    filter_upwards [D.ae_Mmes_eq η _ hcsc', hcase, D.ae_θc_ne_zero η I7, hgood, hlinkE, hW,
      hnd] with p h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  set G : I.G.Mt → Prop := fun p => P p ∧ ∀ γ : I.G.Γ, P (γ • p) ∧
    (I.G.comp p ∈ I.G.completeC → I.G.comp (γ • p) ∈ I.G.completeC →
      ∃ lam : ℝ, lam ≠ 0 ∧ FrameDeck D p γ lam ∧
        ∃ (r : ℝ≥0∞) (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw),
          D.θc η (γ • p) = r • (D.θc η p).map (fun z => (N₁ z.1 + N₂ z.2, dilS lam z.2)))
    with hGdef
  have hG : ∀ᵐ p ∂(I.G.lift η), G p := by
    have hall : ∀ᵐ p ∂(I.G.lift η), ∀ γ : I.G.Γ, P (γ • p) ∧
        (I.G.comp p ∈ I.G.completeC → I.G.comp (γ • p) ∈ I.G.completeC →
          ∃ lam : ℝ, lam ≠ 0 ∧ FrameDeck D p γ lam ∧
            ∃ (r : ℝ≥0∞) (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw),
              D.θc η (γ • p) = r • (D.θc η p).map
                (fun z => (N₁ z.1 + N₂ z.2, dilS lam z.2))) := by
      rw [ae_all_iff]
      intro γ
      filter_upwards [I.ae_deck_of_ae η γ hP, hfd γ] with p h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [hP, hall] with p h1 h2
    exact ⟨h1, h2⟩
  set N := toMeasurable (I.G.lift η) {p | ¬ G p} with hNdef
  refine ⟨Nᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun p hp hpc => ?_⟩
  · rw [compl_compl, hNdef, measure_toMeasurable]
    exact ae_iff.1 hG
  have hGp : G p := by
    by_contra h
    exact hp (subset_toMeasurable _ _ h)
  obtain ⟨⟨hMp, hscp, h0p, -, hlp, hWp, hnp⟩, hγ⟩ := hGp
  refine ⟨hMp, I.G.secι (I.G.comp p) (shortDir WF e (I.G.comp p)), I.G.Ωf_secι_dev hpc _,
    (I.G.V.dV : ℝ) + 1, fun γ hqc => ?_⟩
  obtain ⟨⟨hMq, -, h0q, hgq, hlq, hWq, hnq⟩, hfdγ⟩ := hγ γ
  obtain ⟨lam, hlam, hfr, hgeo⟩ := hfdγ hpc hqc
  have eP := Mup_shortDir D η WF e p hWp.toWFin
  have eQ := Mup_shortDir D η WF e (γ • p) hWq.toWFin
  refine ⟨hMq, ?_, ?_⟩
  · rw [eP, eQ]
    exact Mup_eq_zero_iff_of_deck D η e hlam (hscp hpc) h0p hgq h0q hgeo (hnp hpc) (hnq hqc)
  · rw [eP, eQ, devLenD_eq' _ hqc]
    exact perUnit_bound D η WF e hlam hpc hqc hWp hWq (hlp hpc) (hlq hqc) hfr (hscp hpc) h0p
      hgq h0q hgeo

/-! ## 6. Lemma 7.16 for the stage line -/

/-- **Lemma 7.16, second half, scalar case, for the stage line, without any deck relation of the
stage direction** (tex 2634–2657): the measurable multiplier per unit of `e` vanishes almost
everywhere.  Chain: `exists_unitSet` → `boxMU` (for `shortDir WF e`) →
`BoxInputsM.ae_Mmes_eq_zero` → `ae_Mmes_eq_zero_transfer`.

Hypotheses: `GD` (G); `hWF`, `he`, `hcsc` (D: measurability); `I7` (G); `η` a probability (D: a
label); `hcase` (scalar case, tex 2584–2586); `hcompl` (Lemma 7.2 a.s.); `φ`, `htight` (tightness,
`ae_label_subseq_tight`); `hy` ((5.4), `ae_yperpEventually`); `hgoodx`; `hlinkE` (D: `LinkE`);
`hgood` (good centres a.e.); `hW` (D: `WFeq`); `hnd` (D: nondegeneracy); `hfd` (subspace and leaf
equivariance, see `exists_unitSet`). No relation of the chosen direction under the deck maps is
asked. -/
theorem ae_Mmes_eq_zero_perUnit {η : Measure (unitAreaLocus A)} [IsProbabilityMeasure η]
    (GD : GeomData I) (D : I.CoordData dw dq) {WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ}
    (hWF : Measurable WF) {e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ} (he : Measurable e)
    (hcsc : AEMeasurable (D.csc e) (I.G.lift η)) (I7 : Sec7Inputs I.G)
    (hcase : I.CaseAt (I.ScalC (D.zetaU η)) η)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (unitAreaLocus A), IsCompact K ∧
      ∀ k, η {x | SL2.aSL (-((φ k : ℕ) : ℝ)) • x ∉ K} ≤ ε)
    (hy : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.YperpEventually p)
    (hgoodx : ∀ᵐ x ∂η, x ∈ I.G.good) (hlinkE : I.LinkE D η e)
    (hgood : ∀ᵐ p ∂(I.G.lift η), D.Good η p) (hW : ∀ᵐ p ∂(I.G.lift η), WFeq D WF p)
    (hnd : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → D.csc e p ≠ 0)
    (hfd : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      I.G.comp (γ • p) ∈ I.G.completeC → ∃ lam : ℝ, lam ≠ 0 ∧ FrameDeck D p γ lam ∧
        ∃ (r : ℝ≥0∞) (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw),
          D.θc η (γ • p) = r • (D.θc η p).map (fun z => (N₁ z.1 + N₂ z.2, dilS lam z.2))) :
    ∀ᵐ p ∂(I.G.lift η), D.Mmes η e hcsc p = 0 := by
  have hWin : ∀ᵐ p ∂(I.G.lift η), WFin D WF p := hW.mono fun p hp => hp.toWFin
  have hcsc' : AEMeasurable (D.csc (shortDir WF e)) (I.G.lift η) :=
    hcsc.congr (hWin.mono fun p hp => (csc_shortDir D WF e p hp).symm)
  obtain ⟨S, hSm, hS0, hUT⟩ :=
    exists_unitSet D η I7 WF e hcsc' hcase hgood hlinkE hW hnd hfd
  have h := (boxMU GD D η (shortDir WF e) (measurable_shortDir GD hWF he) hcsc' S hSm hUT hS0
    hgoodx hcompl).ae_Mmes_eq_zero I7 hcase hcompl φ hφ htight hy hgoodx
    (linkE_shortDir WF hlinkE hWin) hgood
  exact ae_Mmes_eq_zero_transfer D η WF e hWin hcsc hcsc' h

end EquivStageClass
end Thm18
end RationalBilliards
