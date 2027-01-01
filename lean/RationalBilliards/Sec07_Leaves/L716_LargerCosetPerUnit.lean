/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.LabelAtlas
import RationalBilliards.Sec07_Leaves.L716_PerUnit

/-!
# Lemma 7.16 for the line of the larger coset, per unit of transported length

As in `Sec07_Leaves/L716_PerUnit.lean` for the stage line, the multiplier of the mixed line is read
per unit
of a transported length (tex 2636, 2650–2651), so that no deck equivariant choice of its direction
is needed. From "deck maps carry leaves to leaves" follows the relation of the leaves in the
coordinates (7.3) (`θc_deck_of_leaves`); `emixOf` is the representative of the new direction
`v̂ + z₀` of a larger coset.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace MixedCoset

open Dynamics Moduli CanonStage GeomCoords BoxFlow StratumInputs Units2 ShortDirBoxes
  EquivStageClass LabelMeas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}
  {dw dq dq' : ℕ} {k : ℕ} {Dl : I.CoordData dw dq}

/-! ## 1. Linear algebra of the coset line -/

/-- the mixed vector `e + ι_Q lq(qc p)` of the larger coset of `p` (in the frame of `Dl`) -/
noncomputable abbrev mixQ (D : CDQ.CoordDataQ Dl dq') (p : I.G.Mt) : Fin I.G.V.dV → ℝ :=
  Dl.e p + Dl.ιQ *ᵥ D.lq (Dl.qc p)

/-- the coordinate vector `(0; 1, l)` of the mixed vector -/
def cmvQ (dw : ℕ) (l : Fin dq → ℝ) : IZ dw dq → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) l)

/-- a right inverse of `convL` -/
def convInv (dw dq : ℕ) (z : Ew dw × Tq dq) : IZ dw dq → ℝ :=
  Sum.elim z.1 (Sum.elim (fun _ => z.2.1) z.2.2)

lemma convL_convInv (z : Ew dw × Tq dq) : convL dw dq (convInv dw dq z) = z :=
  Prod.ext rfl (Prod.ext rfl rfl)

lemma convL_cmvQ (l : Fin dq → ℝ) : convL dw dq (cmvQ dw l) = BoxQ.uL dw l :=
  Prod.ext rfl (Prod.ext rfl rfl)

lemma convL_cz00 (u : Fin (dw + 1) → ℝ) :
    convL dw dq (cz 0 0 u) = (fun i => (cz 0 0 u : IZ dw dq → ℝ) (Sum.inl i), 0) :=
  Prod.ext rfl (Prod.ext rfl (funext fun _ => rfl))

lemma mixQ_eq_Z (D : CDQ.CoordDataQ Dl dq') (p : I.G.Mt) :
    mixQ D p = Dl.Z p *ᵥ cmvQ dw (D.lq (Dl.qc p)) :=
  CosetSec.mixVec_eq_Z D p

/-- **The coset form of `FrameDeck`**: the deck matrix `ρ_γ` carries `W(p) = span(y_p, A_p)` into
`W(γp)` and the mixed vector of the larger coset of `p` to `λ` times that of `γ p`, modulo `W(γp)`.
A statement about the subspaces `W` and `W + ℝ(e + ι_Q lq)` (the line of the larger coset "depends
only on `b`", tex 2593–2596; deck equivariance of the stage subspaces, tex 2470–2471, 2623), not
about a chosen direction. -/
def FrameDeckQ (D : CDQ.CoordDataQ Dl dq') (p : I.G.Mt) (γ : I.G.Γ) (lam : ℝ) : Prop :=
  (∀ u, I.G.ρ γ (Mw Dl p *ᵥ u) ∈ LinearMap.range (Mw Dl (γ • p)).mulVecLin) ∧
    I.G.ρ γ (mixQ D p) - lam • mixQ D (γ • p) ∈ LinearMap.range (Mw Dl (γ • p)).mulVecLin

/-- **(G/D) The leaf map is the deck matrix read in the coordinates (7.3)** ("equivariance of the
coordinates", tex 2623): `ρ_γ` carries the vector with coordinates `c` at `p` to the vector with
coordinates `c'` at `γ p` whenever `convL c' = Lc (convL c)`.  This ties the change of coordinates
`Lc` of the leaves to `ρ_γ`. -/
def CoordTie (Dl : I.CoordData dw dq) (p : I.G.Mt) (γ : I.G.Γ)
    (Lc : (Ew dw × Tq dq) ≃ₗ[ℝ] (Ew dw × Tq dq)) : Prop :=
  ∀ c c' : IZ dw dq → ℝ, convL dw dq c' = Lc (convL dw dq c) →
    I.G.ρ γ (Dl.Z p *ᵥ c) = Dl.Z (γ • p) *ᵥ c'

/-- **The leaf map carries the line of the larger coset to the line of the transported coset with
the frame unit** (linear algebra): under `CoordTie` and `FrameDeckQ λ`, at a full centre `γ p`,
`Lc (0; 1, lq(qc p)) = λ (0; 1, lq(qc γp)) + (w, 0)`. -/
theorem line_of_tie (D : CDQ.CoordDataQ Dl dq') {p : I.G.Mt} {γ : I.G.Γ} {lam : ℝ}
    {Lc : (Ew dw × Tq dq) ≃ₗ[ℝ] (Ew dw × Tq dq)} (hFq : Dl.Full (γ • p))
    (hT : CoordTie Dl p γ Lc) (hfd : FrameDeckQ D p γ lam) :
    ∃ w : Ew dw, Lc (BoxQ.uL dw (D.lq (Dl.qc p))) =
      lam • BoxQ.uL dw (D.lq (Dl.qc (γ • p))) + (w, 0) := by
  obtain ⟨u, hu⟩ := hfd.2
  change Mw Dl (γ • p) *ᵥ u = _ at hu
  set c' := convInv dw dq (Lc (BoxQ.uL dw (D.lq (Dl.qc p)))) with hc'
  have h1 := hT (cmvQ dw (D.lq (Dl.qc p))) c' (by rw [convL_convInv, convL_cmvQ])
  rw [← mixQ_eq_Z] at h1
  have h2 : Dl.Z (γ • p) *ᵥ c' =
      Dl.Z (γ • p) *ᵥ (lam • cmvQ dw (D.lq (Dl.qc (γ • p))) + cz 0 0 u) := by
    rw [← h1, Matrix.mulVec_add, Matrix.mulVec_smul, ← mixQ_eq_Z, ← Mw_mulVec_eq_Z, hu]
    abel
  have h3 := congrArg (Dl.Lm (γ • p) *ᵥ ·) h2
  simp only [Dl.Lm_Z_mulVec hFq] at h3
  refine ⟨fun i => (cz 0 0 u : IZ dw dq → ℝ) (Sum.inl i), ?_⟩
  rw [← convL_convInv (Lc (BoxQ.uL dw (D.lq (Dl.qc p)))), ← hc', h3, map_add, map_smul,
    convL_cmvQ, convL_cz00]

/-- **The linked coset direction is its scalar coordinate times the mixed vector, plus a vector of
`W`** (from `LinkQ`, at a full centre), and the scalar coordinate is nonzero. -/
theorem secι_eq_mix (D : CDQ.CoordDataQ Dl dq')
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) {p : I.G.Mt}
    (hF : Dl.Full p) (h : CosetSec.LinkQ D e p) :
    BoxQ.cq Dl e p ≠ 0 ∧ ∃ u : Fin (dw + 1) → ℝ,
      I.G.secι (I.G.comp p) (e (Dl.qc p)) = BoxQ.cq Dl e p • mixQ D p + Mw Dl p *ᵥ u := by
  obtain ⟨w₀, t, ht, he⟩ := h
  set u : Fin (dw + 1) → ℝ := Fin.cons (w₀ (Sum.inl ())) (fun k => w₀ (Sum.inr k)) with hu
  have hcW : (CoordData.cW (dq := dq) w₀ : IZ dw dq → ℝ) = cz 0 0 u := by
    funext j
    rcases j with (i | i) | (i | i)
    · simp [cz, CoordData.cW, u]
    · simp [cz, CoordData.cW, u]
    · simp [cz, CoordData.cW]
    · simp [cz, CoordData.cW]
  have hce : BoxQ.ceQ Dl e p = CoordData.cW (dq := dq) w₀ + t • cmvQ dw (D.lq (Dl.qc p)) := by
    unfold BoxQ.ceQ
    rw [he, CosetSec.mixVec_eq_Z D p, ← Matrix.mulVec_smul, ← Matrix.mulVec_add,
      Dl.Lm_Z_mulVec hF]
    rfl
  have hcq : BoxQ.cq Dl e p = t := by
    simp [BoxQ.cq, hce, CoordData.cW, cmvQ]
  refine ⟨hcq ▸ ht, u, ?_⟩
  rw [he, hcq, hcW, ← Mw_mulVec_eq_Z]
  abel

/-- **The class relation of the coset directions** (algebra): at full centres `p`, `γ p` with
`LinkQ`, under `FrameDeckQ λ`, `ι e(qc γp) ≡ (cq(γp) / (λ cq p)) ρ_γ ι e(qc p)` modulo `W(γp)`.
The factor is whatever the chosen directions give; nothing about it is assumed. -/
theorem classRelQ (D : CDQ.CoordDataQ Dl dq')
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) {p : I.G.Mt} {γ : I.G.Γ}
    {lam : ℝ} (hFp : Dl.Full p) (hFq : Dl.Full (γ • p)) (hlp : CosetSec.LinkQ D e p)
    (hlq : CosetSec.LinkQ D e (γ • p)) (hfd : FrameDeckQ D p γ lam) (hlam : lam ≠ 0) :
    I.G.secι (I.G.comp (γ • p)) (e (Dl.qc (γ • p))) -
      (BoxQ.cq Dl e (γ • p) / (lam * BoxQ.cq Dl e p)) •
        I.G.ρ γ (I.G.secι (I.G.comp p) (e (Dl.qc p))) ∈
      LinearMap.range (Mw Dl (γ • p)).mulVecLin := by
  obtain ⟨h0p, u, hu⟩ := secι_eq_mix D e hFp hlp
  obtain ⟨-, u', hu'⟩ := secι_eq_mix D e hFq hlq
  obtain ⟨hW, hm⟩ := hfd
  rw [hu', hu, map_add, map_smul]
  set t := BoxQ.cq Dl e p
  set t' := BoxQ.cq Dl e (γ • p)
  set c := t' / (lam * t)
  have hct : t' = c * t * lam := by simp only [c]; field_simp
  have e1 : t' • mixQ D (γ • p) + Mw Dl (γ • p) *ᵥ u' -
      c • (t • I.G.ρ γ (mixQ D p) + I.G.ρ γ (Mw Dl p *ᵥ u)) =
      Mw Dl (γ • p) *ᵥ u' - c • I.G.ρ γ (Mw Dl p *ᵥ u) -
        (c * t) • (I.G.ρ γ (mixQ D p) - lam • mixQ D (γ • p)) := by
    rw [hct]
    simp only [smul_add, smul_sub, mul_smul]
    abel
  rw [e1]
  exact sub_mem (sub_mem ⟨u', rfl⟩ (Submodule.smul_mem _ _ (hW u))) (Submodule.smul_mem _ _ hm)

/-- `W(p)` is carried into `W(γp)`: the frames of `W` are carried by the deck matrices -/
lemma frame_transportQ (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ) {p : I.G.Mt}
    {γ : I.G.Γ}
    (hrp : LinearMap.range (WF (I.G.comp p)).mulVecLin = LinearMap.range (Mw Dl p).mulVecLin)
    (hrq : LinearMap.range (WF (I.G.comp (γ • p))).mulVecLin =
      LinearMap.range (Mw Dl (γ • p)).mulVecLin)
    (hW : ∀ u, I.G.ρ γ (Mw Dl p *ᵥ u) ∈ LinearMap.range (Mw Dl (γ • p)).mulVecLin) :
    ∀ u, I.G.ρ γ (WF (I.G.comp p) *ᵥ u) ∈ LinearMap.range (WF (I.G.comp (γ • p))).mulVecLin := by
  intro u
  have hm : WF (I.G.comp p) *ᵥ u ∈ LinearMap.range (Mw Dl p).mulVecLin := by
    rw [← hrp]; exact ⟨u, rfl⟩
  obtain ⟨u', hu'⟩ := hm
  change Mw Dl p *ᵥ u' = _ at hu'
  rw [← hu', hrq]
  exact hW u'

/-! ## 2. The multiplier per unit of the coset direction under deck maps -/

/-- **`ΛQ` is the absolute rate along the line of the larger coset**: at a good centre with
nonzero leaf, an exponential multiplier `e^{ν s}` of the leaf along `(0; 1, lq(qc p))` gives
`ΛQ p = |ν|` (shear to the scalar line, `Lexp_eq`). -/
theorem ΛQ_eq_of_rate (D : CDQ.CoordDataQ Dl dq') (η : Measure (unitAreaLocus A)) {p : I.G.Mt}
    (hG : Dl.Good η p) (h0 : Dl.θc η p ≠ 0) {ν : ℝ}
    (hν : ∀ s : ℝ, (Dl.θc η p).map (· + s • BoxQ.uL dw (D.lq (Dl.qc p))) =
      ENNReal.ofReal (Real.exp (ν * s)) • Dl.θc η p) :
    BoxQ.ΛQ D η p = |ν| := by
  have hmult : ∀ u : ℝ, (BoxQ.θS D η p).map (· + u • CoordData.uS dw dq) =
      ENNReal.ofReal (Real.exp (ν * u)) • BoxQ.θS D η p := by
    intro u
    rw [BoxQ.θS, Measure.map_map (measurable_add_const _) (BoxQ.continuous_shQ _).measurable]
    have e1 : (fun z => z + u • CoordData.uS dw dq) ∘ BoxQ.shQ (D.lq (Dl.qc p)) =
        BoxQ.shQ (D.lq (Dl.qc p)) ∘ (· + u • BoxQ.uL dw (D.lq (Dl.qc p))) :=
      funext fun z => (BoxQ.shQ_add_smul _ z u).symm
    rw [e1, ← Measure.map_map (BoxQ.continuous_shQ _).measurable (measurable_add_const _), hν u,
      Measure.map_smul _ (BoxQ.continuous_shQ _).measurable.aemeasurable]
  have hloc : IsLocallyFiniteMeasure (Dl.θc η p) :=
    CoordData.isLocallyFiniteMeasure_of_balls hG.2.1
  have hlS : IsLocallyFiniteMeasure (BoxQ.θS D η p) := BoxQ.isLocallyFiniteMeasure_map_shQ _ _
  have hx := Lexp_eq (θ := BoxQ.θS D η) (u := fun _ => CoordData.uS dw dq) (b := p) hlS
    (BoxQ.map_shQ_ne_zero _ h0) hmult
  rw [BoxQ.ΛQ, ← hx]

/-- **The rate along the coset line is transported by the leaf map** (measure algebra): if the
leaf at `γ p` is a multiple of the leaf at `p` pushed by `Lc`, with
`Lc (0; 1, lq(qc p)) = λ (0; 1, lq(qc γp)) + (w, 0)`, the leaf at `γ p` has flat volume along `W`
(good centre) and the leaf at `p` has the multiplier `e^{ν s}` along its coset line, then the
leaf at `γ p` has the multiplier `e^{(ν/λ) s}` along its coset line. -/
theorem rate_deck (D : CDQ.CoordDataQ Dl dq') (η : Measure (unitAreaLocus A)) {p : I.G.Mt}
    {γ : I.G.Γ} {lam ν : ℝ} {r : ℝ≥0∞} {Lc : (Ew dw × Tq dq) ≃ₗ[ℝ] (Ew dw × Tq dq)}
    {w : Ew dw} (hlam : lam ≠ 0) (hGq : Dl.Good η (γ • p))
    (hθ : Dl.θc η (γ • p) = r • (Dl.θc η p).map Lc)
    (hL : Lc (BoxQ.uL dw (D.lq (Dl.qc p))) = lam • BoxQ.uL dw (D.lq (Dl.qc (γ • p))) + (w, 0))
    (hν : ∀ s : ℝ, (Dl.θc η p).map (· + s • BoxQ.uL dw (D.lq (Dl.qc p))) =
      ENNReal.ofReal (Real.exp (ν * s)) • Dl.θc η p) :
    ∀ s : ℝ, (Dl.θc η (γ • p)).map (· + s • BoxQ.uL dw (D.lq (Dl.qc (γ • p)))) =
      ENNReal.ofReal (Real.exp (ν / lam * s)) • Dl.θc η (γ • p) := by
  have hLm : Measurable Lc :=
    (LinearMap.continuous_of_finiteDimensional Lc.toLinearMap).measurable
  intro s
  set uq := BoxQ.uL dw (D.lq (Dl.qc (γ • p)))
  set up := BoxQ.uL dw (D.lq (Dl.qc p))
  have h2 : (Dl.θc η (γ • p)).map (· + ((s / lam) • w, (0 : Tq dq))) = Dl.θc η (γ • p) :=
    Dl.flat_all η hGq _
  calc (Dl.θc η (γ • p)).map (· + s • uq)
      = ((Dl.θc η (γ • p)).map (· + ((s / lam) • w, (0 : Tq dq)))).map (· + s • uq) := by
        rw [h2]
    _ = (Dl.θc η (γ • p)).map (· + (s / lam) • Lc up) := by
        rw [Measure.map_map (measurable_add_const _) (measurable_add_const _), hL]
        congr 1
        funext z
        simp only [Function.comp_apply, smul_add, smul_smul]
        rw [div_mul_cancel₀ s hlam]
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.smul_fst, Prod.smul_mk, smul_zero]
          abel
        · simp only [Prod.snd_add, Prod.smul_snd, Prod.smul_mk, smul_zero, add_zero]
    _ = r • ((Dl.θc η p).map (· + (s / lam) • up)).map Lc := by
        rw [hθ, Measure.map_smul _ (measurable_add_const _).aemeasurable,
          Measure.map_map (measurable_add_const _) hLm,
          Measure.map_map hLm (measurable_add_const _)]
        congr 2
        funext z
        simp only [Function.comp_apply, map_add, map_smul]
    _ = ENNReal.ofReal (Real.exp (ν / lam * s)) • Dl.θc η (γ • p) := by
        rw [hν (s / lam), Measure.map_smul _ hLm.aemeasurable, smul_comm, ← hθ]
        congr 3
        ring

/-- **Deck relation of `ΛQ` with the frame unit**: `ΛQ(γp) · |λ| = ΛQ p` at a centre `p` whose
`J_x` is the line of its larger coset (mixed case) with nonzero leaf, `γ p` good with nonzero
leaf, under the leaf relation `θc(γp) = r · Lc_* θc p` and the line relation of `Lc`. -/
theorem ΛQ_mul_abs_eq (D : CDQ.CoordDataQ Dl dq') (η : Measure (unitAreaLocus A)) {p : I.G.Mt}
    {γ : I.G.Γ} {lam : ℝ} {r : ℝ≥0∞} {Lc : (Ew dw × Tq dq) ≃ₗ[ℝ] (Ew dw × Tq dq)}
    {w : Ew dw} (hlam : lam ≠ 0)
    (hline : lineal (rayStab (Tq dq) (Dl.zetaU η p)) =
      Submodule.span ℝ {((1 : ℝ), D.lq (Dl.qc p))}) (h0 : Dl.θc η p ≠ 0)
    (hGq : Dl.Good η (γ • p)) (h0q : Dl.θc η (γ • p) ≠ 0)
    (hθ : Dl.θc η (γ • p) = r • (Dl.θc η p).map Lc)
    (hL : Lc (BoxQ.uL dw (D.lq (Dl.qc p))) = lam • BoxQ.uL dw (D.lq (Dl.qc (γ • p))) + (w, 0)) :
    BoxQ.ΛQ D η (γ • p) * |lam| = BoxQ.ΛQ D η p := by
  obtain ⟨ν, hν⟩ := BoxQ.exists_rate_lineQ D η hline h0
  have hGp : Dl.Good η p := Dl.GoodU_one η (BoxQ.mem_GsetU_of_lineQ D η hline)
  rw [ΛQ_eq_of_rate D η hGp h0 hν, ΛQ_eq_of_rate D η hGq h0q (rate_deck D η hlam hGq hθ hL hν),
    abs_div, div_mul_cancel₀ _ (abs_ne_zero.2 hlam)]

/-- **The multiplier per unit of the coset direction is transported with the factor of the class
relation**: `|cq(γp)/(λ cq p)| · MQ p = MQ(γp)`, with nonzero scalar coordinates.  Hypotheses:
full centres, `LinkQ` at both, `FrameDeckQ λ`, `CoordTie`, the leaf relation, the mixed case at
`p`, good `γ p`, nonzero leaves. -/
theorem MQ_transport (D : CDQ.CoordDataQ Dl dq') (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) {p : I.G.Mt} {γ : I.G.Γ}
    {lam : ℝ} {r : ℝ≥0∞} {Lc : (Ew dw × Tq dq) ≃ₗ[ℝ] (Ew dw × Tq dq)} (hlam : lam ≠ 0)
    (hFp : Dl.Full p) (hlp : CosetSec.LinkQ D e p) (hlq : CosetSec.LinkQ D e (γ • p))
    (hfd : FrameDeckQ D p γ lam) (hT : CoordTie Dl p γ Lc)
    (hθ : Dl.θc η (γ • p) = r • (Dl.θc η p).map Lc)
    (hline : lineal (rayStab (Tq dq) (Dl.zetaU η p)) =
      Submodule.span ℝ {((1 : ℝ), D.lq (Dl.qc p))}) (h0 : Dl.θc η p ≠ 0)
    (hGq : Dl.Good η (γ • p)) (h0q : Dl.θc η (γ • p) ≠ 0) :
    BoxQ.cq Dl e p ≠ 0 ∧ BoxQ.cq Dl e (γ • p) ≠ 0 ∧
      |BoxQ.cq Dl e (γ • p) / (lam * BoxQ.cq Dl e p)| * BoxQ.MQ D η e p =
        BoxQ.MQ D η e (γ • p) := by
  have hFq : Dl.Full (γ • p) := hGq.1
  obtain ⟨w, hL⟩ := line_of_tie D hFq hT hfd
  have hΛ := ΛQ_mul_abs_eq D η hlam hline h0 hGq h0q hθ hL
  obtain ⟨h0p, -⟩ := secι_eq_mix D e hFp hlp
  obtain ⟨h0q', -⟩ := secι_eq_mix D e hFq hlq
  refine ⟨h0p, h0q', ?_⟩
  simp only [BoxQ.MQ]
  rw [← hΛ, abs_div, abs_mul]
  have ha : |BoxQ.cq Dl e p| ≠ 0 := abs_ne_zero.2 h0p
  have hl : |lam| ≠ 0 := abs_ne_zero.2 hlam
  field_simp

/-- **The per-unit transport bound for the coset line** (tex 2636, 2649–2652, "The proof applies
to a mixed line as well", tex 2609): at complete centres `p`, `γ p`, the developed length of the
shortest representative of the coset direction at `γ p`, times the multiplier per unit at `p`, is
at most `(dim V + 1)` times the multiplier at `γ p` times the length of the deck transport of the
fixed class `ι shortDirQ(qc p)`.  The factor between the coset directions at `p` and `γ p` is
arbitrary; it cancels against the ratio of the multipliers.  No deck relation of the chosen
direction is assumed. -/
theorem perUnit_boundQ (D : CDQ.CoordDataQ Dl dq') (η : Measure (unitAreaLocus A))
    (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) {p : I.G.Mt} {γ : I.G.Γ}
    {lam : ℝ} {r : ℝ≥0∞} {Lc : (Ew dw × Tq dq) ≃ₗ[ℝ] (Ew dw × Tq dq)} (hlam : lam ≠ 0)
    (hpc : I.G.comp p ∈ I.G.completeC) (hqc : I.G.comp (γ • p) ∈ I.G.completeC)
    (hWp : WFeq Dl WF p) (hWq : WFeq Dl WF (γ • p))
    (hlp : CosetSec.LinkQ D e p) (hlq : CosetSec.LinkQ D e (γ • p))
    (hfd : FrameDeckQ D p γ lam) (hT : CoordTie Dl p γ Lc)
    (hθ : Dl.θc η (γ • p) = r • (Dl.θc η p).map Lc)
    (hline : lineal (rayStab (Tq dq) (Dl.zetaU η p)) =
      Submodule.span ℝ {((1 : ℝ), D.lq (Dl.qc p))}) (h0 : Dl.θc η p ≠ 0)
    (hGq : Dl.Good η (γ • p)) (h0q : Dl.θc η (γ • p) ≠ 0) :
    ‖I.G.secι (I.G.comp (γ • p)) (ShortDirBoxes.shortDirQ WF e (Dl.qc (γ • p)))‖ *
        BoxQ.MQ D η e p ≤
      ((I.G.V.dV : ℝ) + 1) * (BoxQ.MQ D η e (γ • p) *
        ‖I.G.ρ γ (I.G.secι (I.G.comp p) (ShortDirBoxes.shortDirQ WF e (Dl.qc p)))‖) := by
  obtain ⟨hFp, hWyp, -, hrp⟩ := hWp hpc
  obtain ⟨hFq, hWyq, hfullq, hrq⟩ := hWq hqc
  obtain ⟨-, -, hM⟩ := MQ_transport D η e hlam hFp hlp hlq hfd hT hθ hline h0 hGq h0q
  have hcl := classRelQ D e hFp hFq hlp hlq hfd hlam
  rw [← hrq] at hcl
  have hLW := frame_transportQ WF hrp hrq hfd.1
  have hws : I.G.secι (I.G.comp p) (e (Dl.qc p)) -
      I.G.secι (I.G.comp p) (ShortDirBoxes.shortDirQ WF e (Dl.qc p)) ∈
        LinearMap.range (WF (I.G.comp p)).mulVecLin :=
    secι_shortDir_sub_mem (fun b => e (b, (Dl.qc p).2)) hpc hWyp
  have h1 := norm_offProj_le_of_class hfullq (I.G.ρ γ).toLinearMap hLW hws hcl
  have hs : I.G.secι (I.G.comp (γ • p)) (ShortDirBoxes.shortDirQ WF e (Dl.qc (γ • p))) =
      offProj (WF (I.G.comp (γ • p))) *ᵥ I.G.secι (I.G.comp (γ • p)) (e (Dl.qc (γ • p))) :=
    secι_shortDir (fun b => e (b, (Dl.qc (γ • p)).2)) hqc hWyq
  rw [← hs] at h1
  calc _ ≤ ((I.G.V.dV : ℝ) + 1) * (|BoxQ.cq Dl e (γ • p) / (lam * BoxQ.cq Dl e p)| *
        ‖(I.G.ρ γ).toLinearMap
          (I.G.secι (I.G.comp p) (ShortDirBoxes.shortDirQ WF e (Dl.qc p)))‖) *
          BoxQ.MQ D η e p := mul_le_mul_of_nonneg_right h1 (BoxQ.MQ_nonneg D η e p)
    _ = _ := by
        rw [← hM]
        simp only [LinearEquiv.coe_toLinearMap]
        ring

/-- **The vanishing of the multiplier per unit of the coset direction is deck invariant**
(hypotheses as in `MQ_transport`). -/
theorem MQ_eq_zero_iff_of_deck (D : CDQ.CoordDataQ Dl dq') (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) {p : I.G.Mt} {γ : I.G.Γ}
    {lam : ℝ} {r : ℝ≥0∞} {Lc : (Ew dw × Tq dq) ≃ₗ[ℝ] (Ew dw × Tq dq)} (hlam : lam ≠ 0)
    (hFp : Dl.Full p) (hlp : CosetSec.LinkQ D e p) (hlq : CosetSec.LinkQ D e (γ • p))
    (hfd : FrameDeckQ D p γ lam) (hT : CoordTie Dl p γ Lc)
    (hθ : Dl.θc η (γ • p) = r • (Dl.θc η p).map Lc)
    (hline : lineal (rayStab (Tq dq) (Dl.zetaU η p)) =
      Submodule.span ℝ {((1 : ℝ), D.lq (Dl.qc p))}) (h0 : Dl.θc η p ≠ 0)
    (hGq : Dl.Good η (γ • p)) (h0q : Dl.θc η (γ • p) ≠ 0) :
    BoxQ.MQ D η e (γ • p) = 0 ↔ BoxQ.MQ D η e p = 0 := by
  obtain ⟨h0p, h0q', hM⟩ := MQ_transport D η e hlam hFp hlp hlq hfd hT hθ hline h0 hGq h0q
  have hc : |BoxQ.cq Dl e (γ • p) / (lam * BoxQ.cq Dl e p)| ≠ 0 :=
    abs_ne_zero.2 (div_ne_zero h0q' (mul_ne_zero hlam h0p))
  rw [← hM, mul_eq_zero]
  simp [hc]

/-! ## 3. Box inputs per unit of transported length for the coset line, and their consumer -/

private lemma aSL_cancelU (j : ℝ) {Z : Type*} [MulAction SL(2, ℝ) Z] (q : Z) :
    SL2.aSL j • SL2.aSL (-j) • q = q := by
  rw [← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]

/-- **Box-local inputs of Lemma 7.16 for the coset line, with the length of the pulled-back class
read per unit** (tex 2634–2657; "The proof applies to a mixed line as well", tex 2609). Coset
version of `StratumInputs.BoxInputsM`, for the sections enlarged by a line;
`ℓ, hℓm, hℓpos, hsame, hcmp` are those of `BoxInputsM` (quotes there) with the multiplier per unit
of the coset direction `MQ` and the chart length `ℓe j i (qc q)` of the coset direction at the
marked lift `q` of the box. `ℓ` is free (the chart length of the transported class), so "the same
multiplier" (`hsame`) does not force the factor between the directions at different lifts to be
`1`. Constructed from `GeomData` by `boxQU`. -/
structure BoxInputsQU (D : CDQ.CoordDataQ Dl dq') (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) where
  hcq : AEMeasurable (BoxQ.cq Dl e) (I.G.lift η)
  inner : ℕ → Set (unitAreaLocus A)
  outer : ℕ → Set (unitAreaLocus A)
  hinF : Box716.FinCover μ.support inner
  hout : ∀ i, MeasurableSet (outer i)
  hio : ∀ i, inner i ⊆ outer i
  hcov : μ.support ⊆ ⋃ i, inner i
  s : ℕ → unitAreaLocus A → I.G.Mt
  hsm : ∀ i, Measurable (s i)
  hspr : ∀ i, ∀ x ∈ outer i, I.G.pr (s i x) = x
  hsimg : ∀ i E, MeasurableSet E → E ⊆ outer i → MeasurableSet (s i '' E)
  ℓe : ℕ → ℕ → I.G.Cmp × (Fin I.G.V.dV → ℝ) → ℝ
  hℓem : ∀ j i, Measurable (ℓe j i)
  hℓepos : ∀ j i c, 0 < ℓe j i c
  δ : ℕ → ℝ
  hδ : ∀ i, 0 < δ i
  hmargin : ∀ (j : ℕ) i, ∀ x ∈ inner i, ∀ b ∈ I.G.completeC, ∀ w,
    I.G.Φ b w = SL2.aSL (j : ℝ) • s i x → ∀ sg : ℝ, (sg = 1 ∨ sg = -1) →
      SL2.aSL (-(j : ℝ)) • I.G.Φ b (w + (sg * (δ i / ℓe j i (b, CosetSec.qpS Dl b w))) •
        e (b, CosetSec.qpS Dl b w)) ∈ s i '' outer i
  ℓ : ℕ → ℕ → I.G.Mt → ℝ
  hℓm : ∀ j i, Measurable (ℓ j i)
  hℓpos : ∀ j i p, 0 < ℓ j i p
  hsame : ∀ (j : ℕ) i, ∀ᵐ y ∂η, ∀ p : I.G.Mt, I.G.pr p = y → I.G.comp p ∈ I.G.completeC →
    SL2.aSL (-(j : ℝ)) • y ∈ inner i →
      BoxQ.MQ D η e (SL2.aSL (j : ℝ) • s i (SL2.aSL (-(j : ℝ)) • y)) * ℓ j i p =
        BoxQ.MQ D η e p * ℓe j i (Dl.qc (SL2.aSL (j : ℝ) • s i (SL2.aSL (-(j : ℝ)) • y)))
  hcmp : ∀ i, ∀ K : Set (unitAreaLocus A), IsCompact K → ∃ Kc : ℝ, 0 ≤ Kc ∧
    ∀ p : I.G.Mt, ∃ w : Fin I.G.V.dV → ℝ, I.G.V.Ωf w (I.G.dev p).2 = 0 ∧ ∀ j : ℕ,
      SL2.aSL (-(j : ℝ)) • I.G.pr p ∈ K → SL2.aSL (-(j : ℝ)) • I.G.pr p ∈ outer i →
        ℓ j i p ^ 2 ≤ Kc * (Real.exp (-(2 * (j : ℝ))) * I.G.harmQ (SL2.aSL (-(j : ℝ)) • p) w)

lemma BoxInputsQU.measurableSet_inner {D : CDQ.CoordDataQ Dl dq'} {η : Measure (unitAreaLocus A)}
    {e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ} (B : BoxInputsQU D η e)
    (i : ℕ) : MeasurableSet (B.inner i) :=
  B.hinF.meas i

/-- **Lemma 7.16, second half, for the coset line, with the length of the pulled-back class read
per unit: the multiplier per unit of the coset direction vanishes at almost every centre** (tex
2634–2657).  For each deck translate `γ · sec` of the Borel section the contradiction
`Box716.ae_eq_zero_of_box_bounds3` is run with the terminal multiplier `F(y) = MQ(γ · sec y)`, the
box multipliers `MQ(q) / ℓe(qc q)` at the marked lifts `q`, (7.6) per box
(`BoxQ.measure_inner_ge_le_boxQ`), the length `ℓ(γ · sec y)` of the pulled-back class, the relation
`hsame` and "length → 0 at compact hits" (`hcmp` with (5.4)).  No deck relation of the coset
direction is used.

Inputs: `B` (G/D); `I7` (G); `η` a probability (D: a label); `hcase` (the case `ScalSetQ`,
Corollary 7.15 mixed alternative with the line selection and `LinkQ`); `hcompl` (Lemma 7.2 a.s.);
`φ, htight` (tightness, `ae_label_subseq_tight`); `hy` ((5.4)); `hgoodx` (good locus); `hgood`
(good centres of `Dl` a.e.). -/
theorem BoxInputsQU.ae_MQmes_eq_zero {D : CDQ.CoordDataQ Dl dq'} {η : Measure (unitAreaLocus A)}
    [IsProbabilityMeasure η] {e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ}
    (B : BoxInputsQU D η e) (I7 : Sec7Inputs I.G)
    (hcase : I.CaseAt (· ∈ CosetSec.ScalSetQ D e η) η)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (unitAreaLocus A), IsCompact K ∧
      ∀ k, η {x | SL2.aSL (-((φ k : ℕ) : ℝ)) • x ∉ K} ≤ ε)
    (hy : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.YperpEventually p)
    (hgoodx : ∀ᵐ x ∂η, x ∈ I.G.good) (hgood : ∀ᵐ p ∂(I.G.lift η), Dl.Good η p) :
    ∀ᵐ p ∂(I.G.lift η), BoxQ.MQmes D η e B.hcq p = 0 := by
  have := I7.standardBorel
  have := I7.measurableEq
  set M := BoxQ.MQmes D η e B.hcq with hMdef
  have hMm : Measurable M := BoxQ.measurable_MQmes D η e B.hcq
  have hcos := BoxQ.boxCosQ_of_good D η I7 e hcase hgood M (BoxQ.ae_MQmes_eq D η e B.hcq)
  have hcompl0 := lift_incomplete_null (I := I) η hcompl
  have hNl : I.G.lift η {p | M p ≠ BoxQ.MQ D η e p} = 0 :=
    ae_iff.1 (BoxQ.ae_MQmes_eq D η e B.hcq)
  have hTr := I.ae_lifts_notMem η hgoodx hNl
  have hTr' : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → M p = BoxQ.MQ D η e p := by
    filter_upwards [hTr] with x hx p hp
    by_contra h
    exact hx p hp h
  have hsupp : ∀ᵐ x ∂η, x ∈ μ.support := hgoodx.mono fun x hx => hx.2
  have hγ : ∀ γ : I.G.Γ, ∀ᵐ y ∂η, M (γ • I.G.sec y) = 0 := by
    intro γ
    have hγs : Measurable fun y : unitAreaLocus A => γ • I.G.sec y :=
      (I.G.deck_cont γ).measurable.comp I.G.sec_meas
    refine Box716.ae_eq_zero_of_box_bounds3 η (by rw [measure_univ])
      (fun j x => SL2.aSL (-(j : ℝ)) • x) (fun j => measurable_smul_unitArea _)
      (fun y => M (γ • I.G.sec y)) (fun y => BoxQ.MQmes_nonneg D η e B.hcq _) φ hφ htight
      B.inner B.outer μ.support (Measure.isClosed_support (μ := μ)) B.hinF B.hio B.hout
      (fun j => by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [hsupp] with y hy hy'
        exact hy' ((I.G.smul_mem_support_iff _ y).2 hy))
      (fun j i x => M (SL2.aSL (j : ℝ) • B.s i x) /
        B.ℓe j i (Dl.qc (SL2.aSL (j : ℝ) • B.s i x))) B.δ B.hδ
      (fun j i Bv => BoxQ.measure_inner_ge_le_boxQ η I7 e M hMm hcos hcompl0
        (B.inner i) (B.outer i) (B.measurableSet_inner i) (B.hout i) (B.hio i) (B.s i)
        (B.hsm i) (B.hspr i) (B.hsimg i) (B.ℓe j i) (B.hℓem j i) (B.hℓepos j i) (B.hδ i) j
        (B.hmargin j i) Bv)
      (fun j i y => B.ℓ j i (γ • I.G.sec y)) (fun j i => (B.hℓm j i).comp hγs)
      (fun j i y => B.hℓpos j i _) (fun j i => ?_) (fun i K hK r hr => ?_)
    · -- the relation with the terminal multiplier
      filter_upwards [B.hsame j i, hTr', hcompl, hgoodx] with y hs hT hc hg hin
      have hp : I.G.pr (γ • I.G.sec y) = y := by rw [I.G.pr_deck, I.G.pr_sec y hg.2]
      have hq : I.G.pr (SL2.aSL (j : ℝ) • B.s i (SL2.aSL (-(j : ℝ)) • y)) = y := by
        rw [I.G.pr_smul, B.hspr i _ (B.hio i hin), aSL_cancelU]
      have h1 := hs _ hp (hc _ hp) hin
      have hℓe := B.hℓepos j i (Dl.qc (SL2.aSL (j : ℝ) • B.s i (SL2.aSL (-(j : ℝ)) • y)))
      show M (SL2.aSL (j : ℝ) • B.s i (SL2.aSL (-(j : ℝ)) • y)) /
          B.ℓe j i (Dl.qc (SL2.aSL (j : ℝ) • B.s i (SL2.aSL (-(j : ℝ)) • y))) *
          B.ℓ j i (γ • I.G.sec y) = M (γ • I.G.sec y)
      rw [hT _ hq, hT _ hp, div_mul_eq_mul_div, div_eq_iff hℓe.ne', h1]
    · -- length → 0 at compact hits, from (5.4) at the lift `γ · sec y`
      obtain ⟨Kc, hKc, hx⟩ := B.hcmp i K hK
      filter_upwards [hy, hgoodx] with y hyy hg
      have hp : I.G.pr (γ • I.G.sec y) = y := by rw [I.G.pr_deck, I.G.pr_sec y hg.2]
      obtain ⟨w, hw, hj⟩ := hx (γ • I.G.sec y)
      have h := I.G.eventually_len_lt_of_yperp (hyy _ hp) hw hKc
        (fun j => B.ℓ j i (γ • I.G.sec y))
        (fun j => SL2.aSL (-(j : ℝ)) • y ∈ K ∧ SL2.aSL (-(j : ℝ)) • y ∈ B.outer i)
        (fun j hj' => hj j (by rw [hp]; exact hj'.1) (by rw [hp]; exact hj'.2)) hr
      filter_upwards [h] with j hj hK' hO
      exact hj ⟨hK', hO⟩
  have hall := ae_all_iff.2 hγ
  refine I.ae_lift_of_ae η ?_
  filter_upwards [hall, hgoodx] with x hx hg p hp
  have hpg : I.G.pr p ∈ I.G.good := hp ▸ hg
  have h := I.G.repElt_spec hpg
  rw [hp] at h
  rw [← h]
  exact hx _

/-! ## 4. Construction of the per-unit coset boxes from `GeomData` -/

/-- **The per-unit transport at a centre, coset line**: at a complete centre `p`, the measurable
multiplier agrees with `MQ` at `p` and at its complete deck translates, the vanishing of `MQ` is
deck invariant, and the developed lengths of the coset directions at the translates, times
`MQ p`, are bounded by `MQ(γp)` times the deck transport of one class `w ⊥ y_p`. -/
def UnitTransportQ (D : CDQ.CoordDataQ Dl dq') (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (hcq : AEMeasurable (BoxQ.cq Dl e) (I.G.lift η)) (p : I.G.Mt) : Prop :=
  I.G.comp p ∈ I.G.completeC → BoxQ.MQmes D η e hcq p = BoxQ.MQ D η e p ∧
  ∃ w : Fin I.G.V.dV → ℝ, I.G.V.Ωf w (I.G.dev p).2 = 0 ∧ ∃ C : ℝ, ∀ γ : I.G.Γ,
    I.G.comp (γ • p) ∈ I.G.completeC →
      BoxQ.MQmes D η e hcq (γ • p) = BoxQ.MQ D η e (γ • p) ∧
      (BoxQ.MQ D η e (γ • p) = 0 ↔ BoxQ.MQ D η e p = 0) ∧
      devLen e (Dl.qc (γ • p)) * BoxQ.MQ D η e p ≤ C * (BoxQ.MQ D η e (γ • p) * ‖I.G.ρ γ w‖)

/-- the centres where the box length is read per unit of the transported class (coset line) -/
def mainSetQ (GD : GeomData I) (D : CDQ.CoordDataQ Dl dq') (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (hcq : AEMeasurable (BoxQ.cq Dl e) (I.G.lift η)) (S : Set I.G.Mt) (j i : ℕ) : Set I.G.Mt :=
  I.goodC ∩ S ∩ {p | BoxQ.MQmes D η e hcq p ≠ 0} ∩
    {p | BoxQ.MQmes D η e hcq (qf GD j i p) ≠ 0} ∩ {p | devLen e (Dl.qc (qf GD j i p)) ≠ 0}

lemma measurableSet_mainSetQ (GD : GeomData I) (D : CDQ.CoordDataQ Dl dq')
    (η : Measure (unitAreaLocus A))
    {e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ} (he : Measurable e)
    (hcq : AEMeasurable (BoxQ.cq Dl e) (I.G.lift η)) {S : Set I.G.Mt} (hS : MeasurableSet S)
    (j i : ℕ) : MeasurableSet (mainSetQ GD D η e hcq S j i) := by
  have hM := BoxQ.measurable_MQmes D η e hcq
  have hq := measurable_qf GD j i
  have hN := (measurable_devLen GD he).comp (Dl.measurable_qc.comp hq)
  exact (((measurableSet_goodC.inter hS).inter
    (measurableSet_eq_fun hM measurable_const).compl).inter
    (measurableSet_eq_fun (hM.comp hq) measurable_const).compl).inter
    (measurableSet_eq_fun hN measurable_const).compl

/-- a nonzero scalar coordinate forces a nonzero developed coset direction -/
lemma secι_ne_zero_of_cq {e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ}
    {q : I.G.Mt} (h : BoxQ.cq Dl e q ≠ 0) : I.G.secι (I.G.comp q) (e (Dl.qc q)) ≠ 0 := by
  intro h0
  apply h
  simp only [BoxQ.cq, BoxQ.ceQ, h0, Matrix.mulVec_zero, Pi.zero_apply]

open Classical in
/-- **`BoxInputsQU` for the coset line, per unit of transported length** (tex 2634–2657, 2609).
The boxes, marked lifts and margins are those of `GD` (G); the chart length of the coset direction
at time `-j` is `ℓe j i c = lenU j ‖ι e c‖` (margin `δ_i`, `GeomData.margin_time`); the length of
the pulled-back class at a lift `p` is read at the marked lift `q` as
`ℓ = ℓe(qc q) · MQmes p / MQmes q` (the chart length of the transported class) on `mainSetQ`, and
the floor `e^{-2j}` elsewhere. `hsame` is then an identity (with the deck invariance of the zero
set of `MQ`), and `hcmp` is `GeomData.hcmp_core` applied to `‖ι e(qc q)‖ / MQmes q`, whose deck
bound is the per-unit transport. Hypotheses: `he` (D: measurable directions), `hcq` (D),
`S, hSm, hUT, hS0` (a measurable conull set of centres with `UnitTransportQ`, from
`exists_unitSetQ`), `hgoodx`, `hcompl`. -/
noncomputable def boxQU (GD : GeomData I) (D : CDQ.CoordDataQ Dl dq')
    (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) (he : Measurable e)
    (hcq : AEMeasurable (BoxQ.cq Dl e) (I.G.lift η)) (S : Set I.G.Mt) (hSm : MeasurableSet S)
    (hUT : ∀ p ∈ S, UnitTransportQ D η e hcq p) (hS0 : I.G.lift η Sᶜ = 0)
    (hgoodx : ∀ᵐ y ∂η, y ∈ I.G.good)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) :
    BoxInputsQU D η e where
  hcq := hcq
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
  ℓe j _ c := lenU j (devLen e c)
  hℓem j _ := (measurable_lenU j).comp (measurable_devLen GD he)
  hℓepos j _ c := lenU_pos j (devLen_nonneg e c)
  δ := GD.δ
  hδ := GD.hδ
  hmargin j i x hx b hb w hw sg hsg := by
    have hL := lenU_pos j (devLen_nonneg e (b, CosetSec.qpS Dl b w))
    refine GD.margin_time j i hx hb hw ?_
    have hN : devLen e (b, CosetSec.qpS Dl b w) = ‖I.G.secι b (e (b, CosetSec.qpS Dl b w))‖ :=
      devLen_eq e (c := (b, CosetSec.qpS Dl b w)) hb
    have hsg' : |sg| = 1 := by rcases hsg with h | h <;> simp [h]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_mul, hsg', one_mul,
      abs_of_pos (div_pos (GD.hδ i) hL), ← hN]
    exact exp_mul_div_lenU_le j (devLen_nonneg _ _) (GD.hδ i)
  ℓ j i p := if p ∈ mainSetQ GD D η e hcq S j i then
      lenU j (devLen e (Dl.qc (qf GD j i p))) *
        (BoxQ.MQmes D η e hcq p / BoxQ.MQmes D η e hcq (qf GD j i p))
    else Real.exp (-(2 * (j : ℝ)))
  hℓm j i := by
    have hM := BoxQ.measurable_MQmes D η e hcq
    have hq := measurable_qf GD j i
    have hN := (measurable_devLen GD he).comp (Dl.measurable_qc.comp hq)
    exact Measurable.ite (measurableSet_mainSetQ GD D η he hcq hSm j i)
      (((measurable_lenU j).comp hN).mul (hM.div (hM.comp hq))) measurable_const
  hℓpos j i p := by
    split_ifs with h
    · obtain ⟨⟨⟨⟨-, -⟩, h1⟩, h2⟩, -⟩ := h
      have h1' : 0 < BoxQ.MQmes D η e hcq p :=
        lt_of_le_of_ne (BoxQ.MQmes_nonneg D η e hcq p) (Ne.symm h1)
      have h2' : 0 < BoxQ.MQmes D η e hcq (qf GD j i p) :=
        lt_of_le_of_ne (BoxQ.MQmes_nonneg D η e hcq _) (Ne.symm h2)
      exact mul_pos (lenU_pos j (devLen_nonneg e _)) (div_pos h1' h2')
    · exact Real.exp_pos _
  hsame j i := by
    have hlift := I.ae_lifts_notMem η hgoodx hS0
    filter_upwards [hlift, hgoodx, hcompl] with y hyS hg hyc p hp hpc hin
    subst hp
    set q := SL2.aSL (j : ℝ) • GD.s i (SL2.aSL (-(j : ℝ)) • I.G.pr p) with hqdef
    have hqq : qf GD j i p = q := rfl
    have hqpr : I.G.pr q = I.G.pr p := by
      rw [hqdef, I.G.pr_smul, GD.hspr i _ (GD.hio i hin), aSL_cancelU]
    obtain ⟨γ, hγ⟩ := I.G.fiber p q hqpr.symm hg.1
    have hqc : I.G.comp q ∈ I.G.completeC := hyc q hqpr
    have hpS : p ∈ S := by simpa using hyS p rfl
    obtain ⟨hMp, w, hw, C, hC⟩ := hUT p hpS hpc
    obtain ⟨hMq, hzero, -⟩ := hC γ (hγ ▸ hqc)
    rw [hγ] at hMq hzero
    by_cases hm0 : BoxQ.MQ D η e p = 0
    · rw [hm0, hzero.2 hm0, zero_mul, zero_mul]
    · have hmq : BoxQ.MQ D η e q ≠ 0 := fun h => hm0 (hzero.1 h)
      have hcq0 : BoxQ.cq Dl e q ≠ 0 := by
        intro h; apply hmq; simp [BoxQ.MQ, h]
      have hNq : devLen e (Dl.qc q) ≠ 0 := by
        rw [devLen_eq e (c := Dl.qc q) hqc]
        exact norm_ne_zero_iff.2 (secι_ne_zero_of_cq hcq0)
      have hmain : p ∈ mainSetQ GD D η e hcq S j i := by
        refine ⟨⟨⟨⟨⟨hg, hpc⟩, hpS⟩, ?_⟩, ?_⟩, ?_⟩
        · show BoxQ.MQmes D η e hcq p ≠ 0
          rw [hMp]; exact hm0
        · show BoxQ.MQmes D η e hcq (qf GD j i p) ≠ 0
          rw [hqq, hMq]; exact hmq
        · show devLen e (Dl.qc (qf GD j i p)) ≠ 0
          rw [hqq]; exact hNq
      simp only [hmain, ↓reduceIte, hqq]
      rw [hMp, hMq]
      field_simp
  hcmp i K hK := by
    set M := BoxQ.MQmes D η e hcq with hMdef
    set Lp : I.G.Mt → ℝ := fun q => if M q = 0 then 0 else devLen e (Dl.qc q) / M q
      with hLpdef
    have hLp : ∀ q, 0 ≤ Lp q := by
      intro q
      simp only [hLpdef]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (devLen_nonneg e _) (BoxQ.MQmes_nonneg D η e hcq q)
    obtain ⟨Kc, hKc, hcore⟩ := GD.hcmp_core Lp hLp i K hK
    refine ⟨Kc + 1, by positivity, fun p => ?_⟩
    by_cases hP : p ∈ I.goodC ∧ p ∈ S ∧ M p ≠ 0
    · obtain ⟨hpG, hpS, hMp0⟩ := hP
      obtain ⟨hMp, w, hw, C, hC⟩ := hUT p hpS hpG.2
      have hMpos : 0 < M p := lt_of_le_of_ne (BoxQ.MQmes_nonneg D η e hcq p) (Ne.symm hMp0)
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
              lt_of_le_of_ne (BoxQ.MQmes_nonneg D η e hcq _) (Ne.symm hq0)
            rw [div_le_iff₀ hqpos]
            rw [← hMp, ← hMq] at hb
            have hb' : devLen e (Dl.qc (γ • p)) * M p ≤
                max C 0 * (M (γ • p) * ‖I.G.ρ γ w‖) :=
              hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (mul_nonneg hqpos.le (norm_nonneg _)))
            have e1 : max C 0 / M p * ‖I.G.ρ γ w‖ * M (γ • p) =
                max C 0 * (M (γ • p) * ‖I.G.ρ γ w‖) / M p := by
              field_simp
            rw [e1, le_div_iff₀ hMpos]
            exact hb'
        · have h0 : devLen e (Dl.qc (γ • p)) = 0 := by
            rw [devLen, indicator_of_notMem
              (fun h : Dl.qc (γ • p) ∈ I.G.completeC ×ˢ univ => hqc h.1)]
          simp only [hLpdef, h0, zero_div, ite_self]
          exact hR
      obtain ⟨w₁, hw₁, hj⟩ := hcore p hpG.1 hpre
      set t : ℝ := max 1 (2 * M p) with htdef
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
      have hℓle : (if p ∈ mainSetQ GD D η e hcq S j i then
          lenU j (devLen e (Dl.qc (qf GD j i p))) * (M p / M (qf GD j i p)) else E) ≤
            t * lenJ j (Lp q) := by
        split_ifs with hmain
        · obtain ⟨⟨⟨-, -⟩, h2⟩, h3⟩ := hmain
          change M (qf GD j i p) ≠ 0 at h2
          change devLen e (Dl.qc (qf GD j i p)) ≠ 0 at h3
          rw [hqq] at h2 h3 ⊢
          have hN : 0 < devLen e (Dl.qc q) :=
            lt_of_le_of_ne (devLen_nonneg e _) (Ne.symm h3)
          have hqpos : 0 < M q := lt_of_le_of_ne (BoxQ.MQmes_nonneg D η e hcq _) (Ne.symm h2)
          have hLq : Lp q = devLen e (Dl.qc q) / M q := by simp [hLpdef, h2]
          have hU := lenU_le j hN
          have hk : 2 * M p ≤ t := le_max_right _ _
          calc lenU j (devLen e (Dl.qc q)) * (M p / M q)
              ≤ 2 * (Real.exp (-(j : ℝ)) * devLen e (Dl.qc q)) * (M p / M q) := by
                gcongr
            _ = (2 * M p) * (Real.exp (-(j : ℝ)) * Lp q) := by
                rw [hLq]; field_simp
            _ ≤ t * lenJ j (Lp q) := by
                refine mul_le_mul hk hlenJ1 (by positivity) (by linarith)
        · calc E ≤ lenJ j (Lp q) := hlenJ2
            _ ≤ t * lenJ j (Lp q) := le_mul_of_one_le_left hlenJ0 ht1
      have hℓ0 : 0 ≤ (if p ∈ mainSetQ GD D η e hcq S j i then
          lenU j (devLen e (Dl.qc (qf GD j i p))) * (M p / M (qf GD j i p)) else E) := by
        split_ifs
        · exact mul_nonneg (lenU_pos j (devLen_nonneg e _)).le
            (div_nonneg (BoxQ.MQmes_nonneg D η e hcq _) (BoxQ.MQmes_nonneg D η e hcq _))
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
      have hnm : p ∉ mainSetQ GD D η e hcq S j i := fun h =>
        hP ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩
      simp only [hnm, ↓reduceIte]
      have hR : 0 ≤ Real.exp (-(2 * (j : ℝ))) * I.G.harmQ (SL2.aSL (-(j : ℝ)) • p) w :=
        mul_nonneg (Real.exp_pos _).le (I.G.harmQ_nonneg _ _)
      nlinarith [hj j]

/-! ## 5. The per-unit transport almost everywhere, and Lemma 7.16 for the coset line -/

/-- **The deck data of the coset line at one deck map** (per `γ`, at complete `p`, `γ p`): a unit
`λ ≠ 0` with `FrameDeckQ` (the subspaces `W` and `W + ℝ mix` are carried by `ρ_γ`, the line with
the factor `λ`), and the leaf relation `θc(γp) = r · Lc_* θc p` for a change of coordinates `Lc`
tied to `ρ_γ` (`CoordTie`). -/
def DeckDataQ (D : CDQ.CoordDataQ Dl dq') (η : Measure (unitAreaLocus A)) (p : I.G.Mt)
    (γ : I.G.Γ) : Prop :=
  ∃ lam : ℝ, lam ≠ 0 ∧ FrameDeckQ D p γ lam ∧
    ∃ (r : ℝ≥0∞) (Lc : (Ew dw × Tq dq) ≃ₗ[ℝ] (Ew dw × Tq dq)), CoordTie Dl p γ Lc ∧
      Dl.θc η (γ • p) = r • (Dl.θc η p).map Lc

/-- **A measurable conull set of centres with the per-unit transport for the shortest
representative `shortDirQ WF e` of the coset direction**, from almost sure data: for each deck
map `γ` (countably many), at almost every complete centre `p` with `γ p` complete, `DeckDataQ`
(`hfd`); the mixed case with the link (`hcase`, E/D), good centres (`hgood`, E), the frames of `W`
(`hW`, D: `WFeq`), nonzero leaves (`ae_θc_ne_zero`, proved).  Statements at `γ p` come from
almost sure statements by `ae_deck_of_ae`.

Classification of `hfd`: `FrameDeckQ` is the deck equivariance of the subspaces `W` and
`W + ℝ(e + ι_Q lq)` (tex 2470–2471, 2593–2596, 2623; linear algebra); (G/D) `CoordTie` and the leaf
relation are "equivariance of the coordinates and of the disintegrations" (tex 2621–2623,
2700–2702): the leaves at `γ p` are the images under `ρ_γ`, read in the coordinates (7.3), of the
leaves at `p`. Nothing is assumed about how the chosen coset direction `e` behaves under deck maps.
-/
theorem exists_unitSetQ (D : CDQ.CoordDataQ Dl dq') (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (I7 : Sec7Inputs I.G)
    (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (hcq' : AEMeasurable (BoxQ.cq Dl (shortDirQ WF e)) (I.G.lift η))
    (hcase : I.CaseAt (· ∈ CosetSec.ScalSetQ D e η) η)
    (hgood : ∀ᵐ p ∂(I.G.lift η), Dl.Good η p) (hW : ∀ᵐ p ∂(I.G.lift η), WFeq Dl WF p)
    (hfd : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      I.G.comp (γ • p) ∈ I.G.completeC → DeckDataQ D η p γ) :
    ∃ S : Set I.G.Mt, MeasurableSet S ∧ I.G.lift η Sᶜ = 0 ∧
      ∀ p ∈ S, UnitTransportQ D η (shortDirQ WF e) hcq' p := by
  set P : I.G.Mt → Prop := fun p =>
    BoxQ.MQmes D η (shortDirQ WF e) hcq' p = BoxQ.MQ D η (shortDirQ WF e) p ∧
      (I.G.comp p ∈ I.G.completeC → p ∈ CosetSec.ScalSetQ D e η) ∧ Dl.θc η p ≠ 0 ∧
      Dl.Good η p ∧ WFeq Dl WF p with hPdef
  have hP : ∀ᵐ p ∂(I.G.lift η), P p := by
    filter_upwards [BoxQ.ae_MQmes_eq D η _ hcq', hcase, Dl.ae_θc_ne_zero η I7, hgood, hW]
      with p h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  set G : I.G.Mt → Prop := fun p => P p ∧ ∀ γ : I.G.Γ, P (γ • p) ∧
    (I.G.comp p ∈ I.G.completeC → I.G.comp (γ • p) ∈ I.G.completeC → DeckDataQ D η p γ)
    with hGdef
  have hG : ∀ᵐ p ∂(I.G.lift η), G p := by
    have hall : ∀ᵐ p ∂(I.G.lift η), ∀ γ : I.G.Γ, P (γ • p) ∧
        (I.G.comp p ∈ I.G.completeC → I.G.comp (γ • p) ∈ I.G.completeC →
          DeckDataQ D η p γ) := by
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
  obtain ⟨⟨hMp, hscp, h0p, -, hWp⟩, hγ⟩ := hGp
  obtain ⟨hline, hlk⟩ := hscp hpc
  refine ⟨hMp, I.G.secι (I.G.comp p) (shortDirQ WF e (Dl.qc p)), I.G.Ωf_secι_dev hpc _,
    (I.G.V.dV : ℝ) + 1, fun γ hqc => ?_⟩
  obtain ⟨⟨hMq, hscq, h0q, hGq, hWq⟩, hfdγ⟩ := hγ γ
  obtain ⟨lam, hlam, hfr, r, Lc, hT, hθ⟩ := hfdγ hpc hqc
  have hlp := hlk hpc
  have hlq := (hscq hqc).2 hqc
  have hFp : Dl.Full p := (hWp hpc).1
  have eP : BoxQ.MQ D η (shortDirQ WF e) p = BoxQ.MQ D η e p := by
    simp only [BoxQ.MQ, cq_shortDirQ Dl WF e hWp.toWFin]
  have eQ : BoxQ.MQ D η (shortDirQ WF e) (γ • p) = BoxQ.MQ D η e (γ • p) := by
    simp only [BoxQ.MQ, cq_shortDirQ Dl WF e hWq.toWFin]
  refine ⟨hMq, ?_, ?_⟩
  · rw [eP, eQ]
    exact MQ_eq_zero_iff_of_deck D η e hlam hFp hlp hlq hfr hT hθ hline h0p hGq h0q
  · rw [eP, eQ, devLen_eq _ (c := Dl.qc (γ • p)) hqc]
    exact perUnit_boundQ D η WF e hlam hpc hqc hWp hWq hlp hlq hfr hT hθ hline h0p hGq h0q

/-- **Lemma 7.16, second half, for the line of the larger coset (mixed case), without any deck
relation of the coset direction** (tex 2634–2657; "The proof applies to a mixed line as well",
tex 2609; §10.1, tex 4117–4119): the conclusion is literally `CosetSec.Lemma716Q`.  Chain:
`exists_unitSetQ` → `boxQU` (for `shortDirQ WF e`) → `BoxInputsQU.ae_MQmes_eq_zero` →
`ShortDirBoxes.lemma716Q_of_shortDirQ`.

Hypotheses: `GD` (G); `hWF`, `he`, `hcq` (D: measurability); `I7` (G); `η` a probability (D: a
label); `hcase` (Corollary 7.15, mixed alternative, with the line selection and `LinkQ`, tex
4103–4115); `hcompl` (Lemma 7.2 a.s.); `φ`, `htight` (tightness, `ae_label_subseq_tight`); `hy`
((5.4)); `hgoodx` (good locus); `hgood` (good centres of `Dl` a.e.); `hW` (D: `WFeq`, "All these
parallel spaces are fixed on the component", tex 2470–2471); `hfd` (G/E/D: `DeckDataQ`, see
`exists_unitSetQ`). No relation of the chosen coset direction under the deck maps is asked. -/
theorem lemma716Q_perUnit (D : CDQ.CoordDataQ Dl dq') {η : Measure (unitAreaLocus A)}
    [IsProbabilityMeasure η] (GD : GeomData I)
    {WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ} (hWF : Measurable WF)
    {e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ} (he : Measurable e)
    (hcq : AEMeasurable (BoxQ.cq Dl e) (I.G.lift η)) (I7 : Sec7Inputs I.G)
    (hcase : I.CaseAt (· ∈ CosetSec.ScalSetQ D e η) η)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (unitAreaLocus A), IsCompact K ∧
      ∀ k, η {x | SL2.aSL (-((φ k : ℕ) : ℝ)) • x ∉ K} ≤ ε)
    (hy : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.YperpEventually p)
    (hgoodx : ∀ᵐ x ∂η, x ∈ I.G.good) (hgood : ∀ᵐ p ∂(I.G.lift η), Dl.Good η p)
    (hW : ∀ᵐ p ∂(I.G.lift η), WFeq Dl WF p)
    (hfd : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      I.G.comp (γ • p) ∈ I.G.completeC → DeckDataQ D η p γ) :
    CosetSec.Lemma716Q Dl η e := by
  have hWin : ∀ᵐ p ∂(I.G.lift η), WFin Dl WF p := hW.mono fun p hp => hp.toWFin
  have hcq' : AEMeasurable (BoxQ.cq Dl (shortDirQ WF e)) (I.G.lift η) :=
    hcq.congr (hWin.mono fun p hp => (cq_shortDirQ Dl WF e hp).symm)
  obtain ⟨S, hSm, hS0, hUT⟩ := exists_unitSetQ D η I7 WF e hcq' hcase hgood hW hfd
  have hcase' := caseAt_scalSetQ_shortDirQ D WF hcase hWin
  have h0 := (boxQU GD D η (shortDirQ WF e) (measurable_shortDirQ GD hWF he) hcq' S hSm hUT
    hS0 hgoodx hcompl).ae_MQmes_eq_zero I7 hcase' hcompl φ hφ htight hy hgoodx hgood
  exact lemma716Q_of_shortDirQ D η I7 hcase hgood hWin hcq' h0

/-! ## 6. The coordinate form of the leaf relation from the deck equivariance of the leaves -/

/-- **The leaf relation in the coordinates (7.3) from "deck maps carry leaves to leaves"**
(item (3); measure algebra and linear algebra): if the chosen larger-coset leaf of the coset of
`γ p` is a multiple of the image under `γ` of the chosen leaf of the coset of `p` (`hL`, G/D: "Use
one version on each fiber and take the common conull set for the countably many deck maps", tex
2700–2702, with the deck invariance of the counting lift), and `ρ_γ` is read in the coordinates
(7.3) by `Lc` (`hT`, `CoordTie`: "equivariance of the coordinates", tex 2623), then
`θc(γp) = r · Lc_* θc p`.  The deck action on developed rows is `ρ_γ` (`dev_deck`, part of the
cover); the displacements inside a larger coset lie in `W⁺` (fiber property of the
disintegration and constancy of the frame on components). -/
theorem θc_deck_of_leaves (Dl : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (I7 : Sec7Inputs I.G) {p : I.G.Mt} {γ : I.G.Γ} {r : ℝ≥0∞}
    {Lc : (Ew dw × Tq dq) ≃ₗ[ℝ] (Ew dw × Tq dq)} (hFp : Dl.Full p) (hFq : Dl.Full (γ • p))
    (hT : CoordTie Dl p γ Lc)
    (hL : (Dl.dis η).2 (Dl.qc (γ • p)) = r • ((Dl.dis η).2 (Dl.qc p)).map (γ • ·)) :
    Dl.θc η (γ • p) = r • (Dl.θc η p).map Lc := by
  have := CoordData.measurableEq_index I7
  have hdis := Dl.dis_spec η I7
  have hLm : Measurable Lc :=
    (LinearMap.continuous_of_finiteDimensional Lc.toLinearMap).measurable
  have hFm : ∀ x : I.G.Mt, Measurable fun p' => Dl.F (x, p') := fun x =>
    Dl.measurable_F.comp (measurable_const.prodMk measurable_id)
  have hγm : Measurable fun p' : I.G.Mt => γ • p' := (I.G.deck_cont γ).measurable
  unfold CoordData.θc
  rw [hL, Measure.map_smul _ (hFm _).aemeasurable, Measure.map_map (hFm _) hγm,
    Measure.map_map hLm (hFm _)]
  congr 1
  refine Measure.map_congr ?_
  have hnull : (Dl.dis η).2 (Dl.qc p) {p' | Dl.qc p' ≠ Dl.qc p} = 0 :=
    measure_mono_null (fun q hq => by simpa using hq) (hdis.fiber (Dl.qc p) {Dl.qc p}ᶜ
      (measurableSet_singleton _).compl (by simp))
  have hcarr : ∀ᵐ p' ∂((Dl.dis η).2 (Dl.qc p)), Dl.qc p' = Dl.qc p := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with p' hp'
    by_contra h
    exact hp' h
  filter_upwards [hcarr] with p' hp'
  have hc : I.G.comp p' = I.G.comp p := congrArg Prod.fst hp'
  have hm : Dl.Mm p *ᵥ ((I.G.dev p').1 - (I.G.dev p).1) = 0 := by
    have h2 : Dl.Mm p' *ᵥ (I.G.dev p').1 = Dl.Mm p *ᵥ (I.G.dev p).1 := congrArg Prod.snd hp'
    rw [Mm_eq_of_comp Dl hc] at h2
    rw [Matrix.mulVec_sub, h2, sub_self]
  set c := Dl.Lm p *ᵥ ((I.G.dev p').1 - (I.G.dev p).1) with hcdef
  have hZ : (I.G.dev p').1 - (I.G.dev p).1 = Dl.Z p *ᵥ c := Dl.eq_Z_of_Mm hm
  set c' := convInv dw dq (Lc (convL dw dq c)) with hc'
  have hTc := hT c c' (convL_convInv _)
  simp only [Function.comp_apply, CoordData.F]
  rw [I.G.dev_deck, I.G.dev_deck, ← map_sub, hZ, hTc, Dl.Lm_Z_mulVec hFq, hc', convL_convInv,
    Dl.Lm_Z_mulVec hFp]

/-! ## 7. The coset direction chosen as the section representative of `v̂ + z₀` -/

/-- **The section representative of the new direction `v̂ + z₀` of a larger coset** (tex
4113–4115: "Denote by `v̂` the vector in the last quotient which together with `z_0` belongs to
this line.  Thus the new direction is `v̂ + z_0`"): `ι_b⁻¹ (e_b + ι_Q lq(b, a))`, with `e_b` read
at the section origin `Φ_b 0` of the component. -/
noncomputable def emixOf (D : CDQ.CoordDataQ Dl dq') (c : I.G.Cmp × (Fin I.G.V.dV → ℝ)) :
    Fin (I.G.V.dV - 1) → ℝ :=
  secInv I c.1 *ᵥ (Dl.e (I.G.Φ c.1 0) + Dl.ιQ *ᵥ D.lq c)

lemma measurable_emixOf (GD : GeomData I) (D : CDQ.CoordDataQ Dl dq') :
    Measurable (emixOf D) := by
  have h1 : Measurable fun c : I.G.Cmp × (Fin I.G.V.dV → ℝ) => Dl.e (I.G.Φ c.1 0) :=
    Dl.measurable_e.comp (GD.jointΦ.comp (measurable_fst.prodMk measurable_const))
  have h2 : Measurable fun c : I.G.Cmp × (Fin I.G.V.dV → ℝ) => Dl.ιQ *ᵥ D.lq c :=
    CoordData.measurable_mulVec_gen measurable_const D.measurable_lq
  exact CoordData.measurable_mulVec_gen ((measurable_secInv GD).comp measurable_fst) (h1.add h2)

/-- the developed section representative is the mixed vector (at a complete centre with
`W⁺ ⊂ y^⊥`) -/
lemma secι_emixOf (D : CDQ.CoordDataQ Dl dq') {p : I.G.Mt} (hpc : I.G.comp p ∈ I.G.completeC)
    (hperp : ∀ c, I.G.V.Ωf (Dl.Z p *ᵥ c) (I.G.dev p).2 = 0) :
    I.G.secι (I.G.comp p) (emixOf D (Dl.qc p)) = mixQ D p := by
  have he : Dl.e (I.G.Φ (I.G.comp p) 0) = Dl.e p :=
    Dl.const_e _ _ (I.G.comp_Φ _ hpc 0)
  have hv : I.G.V.Ωf (mixQ D p) (I.G.secY (I.G.comp p)) = 0 := by
    rw [I.G.secY_comp hpc, mixQ_eq_Z]; exact hperp _
  have h := secMat_secInv hpc hv
  rw [secMat_mulVec hpc] at h
  simp only [emixOf, CoordData.qc, he]
  exact h

/-- **`LinkQ` holds by construction for `emixOf`**: at a complete centre with `W⁺ ⊂ y^⊥` ("every
direction of `W⁺` is a first-row move", tex 2457–2499),
`ι_b emixOf(qc p) = 0 + 1 · (e + ι_Q lq(qc p))`. -/
theorem linkQ_emixOf (D : CDQ.CoordDataQ Dl dq') {p : I.G.Mt}
    (hpc : I.G.comp p ∈ I.G.completeC)
    (hperp : ∀ c, I.G.V.Ωf (Dl.Z p *ᵥ c) (I.G.dev p).2 = 0) :
    CosetSec.LinkQ D (emixOf D) p := by
  refine ⟨0, 1, one_ne_zero, ?_⟩
  rw [secι_emixOf D hpc hperp, one_smul]
  have h0 : (CoordData.cW (dq := dq) (0 : Ew dw) : IZ dw dq → ℝ) = 0 := by
    funext j; rcases j with i | i <;> simp [CoordData.cW]
  rw [h0, Matrix.mulVec_zero, zero_add]

/-- the scalar coordinate of `emixOf` is `1` at full complete centres with `W⁺ ⊂ y^⊥` -/
lemma cq_emixOf (D : CDQ.CoordDataQ Dl dq') {p : I.G.Mt} (hpc : I.G.comp p ∈ I.G.completeC)
    (hF : Dl.Full p) (hperp : ∀ c, I.G.V.Ωf (Dl.Z p *ᵥ c) (I.G.dev p).2 = 0) :
    BoxQ.cq Dl (emixOf D) p = 1 := by
  simp only [BoxQ.cq, BoxQ.ceQ, secι_emixOf D hpc hperp, mixQ_eq_Z, Dl.Lm_Z_mulVec hF]
  rfl

end MixedCoset
end Thm18
end RationalBilliards
