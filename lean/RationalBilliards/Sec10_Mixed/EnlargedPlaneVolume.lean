/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.MixedVectorUnit
import RationalBilliards.Sec12_Closing.ClosingArgument

/-!
# The section volume along the enlarged plane `D̃`

Tex 4102–4124: the deck relation of the centred measures with its unit (`zetaU_deck_unit`), the
deck data of the mixed line at almost every point (`ae_deckDataQ`), and `W_ℓ ⊂ W⁺` for the paper's
data (`ae_inWp_posQ`, tex 2457–2476); with Lemma 7.14 this gives section volume along `D̃` at fixed
`y` and fixed larger coset.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Thm18
namespace Sat9Leaves

open Dynamics Moduli StratumInputs ShortDirBoxes MixedCoset GeomCoords Units2 Centered LabelMeas
  Top35

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  {dw dq dq' : ℕ}

/-- **The deck relation of the centred measures with the explicit unit** (pointwise form of
`CoordData.ae_sameUnits_deck`; Lemma 7.11: "Dividing out free volume contributes only a scalar"):
at a retained centre `p` (`GsetU`), if the leaf at `γ p` is `r` times the image of the leaf at `p`
under `(w, (t, q)) ↦ (N₁ w + N₂ (t, q), (c t, q))`, then `zetaU (γ p) = a · (dilS c)_* zetaU p`
with `0 < a < ∞`.  Hypotheses: `hpG` (D: retained), `hθ`. -/
theorem zetaU_deck_unit (Dl : I.CoordData dw dq) (η : Measure (unitAreaLocus A)) {p : I.G.Mt}
    {γ : I.G.Γ} (hpG : p ∈ Dl.GsetU η) {r : ℝ≥0∞} {N₁ : Ew dw ≃ₗ[ℝ] Ew dw}
    {N₂ : Tq dq →ₗ[ℝ] Ew dw} {c : ℝ} (hr0 : r ≠ 0) (hrt : r ≠ ∞)
    (hθ : Dl.θc η (γ • p) = r • (Dl.θc η p).map (fun z => (N₁ z.1 + N₂ z.2, dilS c z.2))) :
    ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ∞ ∧ Dl.zetaU η (γ • p) = a • (Dl.zetaU η p).map (dilS c) := by
  have hγ : γ • p ∈ Dl.GsetU η := (Dl.mem_GsetU_deck_iff η γ p).2 hpG
  rw [Dl.zetaU_of_mem η hpG, Dl.zetaU_of_mem η hγ, CoordData.ζ₀, CoordData.ζ₀, hθ]
  have hG := Dl.GoodU_one η hpG
  have hinv : ∀ a : Ew dw, (Dl.θc η p).map (fun z : Ew dw × Tq dq => (z.1 + a, z.2)) =
      Dl.θc η p := fun a => by
    have e : (fun z : Ew dw × Tq dq => (z.1 + a, z.2)) = (· + (a, 0)) :=
      funext fun z => Prod.ext rfl (add_zero _).symm
    rw [e]; exact Dl.flat_all η hG a
  have hfin' : ∀ k : ℕ, Dl.θc η p (Metric.closedBall (0 : Ew dw) k ×ˢ
      Metric.closedBall (0 : Tq dq) k) ≠ ∞ := fun k => by
    rw [closedBall_prod_same, Prod.mk_zero_zero]; exact (hG.2.1 k).ne
  have hN₂ : Measurable (N₂ : Tq dq → Ew dw) := N₂.continuous_of_finiteDimensional.measurable
  have hq := quotMeas_map_skew (volume : Measure (Ew dw)) (Dl.θc η p) hinv hfin' N₁ hN₂
    (measurable_dilS c)
  have hsm : quotMeas (volume : Measure (Ew dw)) (r • (Dl.θc η p).map
      (fun z => (N₁ z.1 + N₂ z.2, dilS c z.2))) = r • quotMeas (volume : Measure (Ew dw))
      ((Dl.θc η p).map (fun z => (N₁ z.1 + N₂ z.2, dilS c z.2))) := by
    rw [quotMeas, withDensity_smul_measure, Measure.map_smul _ measurable_snd.aemeasurable,
      ← quotMeas]
  rw [hsm, hq]
  set q0 := quotMeas (volume : Measure (Ew dw)) (Dl.θc η p) with hq0
  set k : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (N₁ : Ew dw →ₗ[ℝ] Ew dw))⁻¹| with hk
  have hdet : LinearMap.det (N₁ : Ew dw →ₗ[ℝ] Ew dw) ≠ 0 := (LinearEquiv.isUnit_det' N₁).ne_zero
  have hk0 : k ≠ 0 := by
    rw [hk, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.2 (inv_ne_zero hdet)
  have hkt : k ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨a, ha0, hat, ha⟩ := normalize_eq q0
  obtain ⟨a', ha0', hat', ha'⟩ := normalize_eq (r • (k • q0.map (dilS c)))
  refine ⟨a' * r * k * a⁻¹, ?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha0' hr0) hk0) (ENNReal.inv_ne_zero.2 hat)
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hat' hrt) hkt)
      (ENNReal.inv_ne_top.2 ha0)
  · rw [ha', ha, Measure.map_smul _ (measurable_dilS c).aemeasurable, smul_smul, smul_smul,
      smul_smul]
    congr 1
    rw [mul_assoc (a' * r * k), ENNReal.inv_mul_cancel ha0 hat, mul_one, mul_assoc]

/-- **The mixed line in another unit** (linear algebra; "translation of a measure does not
change its translation group", tex 2595, and the change of the scalar unit fixes `Q`): if
`ζq = a · (dilS c)_* ζp` and the identity components of the ray stabilizers are
`ℝ(1, l)` and `ℝ(1, l')`, then `l = c • l'`. -/
theorem lq_deck {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q] {ζp ζq : Measure (ℝ × Q)} {c : ℝ} (hc : c ≠ 0)
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ∞) (h : ζq = a • ζp.map (dilS c)) {l l' : Q}
    (hp : lineal (rayStab (ℝ × Q) ζp) = Submodule.span ℝ {((1 : ℝ), l)})
    (hq : lineal (rayStab (ℝ × Q) ζq) = Submodule.span ℝ {((1 : ℝ), l')}) :
    l = c • l' := by
  have hmem : ((1 : ℝ), l') ∈ lineal (rayStab (ℝ × Q) ζq) := by
    rw [hq]; exact Submodule.mem_span_singleton_self _
  rw [SameUnits.lineal_eq hc ha0 hat h, Submodule.mem_comap, hp, dilS_apply,
    Submodule.mem_span_singleton] at hmem
  obtain ⟨s, hs⟩ := hmem
  have h1 := congrArg Prod.fst hs
  have h2 := congrArg Prod.snd hs
  simp only [Prod.smul_mk, smul_eq_mul, mul_one] at h1 h2
  rw [h1] at h2
  rw [← h2, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- **`FrameDeckQ` from `FrameDeck` and the deck relation of the line** (linear algebra): the
deck matrix fixes `Q ⊂ K` pointwise (`ρ_K`; "The kernel `K` is fixed in the labelled frames",
tex 782), so `ρ_γ (e_p + ι_Q l_p) − λ (e_{γp} + ι_Q l_{γp}) = ρ_γ e_p − λ e_{γp} ∈ W(γp)` when
`l_p = λ l_{γp}`.  Hypotheses: `hfd` (G/D: `FrameDeck`, proved for the paper's data), `hQK` (D:
Definition 7.4, `Q ⊂ K`), `hl` (from `lq_deck`). -/
theorem frameDeckQ_of_frameDeck {Dl : I.CoordData dw dq} (D : CDQ.CoordDataQ Dl dq')
    {p : I.G.Mt} {γ : I.G.Γ} {lam : ℝ} (hfd : FrameDeck Dl p γ lam)
    (hQK : ∀ q, Dl.ιQ *ᵥ q ∈ I.G.V.K) (hl : D.lq (Dl.qc p) = lam • D.lq (Dl.qc (γ • p))) :
    FrameDeckQ D p γ lam := by
  refine ⟨hfd.1, ?_⟩
  have e : I.G.ρ γ (mixQ D p) - lam • mixQ D (γ • p) =
      I.G.ρ γ (Dl.e p) - lam • Dl.e (γ • p) := by
    rw [mixQ, mixQ, map_add, I.G.ρ_K γ _ (hQK _), hl, Matrix.mulVec_smul, smul_add]
    abel
  rw [e]
  exact hfd.2

/-- **The line of the larger coset at a centre** (the first half of `CosetSec.ScalSetQ`):
the identity component of `J_p` is `ℝ(1, lq(qc p))` (Corollary 7.15 with the line selection,
tex 2614–2626, 4111–4116). -/
def LineAt {Dl : I.CoordData dw dq} (D : CDQ.CoordDataQ Dl dq') (η : Measure (unitAreaLocus A))
    (p : I.G.Mt) : Prop :=
  lineal (rayStab (Tq dq) (Dl.zetaU η p)) = Submodule.span ℝ {((1 : ℝ), D.lq (Dl.qc p))}

/-- **The deck data of the coset line almost everywhere** (`MixedCoset.DeckDataQ`; "the proof
follows from Lemma 7.14 together with equivariance of the coordinates and of the disintegrations",
tex 2623; "Use one version on each fiber and take the common conull set for the countably many deck
maps", tex 2700–2702). Hypotheses: `I7`, `GD`, `hdeck` (G); `hQK` (D: `Q ⊂ K`); `hcompl` (Lemma 7.2
a.s.); `hfull` (D: (7.3) direct); `hfd`; `hgood` (good centres); `hline` (Corollary 7.15 with the
line selection). The unit of the mixed vector is not assumed: it is the unit `λ` of `FrameDeck`, by
`lq_deck`. -/
theorem ae_deckDataQ (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) {Dl : I.CoordData dw dq} (D : CDQ.CoordDataQ Dl dq')
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η] (hQK : ∀ q, Dl.ιQ *ᵥ q ∈ I.G.V.K)
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hfull : ∀ᵐ p ∂(I.G.lift η), Dl.Full p)
    (hfd : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ lam : ℝ, lam ≠ 0 ∧ FrameDeck Dl p γ lam)
    (hgood : ∀ᵐ p ∂(I.G.lift η), Dl.Good η p) (hline : I.CaseAt (LineAt D η) η)
    (γ : I.G.Γ) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      I.G.comp (γ • p) ∈ I.G.completeC → DeckDataQ D η p γ := by
  have hfdq : ∀ᵐ p ∂(I.G.lift η), ∃ lam : ℝ, lam ≠ 0 ∧ FrameDeck Dl (γ • p) γ⁻¹ lam :=
    I.ae_deck_of_ae η γ (hfd γ⁻¹)
  have hg : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC ∧
      I.G.comp (γ • p) ∈ I.G.completeC ∧ Dl.Full p ∧ Dl.Full (γ • p) ∧ PlusInc Dl p γ ∧
      PlusInc Dl (γ • p) γ⁻¹ := by
    filter_upwards [hcompl, I.ae_deck_of_ae η γ hcompl, hfull, I.ae_deck_of_ae η γ hfull,
      hfd γ, hfdq] with p h1 h2 h3 h4 ⟨_, _, h5⟩ ⟨_, _, h6⟩
    exact ⟨h1, h2, h3, h4, plusInc_of_frameDeck Dl h5 hQK, plusInc_of_frameDeck Dl h6 hQK⟩
  filter_upwards [ae_leaf_deck I7 GD hdeck Dl η γ hg, hfull, I.ae_deck_of_ae η γ hfull, hfd γ,
    Dl.ae_mem_GsetU η hgood, hline, I.ae_deck_of_ae η γ hline]
    with p ⟨r, hr0, hrt, hL⟩ hFp hFq ⟨lam, hlam, hfr⟩ hpG hlp hlq hpc hqc
  have hinc := plusInc_of_frameDeck Dl hfr hQK
  have hT := coordTie_leafMap Dl hFp hFq hinc
  have hθ := θc_deck_of_leaves Dl η I7 hFp hFq hT hL
  obtain ⟨N₁, N₂, hN⟩ := block_of_snd (leafMap Dl hFp hFq hinc) lam
    (leafMap_snd Dl hfr hQK hFp hFq)
  have hθ' : Dl.θc η (γ • p) =
      r • (Dl.θc η p).map (fun z => (N₁ z.1 + N₂ z.2, dilS lam z.2)) := by
    rw [hθ]
    congr 2
    funext z
    exact hN z
  obtain ⟨a, ha0, hat, hz⟩ := zetaU_deck_unit Dl η hpG hr0 hrt hθ'
  have hl := lq_deck hlam ha0 hat hz (hlp hpc) (hlq hqc)
  exact ⟨lam, hlam, frameDeckQ_of_frameDeck D hfr hQK hl, r, leafMap Dl hFp hFq hinc, hT, hθ⟩

open CaseQFree in
/-- **`W_ℓ ⊂ W⁺` for the paper's positive data** (D, (7.3), tex 2457–2476) -/
theorem ae_inWp_posQ (I7 : Sec7Inputs I.G) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {s ℓ : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {D : I.CoordData (s + ℓ) (I.G.V.r - s)} (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η D) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      CosetSec.InWp D (fun c => I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η c.1) p := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hp ▸ hx.1)
  filter_upwards [CanonPlanes.ae_gWpos_eq_comap FI Fl Kc Γm Γp I7 hR hgap η hRd hℓ.le,
    CanonPlanes.ae_frame_posQ FI Fl Kc Γm Γp hℓ hs hD hbase, hbase] with p h1 h2 hb hc v hv
  have hv' : v ∈ I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η (I.G.comp p) := hv
  rw [h1 hc, Submodule.mem_comap] at hv'
  have hle : I.relStab η ⊔ LinearMap.range (I.relPl FI Fl ℓ p).mulVecLin ≤
      LinearMap.range (D.Z p).mulVecLin := by
    rw [h2.2.2, CanonPlanes.range_WplusF]
    exact sup_le_sup (I.relStab_le_K η) (I.range_relPl_le FI Fl hb.2.1 hℓ)
  obtain ⟨c, hcv⟩ := hle hv'
  rw [← hcv]
  exact D.Mm_Z_mulVec h2.1 c

end Sat9Leaves
end Thm18
end RationalBilliards
