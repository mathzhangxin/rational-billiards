/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.EarlierLabels
import RationalBilliards.Sec10_Mixed.MeasurableLine
import RationalBilliards.Sec08_Matching.StageAtlas
import RationalBilliards.Sec07_Leaves.StageDataMeasurable

/-!
# The section volume along the enlarged planes at every visit

"By Lemma 7.14 there is section volume in `D̃` at fixed `y` and fixed enlarged coset" (tex
4122–4124). The experiment reads it at the label of the earlier point `a_{-j} ω` (tex 4279,
4408–4416): `SecVolE` is the statement for all visits, `secVolE_stage` its proof at a stage of the
mixed case.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Sat10Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Centered Units2 CaseQFree MixedCoset
  ShortDirBoxes CaseParam Sat8Rel Thm18.BoxFlow

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- **Section volume along the enlarged plane for a line of the translation group** (Lemmas 7.14,
7.16; tex 4102–4124), at one label: The section hypothesis at the slope of the line, for any
enlarged data `D` over `Dl` with `LineAt D η`. The label need not be ergodic. -/
theorem secAtQ_of_lineAt (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) {dq' : ℕ} {Dl : I.CoordData dw dq}
    (D : CDQ.CoordDataQ Dl dq') (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hline : I.CaseAt (Sat9Leaves.LineAt D η) η)
    (hQK : ∀ q, Dl.ιQ *ᵥ q ∈ I.G.V.K)
    (hF : ∀ᵐ p ∂(I.G.lift η), Top34.FrameFacts Dl p)
    (hfd : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ lam : ℝ, lam ≠ 0 ∧ FrameDeck Dl p γ lam)
    (hWf : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      CosetSec.InWp Dl (fun c => Wf c.1) p)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (unitAreaLocus A), IsCompact K ∧
      ∀ k, η {x | SL2.aSL (-((φ k : ℕ) : ℝ)) • x ∉ K} ≤ ε)
    (hy : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.YperpEventually p)
    (hgoodx : ∀ᵐ x ∂η, x ∈ I.G.good) (hgood : ∀ᵐ p ∂(I.G.lift η), Dl.Good η p)
    (hsec : I.SecAt Wf η) :
    CosetSec.SecAtQ Dl (CosetSec.Wsup Wf (emixOf D)) η := by
  have hcl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC := I.ae_lift_of_ae η hcompl
  have hF' : ∀ᵐ p ∂(I.G.lift η), Dl.Full p ∧
      ∀ c, I.G.V.Ωf (Dl.Z p *ᵥ c) (I.G.dev p).2 = 0 := by
    filter_upwards [hF, hcl] with p h1 h2 using h1 h2
  have hfull : ∀ᵐ p ∂(I.G.lift η), Dl.Full p := hF'.mono fun p h => h.1
  have hcq : AEMeasurable (BoxQ.cq Dl (emixOf D)) (I.G.lift η) := by
    refine aemeasurable_const (b := (1 : ℝ)).congr ?_
    filter_upwards [hcl, hF'] with p hpc hp
    exact (cq_emixOf D hpc hp.1 hp.2).symm
  have hcase : I.CaseAt (· ∈ CosetSec.ScalSetQ D (emixOf D) η) η := by
    unfold StratumInputs.CaseAt at hline ⊢
    filter_upwards [hline, hF'] with p h1 h2 hpc
    exact ⟨h1 hpc, fun hc' => linkQ_emixOf D hc' h2.2⟩
  have hL : CosetSec.Lemma716Q Dl η (emixOf D) :=
    lemma716Q_perUnit D GD (Top34.measurable_frameW GD Dl) (measurable_emixOf GD D) hcq I7 hcase
      hcompl φ hφ htight hy hgoodx hgood
      (hF.mono fun p hp hc => (Top34.dirOf_spec Dl hc hp).2.2 hc)
      (Sat9Leaves.ae_deckDataQ I7 GD hdeck D η hQK hcl hfull hfd hgood hline)
  exact CosetSec.secAtQ_of_step I7 η Dl Wf (emixOf D) _
    (CosetSec.cosetDataQ_of_716 D I7 η (emixOf D) hL) hsec hcase hWf

/-- **The same for the paper's positive data with the jointly measurable line** (tex 4102–4124),
without ergodicity -/
theorem secAtQ_lineJ_posQ (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) {s ℓ : ℕ}
    (hℓ : ℓ < (I.G.V.N - 2) / 2)
    (Pc : PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hs : Module.finrank ℝ (I.relStab η) = s)
    (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η (Pc.D η))
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (unitAreaLocus A), IsCompact K ∧
      ∀ k, η {x | SL2.aSL (-((φ k : ℕ) : ℝ)) • x ∉ K} ≤ ε)
    (hy : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.YperpEventually p)
    (hgoodx : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hmix : I.CaseAt (I.MixC ((Pc.D η).zetaU η)) η)
    (hsec : I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η) :
    CosetSec.SecAtQ (Pc.D η) (CosetSec.Wsup (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) (emixOf
      (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η))) η := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hp ▸ hx.1)
  have hD₀ : I.PosData FI Kc Γm Γp Fl s ℓ η (withQ (Pc.D η) (I.ιQr η s)) :=
    ⟨rfl, coordProps_withQ _ hD.2⟩
  exact secAtQ_of_lineAt I7 GD hdeck _ η _ (lineAt_lineJ Pc I7 GD Bq η hmix) hD.1.1
    ((CanonPlanes.ae_frame_posQ FI Fl Kc Γm Γp hℓ hs hD hbase).mono fun p hp _ => ⟨hp.1, hp.2.1⟩)
    (fun γ => Top34.ae_frameDeck_pos FI Fl Kc Γm Γp hℓ hs hD₀ hbase γ)
    (Sat9Leaves.ae_inWp_posQ I7 FI Fl Kc Γm Γp hR hgap η hRd hs hℓ hD) hcompl φ hφ htight hy hgoodx
    (ae_good_posQ FI Fl Kc Γm Γp I7 hR hgap η hRd hcompl hs hℓ hD hsec) hsec

/-- the image of the label of a point is the label read at the earlier point, at almost every point
and every integer time (Definition 2.4, tex 992–994) -/
theorem ae_label_at_visit (ν : Measure (unitAreaLocus A))
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab) :
    ∀ᵐ ω ∂ν, ∀ j : ℕ, lab (SL2.aSL (-(j : ℝ)) • ω) =
      (lab ω).map fun x => SL2.aSL (-(j : ℝ)) • x := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  filter_upwards [MixedLeaf.ae_hlab_all h₀ hE] with ω h j
  rw [← h j, Measure.map_map (continuous_const_smul _).measurable
    (continuous_const_smul _).measurable]
  have e : ((fun x : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • x) ∘ fun x => SL2.aSL (j : ℝ) • x) =
      id := by
    funext x
    simp only [Function.comp_apply, smul_smul, SL2.aSL_mul]
    simp [SL2.aSL_zero]
  rw [e, Measure.map_id]

section Stage

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {s ℓ : ℕ}

/-- **The stage set of the mixed case** at a label, for the coordinate data `D` (Definition 7.4 and
Corollary 7.15; tex 4102–4104): exceptional, `dim S(η) = s`, section volume along `W_ℓ`, mixed
alternative -/
def MixStage (η : Measure (unitAreaLocus A)) (D : I.CoordData (s + ℓ) (I.G.V.r - s)) : Prop :=
  (I.ExS s η ∧ I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η) ∧
    I.CaseAt (I.MixC (D.zetaU η)) η

/-- **The section volume along the enlarged planes at the labels of every visit**, handed by the top
theorem to the prover of `hgeomMix`: for almost every point whose label is in `S`, at every visit
`j` the label of the earlier point is in the stage set of the mixed case, and has section volume
along `W_ℓ + ℝ(v̂ + z₀)` on almost every enlarged coset (tex 4117–4124) -/
def SecVolE (ν : Measure (unitAreaLocus A)) (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Pc : PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    (S : Set (Measure (unitAreaLocus A))) : Prop :=
  ∀ᵐ z ∂ν, lab z ∈ S → ∀ j : ℕ,
    MixStage FI Fl Kc Γm Γp (lab (SL2.aSL (-(j : ℝ)) • z)) (Pc.D (lab (SL2.aSL (-(j : ℝ)) • z))) ∧
      CosetSec.SecAtQ (Pc.D (lab (SL2.aSL (-(j : ℝ)) • z)))
        (CosetSec.Wsup (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab (SL2.aSL (-(j : ℝ)) • z)))
          (emixOf (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq
            (lab (SL2.aSL (-(j : ℝ)) • z)))))
        (lab (SL2.aSL (-(j : ℝ)) • z))

/-- **`SecVolE` at a stage of the mixed case.** Hypotheses: `I7, GD, hdeck`, `hRd` (G); `hinv` (D:
`μ` invariant); `hgap` (Theorem 5.1); `hlab, hlabE` (D: `lab` labels every earlier law); `hPc` (D:
the coordinate data at the labels of every visit); `hS'` (D: the stage set); and the almost sure
statements of Section 7 at the labels of all earlier laws (`Sat8Rel.mixEarlier`): `hRν` (reading
predicate), `hcν` (Lemma 7.2), `hyν` ((5.4)), `hgν` (good locus), `htν` (tightness along a
subsequence). -/
theorem secVolE_stage (hdeck : I.G.DeckPermutesComponents)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hinv : ∀ h : SL(2, ℝ), μ.map (fun x => h • x) = μ)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hℓ : ℓ < (I.G.V.N - 2) / 2) (ν : Measure (unitAreaLocus A))
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hlab : IsLabelling ν lab)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (Pc : PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (hPc : Top38D.PosStageData FI Fl Kc Γm Γp (mixEarlier ν) lab s ℓ Pc.D)
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    (S : Set (Measure (unitAreaLocus A)))
    (hS' : S ⊆ {η | MixStage FI Fl Kc Γm Γp η (Pc.D η)})
    (hRν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x →
      I.G.comp p ∈ I.G.completeC)
    (hyν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x → I.G.YperpEventually p)
    (hgν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), x ∈ I.G.good)
    (htν : ∀ᵐ z ∂(mixEarlier ν), ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set (unitAreaLocus A), IsCompact K ∧
        ∀ k, lab z {x | SL2.aSL (-((φ k : ℕ) : ℝ)) • x ∉ K} ≤ ε) :
    SecVolE I7 GD FI Fl Kc Γm Γp ν lab Pc Bq S := by
  have hR := FlagFlow.hR_of_hRd I hRd
  -- the facts at the label of the earlier point of every visit
  have hall : ∀ j : ℕ, ∀ᵐ z ∂ν, ∀ η, η = lab (SL2.aSL (-(j : ℝ)) • z) →
      IsProbabilityMeasure η ∧
      (Module.finrank ℝ (I.relStab η) = s → PosDataQ FI Fl Kc Γm Γp s ℓ η (Pc.D η)) ∧
      (∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) ∧
      (∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) ∧
      (∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.YperpEventually p) ∧
      (∀ᵐ x ∂η, x ∈ I.G.good) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ K : Set (unitAreaLocus A), IsCompact K ∧ ∀ k, η {x | SL2.aSL (-((φ k : ℕ) : ℝ)) • x ∉ K} ≤
          ε := by
    intro j
    have hm : AEMeasurable (fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y) ν :=
      (continuous_const_smul _).measurable.aemeasurable
    have hD := ae_of_ae_map hlab.1.aemeasurable hPc
    filter_upwards [ae_of_ae_map hm (hlabE j).2, ae_of_ae_map hm (ae_mixEarlier_iff.1 hD j),
      ae_of_ae_map hm (ae_mixEarlier_iff.1 hRν j), ae_of_ae_map hm (ae_mixEarlier_iff.1 hcν j),
      ae_of_ae_map hm (ae_mixEarlier_iff.1 hyν j), ae_of_ae_map hm (ae_mixEarlier_iff.1 hgν j),
      ae_of_ae_map hm (ae_mixEarlier_iff.1 htν j)] with z h1 h2 h3 h4 h5 h6 h7
    rintro η rfl
    exact ⟨h1.1, h2, h3, h4, h5, h6, h7⟩
  unfold SecVolE
  filter_upwards [ae_label_at_visit ν hlab hlabE, ae_all_iff.2 hall] with z hz hf hzS j
  have h0e : lab (SL2.aSL (-((0 : ℕ) : ℝ)) • z) = lab z := by
    simp [SL2.aSL_zero]
  obtain ⟨p0, d0, r0, c0, -, -, -⟩ := hf 0 (lab z) h0e.symm
  obtain ⟨pj, dj, rj, cj, yj, gj, φ, hφ, tj⟩ := hf j _ rfl
  have hst : MixStage FI Fl Kc Γm Γp (lab (SL2.aSL (-(j : ℝ)) • z))
      (Pc.D (lab (SL2.aSL (-(j : ℝ)) • z))) := by
    have e := hz j
    unfold MixStage
    rw [e] at rj cj dj ⊢
    exact mixedStage_map_aSL (-(j : ℝ)) FI Fl Kc Γm Γp I7 hRd hgap hinv (lab z) r0 rj c0 cj hℓ d0 dj
      (hS' hzS)
  exact ⟨hst, secAtQ_lineJ_posQ I7 GD hdeck FI Fl Kc Γm Γp hR hgap hℓ Pc Bq _ rj hst.1.1.2
    (dj hst.1.1.2) cj φ hφ
    tj yj gj hst.2 hst.1.2⟩

end Stage

end Sat10Mix
end RationalBilliards
