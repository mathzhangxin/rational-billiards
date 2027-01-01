/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.SuccessorEstimates

/-!
# The facts of the stage used by the successor estimates

Paper, tex 4100-4132, 4153-4161, 4281-4288, 4432-4433.

* `srcFr`: the facts `Sat15Mix.SrcFr` at the plaque label of a good source;
* `colS_ZqF_label`: `Q' = Q ⊖ ℝ z₀` is that of the ergodic label of the source ("Both `S` and `z₀`
  are fixed at the original ergodic label").
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat15Mix

open StageChartsV2 StageForecastV3 StageMixedV7 StageMixedV8 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6 Dynamics Moduli StratumCharts
  StageCodingV3 StageIncV3 StageLossV4 StratumSkel StratumDisc StratumDisc2 ExperimentCore
  DiscreteAssembly StratumExp Thm18 Thm18.StratumInputs StageTestsV4 StageGoodBlocks StageDiscV7
  StageMixRelV9 DiscreteLoss PatchCharts DiscreteBuilder21 MixRel21 Sat9Mix Sat10Mix Sat11Mix
  Sat14Mix Sat10Inc GeomAtlas GeomCoords CaseQFree CoordData Sat12Mix

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}

/-- **`Q'` is the set of vectors of `K` orthogonal to `S` and to `z₀`** (tex 4103-4104, 4155) -/
theorem PtGeo.mem_Q' {q : I.G.Mt} (H : PtGeo Dl Dq top Wst lab q) (w : Fin I.G.V.dV → ℝ) :
    w ∈ LinearMap.range
      (QpM (Dq (lab (I.G.pr q))) ((Dl (lab (I.G.pr q))).qc q)).mulVecLin ↔
    w ∈ I.G.V.K ∧ (∀ s ∈ I.relStab (lab (I.G.pr q)), w ⬝ᵥ s = 0) ∧
      zAt lab Dl Dq q ⬝ᵥ w = 0 := by
  set η := lab (I.G.pr q) with hη
  set c := (Dl η).qc q with hc
  set z := zU (Dq η) c with hz
  set v := qCov (Dq η) c with hv
  set r := Sat11Mix.relQ (Dq η) c with hr
  have hr0 : r ≠ 0 := H.rel
  have hdot : ∀ e : Fin dq → ℝ, r ⬝ᵥ ((Dl η).ιQ *ᵥ e) = v ⬝ᵥ e := fun e => by
    rw [hv, qCov, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hv0 : v ≠ 0 := fun h => hr0 (dotProduct_self_eq_zero.1 (by
    have := hdot ((Dq η).lq c)
    rw [h, zero_dotProduct] at this
    exact this))
  have hzd : ∀ e : Fin dq → ℝ, z ⬝ᵥ ((Dl η).ιQ *ᵥ e) = unitS r * (v ⬝ᵥ e) := fun e => by
    rw [← hdot, hz, zU, smul_dotProduct, smul_eq_mul]
  constructor
  · rintro ⟨u, rfl⟩
    show QpM (Dq η) c *ᵥ u ∈ _ ∧ (∀ s ∈ _, QpM (Dq η) c *ᵥ u ⬝ᵥ s = 0) ∧
      z ⬝ᵥ (QpM (Dq η) c *ᵥ u) = 0
    rw [QpM, ← Matrix.mulVec_mulVec]
    exact ⟨H.qK _, fun s hs => (dotProduct_comm _ s).trans (H.orth s hs _),
      by rw [hzd, perpF'_perp, mul_zero]⟩
  · rintro ⟨hwK, hwS, hwz⟩
    obtain ⟨s, hs, e, rfl⟩ := H.qS w hwK
    have h1 := hwS s hs
    rw [add_dotProduct,
      show ((Dl η).ιQ *ᵥ e) ⬝ᵥ s = 0 from (dotProduct_comm _ s).trans (H.orth s hs _),
      add_zero] at h1
    have hs0 := dotProduct_self_eq_zero.1 h1
    subst hs0
    rw [zero_add] at hwz ⊢
    have h2 : v ⬝ᵥ e = 0 := by
      have h3 : z ⬝ᵥ ((Dl η).ιQ *ᵥ e) = 0 := hwz
      rw [hzd] at h3
      exact (mul_eq_zero.1 h3).resolve_left (unitS_pos _).ne'
    obtain ⟨u, hu⟩ := exists_perpF' hv0 h2
    refine ⟨u, ?_⟩
    show QpM (Dq η) c *ᵥ u = _
    rw [QpM, ← Matrix.mulVec_mulVec]
    exact congrArg ((Dl η).ιQ *ᵥ ·) hu

section Fr
variable {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

/-- **`Q'` is fixed at the ergodic label of the source** (tex 4155, 4432-4433), from `ZFix` -/
theorem colS_ZqF_label {j : ℕ} {ω ω' : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (h' : ω' ∈ SrcGood Dl Dq top Wst lab j) (hp : p = dw + 1) (hl : lab ω = lab ω') :
    colS (ZqF D Wf Dl Dq hd (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) =
      colS (ZqF D Wf Dl Dq hd (PlaqueAtlasT.earlyPt (atl D Wf) j ω').1) := by
  rw [colS_ZqF_early hd h hp, colS_ZqF_early hd h' hp]
  congr 1
  ext w
  rw [PtGeo.mem_Q' h.2.2.2.1, PtGeo.mem_Q' h'.2.2.2.1, h.2.2.2.2.2.stab, h'.2.2.2.2.2.stab, hl]
  have hz : ∀ i k, zAt lab Dl Dq (secAtJ I.G j ω) i * zAt lab Dl Dq (secAtJ I.G j ω) k =
      zAt lab Dl Dq (secAtJ I.G j ω') i * zAt lab Dl Dq (secAtJ I.G j ω') k := fun i k => by
    rw [h.2.2.2.2.2.zz, h'.2.2.2.2.2.zz, hl]
  have key : ∀ z z' : Fin I.G.V.dV → ℝ, (∀ i k, z i * z k = z' i * z' k) → z ⬝ᵥ w = 0 →
      z' ⬝ᵥ w = 0 := fun z z' hzz h0 => by
    have e : ∀ z : Fin I.G.V.dV → ℝ, (z ⬝ᵥ w) * (z ⬝ᵥ w) = ∑ i, ∑ k, z i * z k * (w i * w k) :=
      fun z => by
        rw [dotProduct, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have h1 := e z'
    simp only [← hzz] at h1
    rw [← e, h0, mul_zero] at h1
    exact mul_self_eq_zero.1 h1
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨key _ _ hz, key _ _ fun i k => (hz i k).symm⟩

/-- **the facts at the plaque label of a good source** -/
theorem srcFr {K : MixedConstants} (hd : K.dc.d = I.G.V.dV) {j : ℕ} {ω : unitAreaLocus A}
    (h : ω ∈ SrcGood Dl Dq top Wst lab j) (hp : p = dw + 1)
    {αE : ℕ → Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) → ℝ}
    (hα : ofC D Wf Dl (αE j) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 ≠ 0) :
    SrcFr (K := K) (omK I.G hd) (I.G.V.K.map (rowCastL I.G hd).toLinearMap)
      (Ft (K := K.dc) hd D Wf Dl Dq) (ZqF (K := K.dc) D Wf Dl Dq hd)
      (fun a => ofC D Wf Dl (αE a.1) a)
      (Sat13Mix.dbS (K := K.dc) lab Dl Dq hd j ω) (Sat13Mix.dtS (K := K.dc) lab Dl Dq hd j ω)
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 where
  gF := gram_Ft hd h hp
  gFZ := gram_FZ hd h hp
  hDt := colS_Ft_early hd h hp
  hDb := colS_FZ_early hd h hp
  hQ := fun q hq v => by
    rw [colS_ZqF_early hd h hp] at hq
    obtain ⟨w, hw, rfl⟩ := hq
    obtain ⟨v', rfl⟩ := (toEn I.G hd).surjective v
    exact (form_toEn I.G hd w v').trans (MixGeo.form_K ((PtGeo.mem_Q' h.2.2.2.1 w).1 hw).1 v')
  hK := fun q hq => by
    rw [colS_ZqF_early hd h hp] at hq
    obtain ⟨w, hw, rfl⟩ := hq
    exact ⟨w, ((PtGeo.mem_Q' h.2.2.2.1 w).1 hw).1, rfl⟩
  hα := hα

/-- frames of one plane have one projector -/
lemma projM_eq_of_colS {d k : ℕ} {F F' : Matrix (Fin d) (Fin k) ℝ}
    (hF : IsUnit (F.transpose * F).det) (hF' : IsUnit (F'.transpose * F').det)
    (h : colS F = colS F') : projM F = projM F' := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have key : ∀ (V : Submodule ℝ (En d)) [V.HasOrthogonalProjection], V = colS F' → ∀ v,
      V.starProjection v = WithLp.toLp 2 (projM F' *ᵥ WithLp.ofLp v) := by
    rintro V _ rfl v; exact starProjection_colS hF' v
  have h1 := key _ h (WithLp.toLp 2 (Pi.single i 1))
  rw [starProjection_colS hF] at h1
  exact congrArg WithLp.ofLp h1

/-- **What two labels on one enlarged section have in common** (tex 4281-4288): the plane and its
projector, `Q'`, the functions of the larger coset and of the plane (the second row:
`Sat14Mix.SameEnl.row`) -/
theorem sameLab {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) {b : ℕ × (atl D Wf).𝒜}
    (hs : SameEnl D Wf Dl Dq b (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) :
    IsUnit ((Ft hd D Wf Dl Dq b).transpose * Ft hd D Wf Dl Dq b).det ∧
      colS (Ft hd D Wf Dl Dq b) =
        colS (Ft hd D Wf Dl Dq (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) ∧
      ZqF D Wf Dl Dq hd b = ZqF D Wf Dl Dq hd (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 ∧
      (∀ {β : Type} (f : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) → β),
        ofC D Wf Dl f b = ofC D Wf Dl f (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) ∧
      (∀ {β : Type} (f : (Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) ×
          Matrix (Fin K.d) (Fin K.d) ℝ → β),
        ofP D Wf Dl Dq hd f b = ofP D Wf Dl Dq hd f (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) := by
  obtain ⟨h1, h2⟩ := labGeo_early (D := D) (Wf := Wf) h hp
  have hsec := hs.secC_eq h1 hp h2
  have hb := h1.of_secC hsec
  have hcb : D.cmpOf b.2 ∈ I.G.completeC := hs.cmp ▸ h2
  have hg := hb.inj_mixFt hd hp hcb
  have hc : colS (Ft hd D Wf Dl Dq b) =
      colS (Ft hd D Wf Dl Dq (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) := by
    rw [Ft, Ft, colS_mixFt hd, colS_mixFt hd, hs.plane]
  refine ⟨hg, hc, ?_, ?_, ?_⟩
  · have key : ∀ c c' : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)), c = c' →
        QpM (Dq c.1) c.2 = QpM (Dq c'.1) c'.2 := by rintro c _ rfl; rfl
    have h3 := key (secC D Wf Dl b)
      (secC D Wf Dl (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) hsec
    unfold ZqF
    exact congrArg (fun M => Matrix.submatrix M (finCongr hd) id) h3
  · intro β f; exact congrArg f hsec
  · have hP := projM_eq_of_colS hg (gram_Ft hd h hp) hc
    intro β f
    unfold ofP
    rw [hsec]
    exact congrArg (fun P => f (_, P)) hP

end Fr

/-! ## The kernel of a message -/

section Ker

variable {X' Msg Pt : Type} [MeasurableSpace X'] [MeasurableSpace Pt]
  {W : ℕ → X' → ℝ} {Bst : ℝ} {Hs : ℕ → Set X'} {msg : ℕ → ℕ → X' → Msg}
  {lab : X' → Measure X'} {p : ℕ} {Y : Type} [MeasurableSpace Y]

/-- **The partners of a message are in the cell of the message** (tex 3684-3691, 4184-4188): if in
every patch almost every partner of a hit has the matching cell `c` of the hit, and the message
determines that cell, then almost every partner drawn for a message has the cell of all its
sources -/
theorem ae_cell_of_msg (M : PatchMsg (Pt := Pt) W Bst Hs msg lab p Y) {β : Type} {c : Pt → β}
    {f : ℕ → X' → β} (hdet : ∀ N j ω ω', msg N j ω = msg N j ω' → f j ω = f j ω')
    (hfib : ∀ i N j, ∀ ω ∈ patchHs (M.ιp i) (M.Hcp i) j,
      ∀ᵐ a ∂(M.κp i N j (M.v i N j ω)), c a = f j ω) (N j : ℕ) (ζ : X') (m : Msg) :
    ∀ᵐ a ∂(M.κm N ζ j m), ∀ ω, lab ω = lab ζ → ω ∈ Hs j → msg N j ω = m →
      (∃ i, ω ∈ patchHs (M.ιp i) (M.Hcp i) j) → c a = f j ω := by
  classical
  by_cases hex : ∃ ω, lab ω = lab ζ ∧ ω ∈ Hs j ∧ msg N j ω = m ∧
      ∃ i, ω ∈ patchHs (M.ιp i) (M.Hcp i) j
  swap
  · exact Eventually.of_forall fun a ω h1 h2 h3 h4 => absurd ⟨ω, h1, h2, h3, h4⟩ hex
  obtain ⟨ω₀, h1, h2, h3, i₁, hi₁⟩ := hex
  have hne : (Finset.univ.filter fun i => ω₀ ∈ patchHs (M.ιp i) (M.Hcp i) j).Nonempty :=
    ⟨i₁, by simpa using hi₁⟩
  set i := (Finset.univ.filter fun i => ω₀ ∈ patchHs (M.ιp i) (M.Hcp i) j).min' hne with hidef
  have hi : ω₀ ∈ patchHs (M.ιp i) (M.Hcp i) j :=
    (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  have hfirst : ∀ i' < i, ω₀ ∉ patchHs (M.ιp i') (M.Hcp i') j := fun i' hi' hn =>
    absurd (Finset.min'_le _ i' (by simpa using hn)) (not_le.2 hi')
  have hb := M.hbinP N j ζ i ω₀ h1 h2 hi hfirst
  rw [h3] at hb
  have e : M.κm N ζ j m = M.κp i N j (M.v i N j ω₀) := by
    unfold PatchMsg.κm
    rw [hb]; rfl
  rw [e]
  filter_upwards [hfib i N j ω₀ hi] with a ha ω _ _ h7 _
  rw [ha]
  exact hdet N j _ _ (h3.trans h7.symm)

end Ker

end Sat15Mix
end RationalBilliards
