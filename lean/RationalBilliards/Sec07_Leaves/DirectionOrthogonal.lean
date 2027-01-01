/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.CoordinateData

/-!
# The direction `e` of the constructed positive data is orthogonal to `W`

Paper, tex 2466–2482, 4110–4117, 4140–4141.

The scalar direction `e` of the coordinate data is defined modulo `W = span(y, S, Ê_ℓ)` only ("the
new direction is `v̂ + z₀`, independent modulo `D` of the choice of representative", tex 4113–4114).
The slope `|v̂| = |e|/|ι_Q lq|` is bounded at the retained earlier hits ("At retained earlier hits
all lifted slopes are bounded", tex 4140–4141) for a good representative.  The canonical data
`CanonPlanes.DposC` have one: `e` is a column of `P_{W⁺} - P_W`, so it is orthogonal to `W`.

* `OrthE`: `e ⟂ W` at almost every centre of a label;
* `orthE_DposC`: it holds for the canonical data, at almost every label with `dim S(η) = s`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Sat13Com

open Dynamics Moduli Thm18 Thm18.StratumInputs CaseParam Thm18.BoxFlow Sat10Mix
open CanonStage CanonData GeomCoords FlatGr CanonFr CanonStageData CaseQFree CD2 CanonPlanes
open MeasFrames Sat12Mix

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-- (D) **the direction `e` is orthogonal to `W = span(y, A)`** at almost every centre of `η` -/
def OrthE {dw dq : ℕ} (I : StratumInputs 𝔐 μ) (η : Measure (unitAreaLocus A))
    (D : I.CoordData dw dq) : Prop :=
  ∀ᵐ p ∂(I.G.lift η), ∀ u, D.e p ⬝ᵥ (Mw D p *ᵥ u) = 0

/-- a vector of the range of the smaller of two nested projections is orthogonal to the columns of
the difference -/
lemma dot_col_sub {N : ℕ} {P P' : Matrix (Fin N) (Fin N) ℝ} (hP : IsOrthProj P)
    (hP' : IsOrthProj P') {v : Fin N → ℝ} (h : P *ᵥ v = v) (h' : P' *ᵥ v = v) (i : Fin N) :
    v ⬝ᵥ (P' - P).col i = 0 := by
  have h1 : ∀ {T : Matrix (Fin N) (Fin N) ℝ}, IsOrthProj T → T *ᵥ v = v → v ⬝ᵥ T.col i = v i :=
    fun {T} hT h2 => by
      have h3 := congrFun h2 i
      rw [← h3, dotProduct_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg (· * v k) (congrFun (congrFun hT.symm k) i).symm
  have e : (P' - P).col i = P'.col i - P.col i := rfl
  rw [e, dotProduct_sub, h1 hP' h', h1 hP h, sub_self]

lemma mulVec_of_mem_range {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ} (hP : IsOrthProj P)
    {v : Fin N → ℝ} (h : v ∈ LinearMap.range P.mulVecLin) : P *ᵥ v = v := by
  obtain ⟨w, rfl⟩ := h
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP.idem]

/-- **the direction of the canonical data at a linked centre is orthogonal to `W`** -/
theorem orthE_of_link (GD : GeomData I) {dw dq : ℕ}
    {PW PWp : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPW : Measurable PW)
    (hPWp : Measurable PWp) (ιQ : Matrix (Fin I.G.V.dV) (Fin dq) ℝ)
    {Wf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ}
    {Wpf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ} {p : I.G.Mt}
    (h : ProjLink (I := I) PW PWp Wf Wpf p) (u : Fin (dw + 1) → ℝ) :
    (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ).e p ⬝ᵥ
      (Mw (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ) p *ᵥ u) = 0 := by
  have hA := (frame_of_link GD hPW hPWp ιQ h).1
  obtain ⟨hc, h1, h2, hW, hWp, hy, hn⟩ := h
  have hP := (projOf_mem hW).1
  have hP' := (projOf_mem hWp).1
  have hr := CanonFr.range_projOf hW
  have hr' := CanonFr.range_projOf hWp
  have he : (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ).e p =
      colFrame 1 (projOf (Wpf p) - projOf (Wf p)) *ᵥ (fun _ => 1) := by
    change e0 PW PWp (cn I p) = _
    rw [e0, h1, h2]
  have hv : Mw (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ) p *ᵥ u ∈
      LinearMap.range (Wf p).mulVecLin := by
    rw [Mw_mulVec]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hy) (hA _)
  rw [he, dotProduct_comm]
  exact dot_colFrame_eq_zero (dot_col_sub hP hP' (mulVec_of_mem_range hP (hr ▸ hv))
    (mulVec_of_mem_range hP' (hr' ▸ hn hv))) _ _

variable [PolishSpace (unitAreaLocus A)] (I7 : Sec7Inputs I.G) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
  (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (hFl : ∀ k hk, Measurable (Fl k hk))

/-- **`e ⟂ W` for the canonical data** at almost every label with `dim S(η) = s`; hypotheses and
proof of the link as in `Top38D.posStageData_DposC` -/
theorem orthE_DposC (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : Measurable lab) (hρ : ρ = ν.map (fun z => codeL I (lab z)))
    (hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z))
    (hgoodL : ∀ᵐ η ∂(ν.map lab), IsFiniteMeasure η ∧ ∀ᵐ x ∂η,
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x ∧
        ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    ∀ᵐ η ∂(ν.map lab), Module.finrank ℝ (I.relStab η) = s →
      OrthE I η ((DposC I7 ρ GD FI Fl hFl s ℓ).D η) := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  filter_upwards [Top38D.ae_map_SfrC I7 ρ hlab hρ hP, hgoodL] with η hη hg hs
  obtain ⟨hPη, hz⟩ := hη
  obtain ⟨-, hRc⟩ := hg
  have hRz : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x := hRc.mono fun _ h => h.1
  have hcz : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC :=
    hRc.mono fun _ h => h.2
  obtain ⟨⟨hSr, hSi⟩, hQ⟩ := hz s hs
  have : IsFiniteMeasure (id η) := by change IsFiniteMeasure η; infer_instance
  obtain ⟨G, hGm, hG0, hG⟩ := exists_goodSet FI Fl Kc Γm Γp η hRz hcz
  have hGae : ∀ᵐ q ∂(I.G.lift η), q ∈ G := ae_iff.2 hG0
  have hr : ∀ k p, LinearMap.range (WposFC I7 ρ FI Fl s k (η, p)).mulVecLin =
      LinearMap.range (I.WposF FI Fl η s k p).mulVecLin := fun k p => by
    rw [WposFC, range_WposG, hSr, I.range_WposF FI Fl hs]
  have hfC : ∀ k, k ≤ I.G.V.N - 2 → ∀ q ∈ G,
      0 < gramDet (WposFC I7 ρ FI Fl s k (η, q)) := fun k hk q hq =>
    I.gramDet_WposG_pos FI Fl hSr hSi hk (hG q hq).1.1.1
  have hfP : ∀ k, k ≤ I.G.V.N - 2 → ∀ q ∈ G, 0 < gramDet (I.WposF FI Fl η s k q) :=
    fun k hk q hq => gramDet_pos_of_range_eq (hfC k hk q hq) (hr k q)
  have he : ∀ k, k ≤ I.G.V.N - 2 → ∀ q ∈ G, projOf (WposFC I7 ρ FI Fl s k (η, q)) =
      projOf (I.WposF FI Fl η s k q) := fun k hk q hq =>
    projI_eq_of_range_eq (hfC k hk q hq).ne' (hfP k hk q hq).ne' (hr k q)
  have hcW : ∀ q ∈ G, ∀ q' ∈ G, cn I q = cn I q' →
      projOf (WposFC I7 ρ FI Fl s ℓ (η, q)) = projOf (WposFC I7 ρ FI Fl s ℓ (η, q')) := by
    intro q hq q' hq' hcn
    rw [he ℓ (by omega) q hq, he ℓ (by omega) q' hq']
    refine projI_eq_of_range_eq (hfP ℓ (by omega) q hq).ne' (hfP ℓ (by omega) q' hq').ne' ?_
    rw [I.range_WposF FI Fl hs ℓ q, I.range_WposF FI Fl hs ℓ q',
      range_relPl_eq_of_cn hRd hgap (i := ℓ) hℓ.le (hG q hq).1 (hG q' hq').1 hcn]
  have hcWp : ∀ q ∈ G, ∀ q' ∈ G, cn I q = cn I q' →
      projOf (WposFC I7 ρ FI Fl s (ℓ + 1) (η, q)) =
        projOf (WposFC I7 ρ FI Fl s (ℓ + 1) (η, q')) := by
    intro q hq q' hq' hcn
    rw [he (ℓ + 1) (by omega) q hq, he (ℓ + 1) (by omega) q' hq']
    refine projI_eq_of_range_eq (hfP (ℓ + 1) (by omega) q hq).ne'
      (hfP (ℓ + 1) (by omega) q' hq').ne' ?_
    rw [I.range_WposF FI Fl hs (ℓ + 1) q, I.range_WposF FI Fl hs (ℓ + 1) q',
      range_relPl_eq_of_cn hRd hgap (i := ℓ + 1) hℓ (hG q hq).1 (hG q' hq').1 hcn]
  have hW := measurable_cnProj I7 GD (L := id) measurable_id
    (Pt := fun η p => projOf (WposFC I7 ρ FI Fl s ℓ (η, p)))
    (measurable_projOf (measurable_WposFC I7 ρ FI Fl hFl s ℓ))
  have hWp := measurable_cnProj I7 GD (L := id) measurable_id
    (Pt := fun η p => projOf (WposFC I7 ρ FI Fl s (ℓ + 1) (η, p)))
    (measurable_projOf (measurable_WposFC I7 ρ FI Fl hFl s (ℓ + 1)))
  have h1 := ae_cnProj_eq (L := id) I7 GD measurable_id
    (Pt := fun η p => projOf (WposFC I7 ρ FI Fl s ℓ (η, p)))
    (measurable_projOf (measurable_WposFC I7 ρ FI Fl hFl s ℓ)) η hGm hG0 hcW
    fun q hq => isOrthProj_projI (hfC ℓ (by omega) q hq).ne'
  have h2 := ae_cnProj_eq (L := id) I7 GD measurable_id
    (Pt := fun η p => projOf (WposFC I7 ρ FI Fl s (ℓ + 1) (η, p)))
    (measurable_projOf (measurable_WposFC I7 ρ FI Fl hFl s (ℓ + 1))) η hGm hG0 hcWp
    fun q hq => isOrthProj_projI (hfC (ℓ + 1) (by omega) q hq).ne'
  unfold OrthE
  filter_upwards [hGae, h1, h2] with p hp h1 h2 u
  refine orthE_of_link GD (hW.comp measurable_prodMk_left) (hWp.comp measurable_prodMk_left) _
    (Wf := I.WposF FI Fl η s ℓ) (Wpf := I.WposF FI Fl η s (ℓ + 1))
    ⟨(hG p hp).2.2, h1.trans (he ℓ (by omega) p hp), h2.trans (he (ℓ + 1) (by omega) p hp),
      hfP ℓ (by omega) p hp, hfP (ℓ + 1) (by omega) p hp, ?_, ?_⟩ u
  · rw [I.range_WposF FI Fl hs, relPl, range_snocCol]
    exact Submodule.mem_sup_right (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self _))
  · rw [I.range_WposF FI Fl hs, I.range_WposF FI Fl hs]
    exact sup_le_sup_left (I.range_relPl_le FI Fl (hG p hp).1.1.2.1 hℓ) _

variable (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {s ℓ : ℕ}

end Sat13Com
end RationalBilliards
