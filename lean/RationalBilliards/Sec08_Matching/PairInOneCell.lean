/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PartnerRetainedSource
import RationalBilliards.Sec08_Matching.ExpansionWithSegment

/-!
# What is known of a pair of one matching cell

Paper, tex 3055–3150, 3224–3246: `pair_data` collects, at one retained hit and for the label of
a partner with the same patch index and the same cell of the message code, the bounds of the
increment (`CodeBd`), the equality of the two transport matrices and the lifted segment between the
marked terminal ends.  The proof is that of `Sat16Com.pair85` at one source, with `LiftAll`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat15Disc DiscreteAssembly StageDiscV7
open StageIncV3 Disc38AbsTest Sat12Disc Sat15Com Sat10Inc Sat7DiscMsg StratumDisc2
open Thm18.Cover Thm18.Cover.FlatBundle Sat9Sec ChartRestStage Sat12Rel Sat9Box Sat16Com

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Hit

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {n : ℕ}

/-- **the data of a pair of one matching cell** (tex 3055–3150, 3224–3246) -/
theorem pair_data {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2}
    {Rl : Prop} {Pln : Submodule ℝ (Fin I.G.V.dV → ℝ) → I.G.Mt → Prop} {Kb L Vt : Set I.G.Mt}
    {Cq κ₂ Rb CW : ℝ} {Bad : ℕ → Set (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ}
    {𝒢 : Set (ℕ × (atl D Wf).𝒜)} {lbl : ℕ × (atl D Wf).𝒜 → Measure (unitAreaLocus A)}
    {Cp Cσ δy r₁ θ₁ : ℝ} (hCp : 0 ≤ Cp) (hCσ : 0 ≤ Cσ)
    (hSu : PartSupply I FI Fl hr1 Rl Pln Kb L Cq κ₂ Bad Cp Cσ δy r₁ θ₁)
    {ρs δm c₁ C₂ r₂ θ₂ : ℝ} {CT : ℝ≥0} (hLem : Lem85 I.G Kb L Vt ρs δm c₁ C₂ r₂ θ₂ CT)
    (hLift : LiftAll I.G Kb L ρs δm c₁ C₂ r₂ θ₂)
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {pG : (atl D Wf).𝒜 → ℕ} {ρ : ℝ}
    {pix : ℕ × (atl D Wf).𝒜 → ℕ} (hP : PixOK I.G (atl D Wf) hd pG 𝒢 Rb ρ pix)
    (hG : ∀ a ∈ 𝒢, LabOK I.G (atl D Wf) lbl I.relStab a) (hκ₂ : 0 ≤ κ₂) (hρ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ r₁) (hs : PatchSmall K I.G.V κ₂ ρ) (hCW : 0 ≤ CW)
    {a a' : ℕ × (atl (sub D n) Wf).𝒜} {rp : ℝ} (hrp : rp ≤ r₂)
    (hab : PairBd (atl (sub D n) Wf) Kb ρs rp δm c₁ C₂ a.2 a'.2)
    (hp : pix (glT D Wf n a) = pix (glT D Wf n a'))
    {q : Bool} {LC : GeomAtlas.LabelCode (unitAreaLocus A)} {hlbl : Measurable lbl}
    {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr} {hδ : 0 < δ} {j : ℕ} {mz : ℤ}
    (h : ∀ k, |(stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ).pc (glT D Wf n a') k -
      (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ).pc (glT D Wf n a) k| ≤
        c * Real.exp (-(mz : ℝ)))
    (h' : ∀ k, |(stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ).gc (glT D Wf n a') k -
      (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ).gc (glT D Wf n a) k| ≤
        cr * Real.exp (-(j : ℝ)))
    {x₀ : Fin p → ℝ} (hO₀ : HitOK I FI Fl hr1 D Wf n Rl Pln Kb L Cq κ₂ Rb CW Bad W 𝒢 lbl j a x₀)
    (hm₀ : Real.exp (-(mz : ℝ)) ≤ Real.exp 2 * Real.exp (-W j (SL2.aSL (j : ℝ) •
        I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x₀)))))
    {cb : ℝ} (hcb : c ≤ cb) (hcrb : cr ≤ cb)
    (k₁ : Cσ * Real.exp (-(δy * j)) * (Cp * (cWid I.G.V κ₂ CW * cb)) ≤ θ₁)
    (k₂ : Cp * (cWid I.G.V κ₂ CW * cb) ≤ θ₂)
    (k₃ : Cσ * Real.exp (-(δy * j)) * (Cp * (cWid I.G.V κ₂ CW * cb)) ≤ θ₂) :
    CodeBd I FI Fl hr1 (atl D Wf) κ₂ r₁ (cWid I.G.V κ₂ CW * cb) j
        (SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x₀))) (glT D Wf n a)
          (glT D Wf n a') ∧ (bT I FI Fl hr1 j (SL2.aSL (j : ℝ) • I.G.pr
            ((atl (sub D n) Wf).plaqueEv (a.2, x₀))) ≤ 1 → ∀ e, eucl ((1 - absProj I.G) *ᵥ (gIncL
                I.G (atl D Wf)
            (glT D Wf n a) (glT D Wf n a') *ᵥ e)) ≤ cWid I.G.V κ₂ CW * cb * Real.exp (-(j : ℝ)) *
              eucl (labFrame I.G (atl D Wf) (glT D Wf n a) *ᵥ e)) ∧
      Sat13Rel.trMat I.G j ((atl D Wf).plaqueEv ((glT D Wf n a').2,
          PhiB (atl D Wf) j (glT D Wf n a) (glT D Wf n a') (toZ D Wf n a x₀))) =
        Sat13Rel.trMat I.G j ((atl D Wf).plaqueEv ((glT D Wf n a).2, toZ D Wf n a x₀)) ∧
      LiftSeg (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr ((atl D Wf).plaqueEv ((glT D Wf n a).2,
          toZ D Wf n a x₀))))
        (I.G.sec (SL2.aSL (j : ℝ) • I.G.pr ((atl D Wf).plaqueEv ((glT D Wf n a').2,
          PhiB (atl D Wf) j (glT D Wf n a) (glT D Wf n a') (toZ D Wf n a x₀))))) := by
  set Dom : Set (Fin p → ℝ) := {x₀} with hDom
  have hDm : MeasurableSet Dom := measurableSet_singleton _
  have hD : ∀ x ∈ Dom, HitOK I FI Fl hr1 D Wf n Rl Pln Kb L Cq κ₂ Rb CW Bad W 𝒢 lbl j a x ∧
      Real.exp (-(mz : ℝ)) ≤ Real.exp 2 * Real.exp (-W j (SL2.aSL (j : ℝ) •
        I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x)))) := by
    intro x hx
    rw [show x = x₀ from hx]; exact ⟨hO₀, hm₀⟩
  have hcb0 : 0 ≤ cb := hc.le.trans hcb
  have hM := cWid_nonneg I.G.V (CW := CW) hκ₂ hCW
  have hκ0 : 0 ≤ Cp * (cWid I.G.V κ₂ CW * cb) := mul_nonneg hCp (mul_nonneg hM hcb0)
  have hσ0 : 0 ≤ Cσ * Real.exp (-(δy * j)) := by positivity
  -- the bounds of the code at a source
  have key : ∀ x ∈ Dom, CodeBd I FI Fl hr1 (atl D Wf) κ₂ r₁ (cWid I.G.V κ₂ CW * cb) j
      (SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x))) (glT D Wf n a)
        (glT D Wf n a') ∧ (bT I FI Fl hr1 j (SL2.aSL (j : ℝ) • I.G.pr
          ((atl (sub D n) Wf).plaqueEv (a.2, x))) ≤ 1 → ∀ e, eucl ((1 - absProj I.G) *ᵥ (gIncL I.G
              (atl D Wf)
          (glT D Wf n a) (glT D Wf n a') *ᵥ e)) ≤ cWid I.G.V κ₂ CW * cb * Real.exp (-(j : ℝ)) *
            eucl (labFrame I.G (atl D Wf) (glT D Wf n a) *ᵥ e)) := by
    intro x hx
    obtain ⟨hO, hm⟩ := hD x hx
    set Y := SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x)) with hY
    have hb := bT_nonneg I FI Fl hr1 j Y
    have hE2 := Real.exp_pos 2; have hEj := Real.exp_pos (-(j : ℝ))
    have hsY : c * Real.exp (-(mz : ℝ)) ≤
        (c * (Real.exp 2 * CW)) * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y) := by
      calc c * Real.exp (-(mz : ℝ)) ≤ c * (Real.exp 2 * (CW * (Real.exp (-(j : ℝ)) *
            bT I FI Fl hr1 j Y))) := by
            refine mul_le_mul_of_nonneg_left (hm.trans ?_) hc.le
            exact mul_le_mul_of_nonneg_left hO.depth hE2.le
        _ = _ := by ring
    obtain ⟨hB, hR⟩ := codeBd_std (FI := FI) (Fl := Fl) (hr1 := hr1) hP hG hκ₂ hρ hs hO.src hp
      (by positivity) (by positivity) h h' (r₀ := r₁) (c₀ := c * (Real.exp 2 * CW))
      (Bm := bT I FI Fl hr1 j Y) hρ₁ (by positivity) j Y hsY le_rfl (cq := cr) le_rfl
    rw [CLs_eq hd] at hB hR
    have hL := CLd_nonneg I.G.V hκ₂
    have hi := cIn_nonneg I.G.V; have hA := cAP_nonneg I.G.V
    refine ⟨⟨hB.row, hB.htr, hB.low, fun e => (hB.abs e).trans ?_⟩, fun hb1 e =>
      (hR e).trans ?_⟩
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (eucl_nonneg _)
      calc CLd I.G.V κ₂ * (cIn I.G.V * cAP I.G.V) * (c * (Real.exp 2 * CW))
          ≤ CLd I.G.V κ₂ * (1 + cIn I.G.V * cAP I.G.V) * (cb * (Real.exp 2 * CW + 1)) := by
            gcongr <;> linarith
        _ = _ := by unfold cWid; ring
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hEj.le) (eucl_nonneg _)
      have hq1 : κQ q ≤ 1 := by unfold κQ; split_ifs <;> norm_num
      have hq0 := κQ_nonneg q
      have h3 : c * (Real.exp 2 * CW) * bT I FI Fl hr1 j Y + κQ q * cr ≤
          cb * (Real.exp 2 * CW + 1) := by
        have h4 : c * (Real.exp 2 * CW) * bT I FI Fl hr1 j Y ≤ cb * (Real.exp 2 * CW) * 1 := by
          gcongr
        have h5 : κQ q * cr ≤ 1 * cb := mul_le_mul hq1 hcrb hcr.le zero_le_one
        linarith
      calc (1 + cIn I.G.V * cAP I.G.V) * CLd I.G.V κ₂ *
            (c * (Real.exp 2 * CW) * bT I FI Fl hr1 j Y + κQ q * cr)
          ≤ (1 + cIn I.G.V * cAP I.G.V) * CLd I.G.V κ₂ * (cb * (Real.exp 2 * CW + 1)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by unfold cWid; ring
  have hpart : Partner (atl D Wf) j (glT D Wf n a).2 (glT D Wf n a').2 (toZ D Wf n a '' Dom)
      (PhiB (atl D Wf) j (glT D Wf n a) (glT D Wf n a')) (Cp * (cWid I.G.V κ₂ CW * cb))
      (Cσ * Real.exp (-(δy * j))) := by
    by_cases hne : Dom.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.1 hne, image_empty]
      exact ⟨⊥, ⊥, 0, 0, fun x hx => hx.elim⟩
    obtain ⟨x₁, hx₁⟩ := hne
    obtain ⟨hB, -⟩ := key x₁ hx₁
    refine hSu (atl D Wf) (glT D Wf n a) (glT D Wf n a') hab.cmpl hab.cmpl' hB.row hB.htr hB.low
      j _ _ (mul_nonneg hM hcb0) k₁ ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hB', hR'⟩ := key x hx
    obtain ⟨hO, -⟩ := hD x hx
    rw [ev_glob]
    exact ⟨hO.mem, hO.good, hO.sec, hO.bad, hO.term, hO.qn, hO.pln, hB'.abs,
      fun h => hR' (hO.small h)⟩
  have hfine := partner_sub (D := D) (Wf := Wf) (n := n) hab.cmpl hab.cmpl' (Dom := Dom)
    (fun x hx => Set.mem_image_of_mem _ hx) hpart
  have h1 := (hLem (atl (sub D n) Wf) rp a.2 a'.2 hrp hab j Dom _ _ _ hκ0 hσ0 k₂ k₃ hDm
    (fun x hx => (hD x hx).1.cube) (fun x hx => (hD x hx).1.good)
    (fun x hx => (hD x hx).1.term) hfine).2 x₀ rfl
  have h2 := hLift (atl (sub D n) Wf) rp a.2 a'.2 hrp hab j Dom _ _ _ hκ0 hσ0 k₂ k₃
    (fun x hx => (hD x hx).1.cube) (fun x hx => (hD x hx).1.good)
    (fun x hx => (hD x hx).1.term) hfine x₀ rfl
  have e1 : (atl D Wf).plaqueEv ((glT D Wf n a').2,
      PhiB (atl D Wf) j (glT D Wf n a) (glT D Wf n a') (toZ D Wf n a x₀)) =
      (atl (sub D n) Wf).plaqueEv (a'.2, fromZ D Wf n a'
        (PhiB (atl D Wf) j (glT D Wf n a) (glT D Wf n a') (toZ D Wf n a x₀))) := by
    rw [← ev_glob, toZ_fromZ]
  rw [e1, ev_glob]
  exact ⟨(key x₀ rfl).1, (key x₀ rfl).2, h1.2.1, h2⟩

end Hit

end Sat17Com
end RationalBilliards
