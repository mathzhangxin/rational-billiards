/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PartnerBorelFunction

/-!
# The expansion of the partner map on the discrete patches

The cubes of the patches are finer aligned cubes of the plaques of the message code. A fine and a
global cube coordinate give the same marked point (`ev_glob`, tex 2943–2950), so the partner on the
global data (`PhiG`, tex 3126–3141) is the partner on the patch (`partner_sub`), and the expansion
of Lemma 8.5 holds for it.
-/

open MeasureTheory Set Filter Topology Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 ChartRestStage Sat10Inc GeomCharts GeomPatches Sat12Rel
open Sat7DiscMsg DiscreteBuilder24 StratumDisc StratumDisc2 StratumSkel PatchCharts Sat9Box

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (n : ℕ)

/-- **one marked point in the two cube coordinates** (tex 2943–2950) -/
theorem ev_glob (a : ℕ × (atl (sub D n) Wf).𝒜) (x : Fin p → ℝ) :
    (atl D Wf).plaqueEv ((glT D Wf n a).2, toZ D Wf n a x) =
      (atl (sub D n) Wf).plaqueEv (a.2, x) := by
  set c : Code I.G := a.2 with hc
  show I.G.Φ (D.cmpOf c) (cubeBase (D.frm c) D.L c.2.1 + D.Lsec (glCode D c) (toZ D Wf n a x)) =
    I.G.Φ (D.cmpOf c) (c.2.1 + (sub D n).Lsec c x)
  congr 1
  have h1 : D.Lsec (glCode D c) (toZ D Wf n a x) = D.L • ∑ k, toZ D Wf n a x k • D.frm c k := by
    rw [D.Lsec_apply]; rfl
  have h2 : (sub D n).Lsec c x = (D.L / ((n + 1 : ℕ) : ℝ)) • ∑ k, x k • D.frm c k := by
    rw [(sub D n).Lsec_apply]; rfl
  rw [h1, h2]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  have h3 : D.L • ∑ k, toZ D Wf n a x k • D.frm c k =
      (D.L / ((n + 1 : ℕ) : ℝ)) • ∑ k, x k • D.frm c k +
        D.L • ∑ k, Int.fract ((D.frm c k ⬝ᵥ c.2.1) / D.L) • D.frm c k := by
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    show D.L * (x k / ((n + 1 : ℕ) : ℝ) + Int.fract ((D.frm c k ⬝ᵥ c.2.1) / D.L)) = _
    ring
  rw [h3, cubeBase]
  abel

variable {D Wf n}

lemma rowX_glob (a : ℕ × (atl (sub D n) Wf).𝒜) (x : Fin p → ℝ) :
    rowX (atl D Wf) (glT D Wf n a).2 (toZ D Wf n a x) = rowX (atl (sub D n) Wf) a.2 x := by
  rw [rowX, ev_glob]; rfl

lemma rowX_fine (a : ℕ × (atl (sub D n) Wf).𝒜) (z : Fin p → ℝ) :
    rowX (atl (sub D n) Wf) a.2 (fromZ D Wf n a z) = rowX (atl D Wf) (glT D Wf n a).2 z := by
  rw [← rowX_glob, toZ_fromZ]

lemma planeX_glob (a : ℕ × (atl (sub D n) Wf).𝒜) :
    planeX (atl D Wf) (glT D Wf n a).2 = planeX (atl (sub D n) Wf) a.2 := by
  refine congrArg (Submodule.span ℝ) (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨z, rfl⟩; exact ⟨fromZ D Wf n a z, rowX_fine a z⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨toZ D Wf n a x, rowX_glob a x⟩

lemma snd_glob {a : ℕ × (atl (sub D n) Wf).𝒜} (ha : (atl (sub D n) Wf).cmp a.2 ∈ I.G.completeC)
    (z x : Fin p → ℝ) : (I.G.dev ((atl D Wf).plaqueEv ((glT D Wf n a).2, z))).2 =
      (I.G.dev ((atl (sub D n) Wf).plaqueEv (a.2, x))).2 := by
  have ha' : (atl D Wf).cmp (glT D Wf n a).2 ∈ I.G.completeC := ha
  rw [snd_const ha' z (toZ D Wf n a x), ev_glob]

/-- **the partner equation on the global data gives it on the fine data** (tex 2894, 3126–3141): the
planes, the second rows and the marked points are the same, only the cube coordinates differ -/
theorem partner_sub {j : ℕ} {a a' : ℕ × (atl (sub D n) Wf).𝒜}
    (ha : (atl (sub D n) Wf).cmp a.2 ∈ I.G.completeC)
    (ha' : (atl (sub D n) Wf).cmp a'.2 ∈ I.G.completeC) {Dom Dom' : Set (Fin p → ℝ)}
    (hD : ∀ x ∈ Dom, toZ D Wf n a x ∈ Dom') {Φ : (Fin p → ℝ) → Fin p → ℝ} {κ₀ σ : ℝ}
    (h : Partner (atl D Wf) j (glT D Wf n a).2 (glT D Wf n a').2 Dom' Φ κ₀ σ) :
    Partner (atl (sub D n) Wf) j a.2 a'.2 Dom
      (fun x => fromZ D Wf n a' (Φ (toZ D Wf n a x))) κ₀ σ := by
  obtain ⟨N, Q, PY, h₀, H⟩ := h
  refine ⟨N, Q, PY, h₀, fun x hx => ?_⟩
  obtain ⟨H1, H2, w, H3, H4⟩ := H _ (hD x hx)
  rw [ev_glob] at H1 H2 H3
  rw [rowX_glob] at H3 H4
  refine ⟨⟨?_, H1.le, H1.hN, H1.h0, ?_, H1.proj, ?_, ?_, H1.fix⟩, ⟨H2.small, ?_⟩, w, H3, ?_⟩
  · rw [← planeX_glob]; exact H1.compl
  · rw [← planeX_glob, ← planeX_glob]; exact H1.graph
  · rw [← planeX_glob]; exact H1.ker
  · rw [← snd_glob ha 0 0]; exact H1.im
  · rw [← snd_glob ha 0 0]; exact H2.yperp
  · rw [rowX_fine, H4, snd_glob ha' _ (fromZ D Wf n a' (Φ (toZ D Wf n a x)))]

variable (D Wf)

/-- **the field `Φg` of `Sat14Disc.DiscPatchIn`** (D; tex 3126–3141): the corrected partner on the
global data, for every patch, every `N` -/
noncomputable def PhiG (Kp : ℕ) (_ : Fin Kp) (_ : ℕ) (j : ℕ)
    (z : ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) × (ℕ × (atl D Wf).𝒜)) : Fin p → ℝ :=
  PhiB (atl D Wf) j z.1.1 z.2 z.1.2

/-- the field `hΦg` -/
theorem measurable_PhiG {Kp : ℕ} (i : Fin Kp) (N j : ℕ) : Measurable (PhiG D Wf Kp i N j) :=
  measurable_PhiB (atl D Wf) j

end Sat15Com
end RationalBilliards
