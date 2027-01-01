/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec05_Flags.FlagFlow
import RationalBilliards.Sec05_Flags.MarkedFrame

/-!
# The plane of the centers from Lemma 5.7

Paper, tex 4872–4874 ("The wedge `p₀` is the same in flat coordinates") rests on Lemma 5.7
(`lem:secondrow`, tex 1884–1937): two regular centers of one component have the same relative plane
`ℝy + Ê_n`.

* `cenPl p`: the plane `ℝy + Ê_n` at the marked center `p`, written with the marked harmonic frame
  of `𝓑` and the lifted frame of `E_n`;
* `Plane57`: a set of base points on which this plane depends on the component only;
* `cenPl_eq_range`: `cenPl` is the plane of Lemma 5.7 (`StratumInputs.relPl`), and `plane57`: on
  the stratum the set of the good points with the reading predicate of Lemma 5.7 is such a set
  (`CanonPlanes.range_relPl_eq_of_cn`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat11Rel

open Dynamics Moduli Thm18 RelPins StratumCharts StageRelV7 Pencils115 StageMixedV7 Thm18.StratumInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **the plane `ℝy + Ê_n` at a marked center** (tex 1884–1889), `PS` the frame of `E_n` -/
noncomputable def cenPl (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ) (p : G.Mt) :
    Submodule ℝ (Fin G.V.dV → ℝ) :=
  (colSpan (hatFrame G.relCocycle (G.pr p) (PS (G.pr p)))).map (Sat10Rel.frV G p) ⊔
    Submodule.span ℝ {(G.dev p).2}

/-- **A set `R` of regular base points for Lemma 5.7** (tex 1884–1889): two centers over `R` in one
complete component have the same plane `ℝy + Ê_n`.  On the stratum it is constructed (`plane57`) -/
structure Plane57 (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ) : Type where
  R : Set (unitAreaLocus A)
  hR : ∀ p p' : G.Mt, G.pr p ∈ R → G.pr p' ∈ R → G.comp p = G.comp p' →
    G.comp p ∈ G.completeC → cenPl G PS p = cenPl G PS p'

section Stratum

variable {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}

/-- the plane of a center is the relative plane of Lemma 5.7 -/
theorem cenPl_eq_range (k : ℕ) {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) :
    cenPl I.G (I.canonFrames FI Fl k) p = LinearMap.range (I.relPl FI Fl k p).mulVecLin := by
  have hmk : Sat10Rel.mk I.G p = I.G.repElt p :=
    Sat10Rel.mk_unique hp (I.G.repElt_spec hp)
  have key : ∀ u : Fin k → ℝ, Sat10Rel.frV I.G p (hatFrame I.G.relCocycle (I.G.pr p)
      (I.canonFrames FI Fl k (I.G.pr p)) *ᵥ u) = I.ptLift FI Fl k p *ᵥ u := by
    intro u
    have h1 : hatFrame I.G.relCocycle (I.G.pr p) (I.canonFrames FI Fl k (I.G.pr p)) *ᵥ u =
        Fin.append (I.canonFrames FI Fl k (I.G.pr p) *ᵥ u)
          (I.G.relCocycle.lift (I.G.pr p) (I.canonFrames FI Fl k (I.G.pr p)) *ᵥ u) := by
      funext i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
        simp [hatFrame, Matrix.mulVec, dotProduct]
    rw [h1, I.ptLift_mulVec, Sat10Rel.frV_apply, hmk, Sat10Rel.frS_append]
    rfl
  ext v
  rw [cenPl, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, b, hb, rfl⟩
    rw [SetLike.mem_coe, colSpan_eq_range] at hw
    obtain ⟨u, rfl⟩ := hw
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
    refine ⟨Fin.snoc u t, ?_⟩
    rw [Matrix.mulVecLin_apply, StratumInputs.relPl, CD2.snocCol_mulVec]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [← key]; rfl
  · rintro ⟨c, rfl⟩
    refine ⟨_, ⟨hatFrame I.G.relCocycle (I.G.pr p) (I.canonFrames FI Fl k (I.G.pr p)) *ᵥ
      fun j => c j.castSucc, ?_, rfl⟩, c (Fin.last _) • (I.G.dev p).2, Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _), ?_⟩
    · rw [SetLike.mem_coe, colSpan_eq_range]; exact ⟨_, rfl⟩
    · rw [Matrix.mulVecLin_apply, StratumInputs.relPl, CD2.snocCol_mulVec, ← key]

/-- the regular base points: good, with the reading predicate of Lemma 5.7 at every marked point -/
def reg57 (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) : Set (unitAreaLocus A) :=
  {x | x ∈ I.G.good ∧ ∀ p : I.G.Mt, I.G.pr p = x → I.Good57 FI Fl Kc Γm Γp p}

/-- **Lemma 5.7 for the centers** (tex 1884–1937) on the stratum: `hRd` (G) the return charts after
a diagonal move (tex 1899–1913), `hgap` Theorem 3.1 -/
def plane57 (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) {k : ℕ}
    (hk : k ≤ (I.G.V.N - 2) / 2) : Plane57 I.G (I.canonFrames FI Fl k) where
  R := reg57 I FI Fl Kc Γm Γp
  hR := fun p p' hp hp' hc _ => by
    rw [cenPl_eq_range k hp.1, cenPl_eq_range k hp'.1]
    have h := FlagFlow.range_relPl_eq_of_diag I hRd hgap hk 0 (hp.2 p rfl) (hp'.2 p' rfl)
      (by rw [neg_zero, SL2.aSL_zero, one_smul, hc])
    exact h.symm

/-- the regular base points have full measure under a law with the reading predicate -/
theorem ae_mem_reg57 {ρ : Measure (unitAreaLocus A)} (hg : ∀ᵐ x ∂ρ, x ∈ I.G.good)
    (hR : ∀ᵐ x ∂ρ, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) :
    ∀ᵐ x ∂ρ, x ∈ reg57 I FI Fl Kc Γm Γp := by
  filter_upwards [hg, hR] with x h1 h2
  exact ⟨h1, fun p hp => h2.2 p hp⟩

end Stratum

end Sat11Rel
end RationalBilliards
