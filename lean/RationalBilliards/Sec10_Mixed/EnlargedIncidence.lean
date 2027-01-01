/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.IncidenceStatement
import RationalBilliards.Sec10_Mixed.GraphTestObjects

/-!
# Lemma 9.2 on the enlarged sections of the mixed case

`enlCone vec a (t, z, s) = t x + L z + s vec(a)`: the chart of the plaque `a` with the mixed vector
adjoined (tex 4120–4126), whose range is the enlarged plane `D̃ = span(D, v̂ + z₀)`, the plane of
the graph tests (`mixPlane_eq`); the incidence estimates in these charts (tex 3658–3673,
4408–4416).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat9Mix

section Cone

open Thm18 Thm18.StratumInputs Dynamics Moduli StratumCharts StageIncV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the first `p + 1` coordinates of a point of `ℝ^{p+2}` -/
noncomputable def headL (p : ℕ) : Ep (p + 1) →ₗ[ℝ] Ep p :=
  (WithLp.linearEquiv 2 ℝ (Fin (p + 1) → ℝ)).symm.toLinearMap ∘ₗ
    (LinearMap.funLeft ℝ ℝ (Fin.castSucc : Fin (p + 1) → Fin (p + 2))) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin (p + 2) → ℝ)).toLinearMap

lemma headL_apply (p : ℕ) (e : Ep (p + 1)) (i : Fin (p + 1)) : headL p e i = e i.castSucc := rfl

/-- **The chart of the enlarged plane `D̃ = span(D, v̂ + z₀)`** of a plaque label (tex 4120–4126);
`vec` the vector of a plaque label -/
noncomputable def enlCone (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (vec : ℕ × P.𝒜 → Fin I.G.V.dV → ℝ) (a : ℕ × P.𝒜) :
    Ep (p + 1) →ₗ[ℝ] (Fin I.G.V.dV → ℝ) :=
  coneV I.G P a.2 ∘ₗ headL p +
    ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (p + 1)) : Ep (p + 1) →L[ℝ] ℝ) :
      Ep (p + 1) →ₗ[ℝ] ℝ).smulRight (vec a)

/-- **the image of the chart is the enlarged plane of the paper** (tex 4120–4124) -/
theorem range_enlCone (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (vec : ℕ × P.𝒜 → Fin I.G.V.dV → ℝ) (a : ℕ × P.𝒜) :
    LinearMap.range (enlCone I P vec a) =
      LinearMap.range (coneV I.G P a.2) ⊔ Submodule.span ℝ {vec a} := by
  apply le_antisymm
  · rintro _ ⟨e, rfl⟩
    exact Submodule.add_mem_sup ⟨headL p e, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · refine sup_le ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨e, rfl⟩
      refine ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp e) 0), ?_⟩
      have h1 : headL p (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp e) 0)) = e := by
        ext i
        rw [headL_apply]
        simp
      simp [enlCone, h1]
    · rintro _ rfl
      refine ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (0 : Fin (p + 1) → ℝ) 1), ?_⟩
      have h1 : headL p (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (0 : Fin (p + 1) → ℝ) 1)) =
          0 := by
        ext i
        rw [headL_apply]
        simp
      simp [enlCone, h1]

end Cone

section Plane

open StageChartsV2 StageForecastV3
open StageMixedV7 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageGoodBlocks StageDiscV7

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (vec : ℕ × P.𝒜 → Fin I.G.V.dV → ℝ)

/-- **The plane of the graph tests is the plane of the incidence estimate** (`EnlInc.hrange` with
`enlCone`): the plane spanned by the frame `mixFt` of the source label `a` is the image, in the
coordinates `Fin K.d`, of `range (coneV a) ⊔ ℝ (v̂ + z₀)` (tex 4120–4124). -/
theorem mixPlane_eq (a : ℕ × P.𝒜) :
    (Submodule.span ℝ (Set.range fun k : Fin (p + 1 + 1) =>
      (WithLp.toLp 2 (fun i => mixFt I.G P hd (fun a => rowCast I.G hd (vec a)) a i k) : En
          K.d))).map
        (WithLp.linearEquiv 2 ℝ (Fin K.d → ℝ)).toLinearMap =
      (LinearMap.range (coneV I.G P a.2) ⊔
        Submodule.span ℝ {vec a}).map (rowCastL I.G hd).toLinearMap := by
  have hcol : ∀ k : Fin (p + 1 + 1), (fun i => mixFt I.G P hd (fun a => rowCast I.G hd (vec a)) a i
      k) ∈
      (LinearMap.range (coneV I.G P a.2) ⊔
        Submodule.span ℝ {vec a}).map (rowCastL I.G hd).toLinearMap := by
    intro k
    refine Fin.lastCases ?_ (fun c => ?_) k
    · refine ⟨vec a, Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _), ?_⟩
      funext i
      simp only [mixFt, StageMixedV7.snocCol, Matrix.of_apply, Fin.snoc_last]
      rfl
    · refine ⟨coneV I.G P a.2 (EuclideanSpace.single c 1), Submodule.mem_sup_left
        (LinearMap.mem_range_self _ _), ?_⟩
      funext i
      simp [mixFt, StageMixedV7.snocCol, coneMatK, coneMat, rowCastL]
  have hmem : ∀ k : Fin (p + 1 + 1),
      (fun i => mixFt I.G P hd (fun a => rowCast I.G hd (vec a)) a i k) ∈
        (Submodule.span ℝ (Set.range fun k : Fin (p + 1 + 1) =>
      (WithLp.toLp 2 (fun i => mixFt I.G P hd (fun a => rowCast I.G hd (vec a)) a i k) : En
          K.d))).map
          (WithLp.linearEquiv 2 ℝ (Fin K.d → ℝ)).toLinearMap :=
    fun k => by
      have h0 : (WithLp.toLp 2 (fun i => mixFt I.G P hd (fun a => rowCast I.G hd (vec a)) a i k) :
          En K.d)
          ∈ Submodule.span ℝ (Set.range fun k : Fin (p + 1 + 1) =>
            (WithLp.toLp 2 (fun i => mixFt I.G P hd (fun a => rowCast I.G hd (vec a)) a i k) : En
                K.d)) :=
        Submodule.subset_span ⟨k, rfl⟩
      exact ⟨_, h0, rfl⟩
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    have hv' : v ∈ Submodule.span ℝ (Set.range fun k : Fin (p + 1 + 1) =>
      (WithLp.toLp 2 (fun i => mixFt I.G P hd (fun a => rowCast I.G hd (vec a)) a i k) : En K.d)) :=
          hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv'
    · rintro _ ⟨k, rfl⟩
      exact hcol k
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [map_smul]; exact Submodule.smul_mem _ _ ha
  · refine Submodule.map_le_iff_le_comap.2 (sup_le ?_ ?_)
    · rintro _ ⟨e, rfl⟩
      have he : e = ∑ c, e c • EuclideanSpace.single c (1 : ℝ) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      rw [he]
      simp only [map_sum, map_smul]
      refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
      have h1 := hmem c.castSucc
      have h2 : (fun i => mixFt I.G P hd (fun a => rowCast I.G hd (vec a)) a i c.castSucc) =
          (rowCastL I.G hd).toLinearMap (coneV I.G P a.2 (EuclideanSpace.single c 1)) := by
        funext i
        simp [mixFt, StageMixedV7.snocCol, coneMatK, coneMat, rowCastL]
      rwa [h2] at h1
    · refine Submodule.span_le.2 ?_
      rintro _ rfl
      have h1 := hmem (Fin.last _)
      have h2 : (fun i => mixFt I.G P hd (fun a => rowCast I.G hd (vec a)) a i (Fin.last _)) =
          (rowCastL I.G hd).toLinearMap (vec a) := by
        funext i
        simp only [mixFt, StageMixedV7.snocCol, Matrix.of_apply, Fin.snoc_last]
        rfl
      rwa [h2] at h1

end Plane

section Inc

open StratumSkel ExperimentCore StageIncV3 Sat7Mix DiscreteAssembly

/-- **The incidence inputs on the enlarged sections in given charts** (tex 3651–3673, 4120–4132,
4408–4416).  Parameters: `cone` the charts of the enlarged planes of the labels, `src j ω` the label
of the earlier point, `Dc` the charts of the planes `D`.  Fields:
* `al, zc` (D): a label on the enlarged section of the earlier point, one for each enlarged section,
  and the coordinate in its chart; `hsame` (D): it has the same enlarged plane; `hrow` (D): the
  first row is the point of the section `t = 1` with this coordinate (tex 4131–4132);
* `Cc, hCc, hcmp` (G, tex 4408–4414): the volumes of the transport on `D` and on `D̃`, as in
  `EnlInc`;
* `inc`: the inputs of Lemma 9.2 on the enlarged sections in these charts (`Sat6Inc.IncPinnedJ`,
  classified there); its field `hdens` contains the section volume in `D̃` at fixed `y` and fixed
  enlarged coset (Lemma 7.4 with Lemma 7.16, tex 4117–4126). -/
structure EnlIncP {K : DiscreteConstants} {p₀ : ℝ} (S : Skeleton K p₀) {p d : ℕ} {𝒜 : Type}
    [MeasurableSpace 𝒜] (N : ℕ)
    (Irt γ lam : ℝ) (row : ℕ → S.X → Fin d → ℝ) (cone : 𝒜 → (Ep (p + 1) →ₗ[ℝ] (Fin d → ℝ)))
    (src : ℕ → S.X → 𝒜) (Dc : ℕ → S.X → (Ep p →ₗ[ℝ] (Fin d → ℝ)))
    (act : S.𝒯 → ((Fin d → ℝ) →ₗ[ℝ] Vd d)) (ε C₁ : ℝ) where
  al : ℕ → S.X → 𝒜
  zc : ℕ → S.X → Fin (p + 1) → ℝ
  hsame : ∀ j, ∀ ω ∈ S.Ret N j,
    LinearMap.range (cone (al j ω)) = LinearMap.range (cone (src j ω))
  hrow : ∀ j, ∀ ω ∈ S.Ret N j, cone (al j ω) (cone1 (zc j ω)) = row j ω
  Cc : ℝ
  hCc : 0 < Cc
  hcmp : ∀ j, ∀ ω ∈ S.Ret N j, secJac (act (S.retMat j ω) ∘ₗ Dc j ω) ≤
    Cc * secJac (act (S.retMat j ω) ∘ₗ cone (al j ω))
  inc : Sat6Inc.IncPinnedJ S N Irt γ lam (fun j ω => (al j ω, zc j ω))
    (fun a T => act T ∘ₗ cone a) ε (Cc * C₁)

/-- the incidence data on the enlarged sections, with `hrange` from the chart -/
def EnlIncP.toEnlInc {K : DiscreteConstants} {p₀ : ℝ} {S : Skeleton K p₀} {p d : ℕ} {𝒜 : Type}
    [MeasurableSpace 𝒜] {N : ℕ}
    {Irt γ lam : ℝ} {row : ℕ → S.X → Fin d → ℝ} {cone : 𝒜 → (Ep (p + 1) →ₗ[ℝ] (Fin d → ℝ))}
    {src : ℕ → S.X → 𝒜} {Dc : ℕ → S.X → (Ep p →ₗ[ℝ] (Fin d → ℝ))}
    {act : S.𝒯 → ((Fin d → ℝ) →ₗ[ℝ] Vd d)} {ε C₁ : ℝ}
    (D : EnlIncP S N Irt γ lam row cone src Dc act ε C₁) (dir : ℕ → S.X → Fin d → ℝ)
    (hr : ∀ j ω, LinearMap.range (cone (src j ω)) =
      LinearMap.range (Dc j ω) ⊔ Submodule.span ℝ {dir j ω}) :
    EnlInc S N Irt γ lam row Dc dir act ε C₁ where
  𝒜e := 𝒜
  cone := cone
  ple := fun j ω => (D.al j ω, D.zc j ω)
  hrow := D.hrow
  hrange := fun j ω hω => (D.hsame j ω hω).trans (hr j ω)
  Cc := D.Cc
  hCc := D.hCc
  hcmp := D.hcmp
  inc := D.inc

end Inc

end Sat9Mix
end RationalBilliards
