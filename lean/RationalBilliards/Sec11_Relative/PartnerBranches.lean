/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.PartnerIsMatched
import RationalBilliards.Sec11_Relative.SectionMapInverse

/-!
# The branches of the corrected partner

Paper, tex 1936–1940, 3224–3246, 4745–4749, 4783–4801.

Lemma 8.5 for the relative match: at fixed labels and a fixed transport matrix the section map
`x ↦ x'` has a Lipschitz inverse.  It is **derived** here from the equation of the corrected partner
(`Sat11Rel.MatchEq`):

* `trMat p j`: the transport matrix of the branch: the deck element that carries the section point
  over the terminal point `a_j pr(p)` to `a_j p` ("Transport along the indicated flow path", tex
  3228–3230);
* `termF`: the terminal complement in the marking of the section; `range_splitV`: `C_j` is its
  pull-back by the transport matrix (tex 4745–4749);
* `ShearOK`: the terminal complements at two retained terminal points of one component are two
  representatives of one flat complement (tex 1936–1940: "The actual representatives are recovered
  by `v ↦ v - Ω(x, v) y`"); a condition on the terminal correction `Hc, Kc` alone, without times,
  sources or patches;
* `shear_splitV`: so on one plaque and one branch the complements `C_j` differ by the shear.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat13Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58
open Sat7Rel Sat10Rel Sat11Rel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

section Terminal

variable (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
  (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)
  (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
  (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ)

/-- **the terminal complement** at `Y`, in the marking of the section (tex 4745–4749) -/
noncomputable def termF (Y : unitAreaLocus A) : Submodule ℝ (Fin G.V.dV → ℝ) :=
  LinearMap.range (frS G Y ∘ₗ Sat9Rel.termL G PS (Hc Y) (Kc Y) Y)

/-- **The terminal correction is flat** (C; tex 1936–1940), see the module docstring -/
def ShearOK (Tm : Set (unitAreaLocus A)) : Prop :=
  ∀ Y ∈ Tm, ∀ Y' ∈ Tm, ∀ γ : G.Γ, G.comp (γ • G.sec Y) = G.comp (γ • G.sec Y') →
    ∀ v ∈ termF G PS Hc Kc Y, ∃ v' ∈ termF G PS Hc Kc Y',
      v = v' - G.V.Ωf ((G.dev (G.sec Y)).1 - (G.dev (G.sec Y')).1) v' • (G.dev (G.sec Y')).2

/-- **the transport matrix of the branch** of the source `p` at the time `j` (tex 3228–3230) -/
noncomputable def trMat (j : ℕ) (p : G.Mt) : G.Γ := mk G (SL2.aSL (j : ℝ) • p)

variable {G PS Hc Kc}

/-- **`C_j` is the pull-back of the terminal complement** (tex 4745–4749) -/
theorem range_splitV {j : ℕ} {p : G.Mt} (hp : G.pr p ∈ G.good)
    (hP : 0 < gramDet (PS (SL2.aSL (j : ℝ) • G.pr p))) :
    LinearMap.range (splitV G PS Hc Kc j p) =
      (termF G PS Hc Kc (SL2.aSL (j : ℝ) • G.pr p)).map (G.ρ (trMat G j p)).toLinearMap := by
  set Y := SL2.aSL (j : ℝ) • G.pr p with hY
  set Γg := (GY G PS j Y)ᵀ * GY G PS j Y with hΓ
  have hpY : G.pr (SL2.aSL (j : ℝ) • p) = Y := G.pr_smul _ _
  have hYg : G.pr (SL2.aSL (j : ℝ) • p) ∈ G.good := by
    rw [hpY]; exact (G.smul_mem_good_iff _ _).2 hp
  have key : ∀ θ, splitV G PS Hc Kc j p θ = G.ρ (trMat G j p)
      ((frS G Y ∘ₗ Sat9Rel.termL G PS (Hc Y) (Kc Y) Y) (Γg *ᵥ (onz Γg *ᵥ θ))) := fun θ => by
    have h1 := frV_smul hYg (SL2.aSL (-(j : ℝ)))
      (Sat9Rel.termL G PS (Hc Y) (Kc Y) Y (Γg *ᵥ (onz Γg *ᵥ θ)))
    rw [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul, hpY] at h1
    exact h1.trans (by rw [frV_apply, hpY]; rfl)
  have hG := GY_pos' G PS hP j
  ext v
  constructor
  · rintro ⟨θ, rfl⟩
    rw [key]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    refine ⟨(onz Γg)ᵀ *ᵥ b, ?_⟩
    rw [key, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Sat9Rel.gram_onz_mul hG, Matrix.one_mulVec]
    rfl

/-- `C_j ⊂ y^⊥` -/
lemma splitV_perp {j : ℕ} {p : G.Mt} (hp : G.pr p ∈ G.good) (θ : Fin n → ℝ) :
    G.V.Ωf (splitV G PS Hc Kc j p θ) (G.dev p).2 = 0 := by
  have h1 : ∀ u, G.V.Ωf (frV G p u) (G.dev p).2 = 0 := fun u => by
    have h := G.V.Ωf_self (frV G p u + (G.dev p).2)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, G.V.Ωf_self, G.V.Ωf_self,
      (frV_perp hp u).2] at h
    linarith
  exact h1 _

/-- **on one plaque and one branch the complements differ by the shear along `y`** (tex 1938–1940,
4796–4797) -/
theorem shear_splitV {Tm : Set (unitAreaLocus A)} (hF : ShearOK G PS Hc Kc Tm) {j : ℕ}
    {p p' : G.Mt} (hp : G.pr p ∈ G.good) (hp' : G.pr p' ∈ G.good)
    (hP : ∀ Y, 0 < gramDet (PS Y)) (hY : SL2.aSL (j : ℝ) • G.pr p ∈ Tm)
    (hY' : SL2.aSL (j : ℝ) • G.pr p' ∈ Tm) (hc : G.comp p = G.comp p')
    (hT : trMat G j p = trMat G j p') :
    ∀ c ∈ LinearMap.range (splitV G PS Hc Kc j p), ∃ c' ∈ LinearMap.range (splitV G PS Hc Kc j p'),
      c = c' - G.V.Ωf ((G.dev p).1 - (G.dev p').1) c' • (G.dev p').2 := by
  have hs : ∀ {q : G.Mt}, G.pr q ∈ G.good →
      trMat G j q • G.sec (SL2.aSL (j : ℝ) • G.pr q) = SL2.aSL (j : ℝ) • q := fun {q} hq => by
    have h := mk_spec (p := SL2.aSL (j : ℝ) • q)
      (by rw [G.pr_smul]; exact (G.smul_mem_good_iff _ _).2 hq)
    rwa [G.pr_smul] at h
  have hd : ∀ {q : G.Mt}, G.pr q ∈ G.good →
      G.ρ (trMat G j q) (G.dev (G.sec (SL2.aSL (j : ℝ) • G.pr q))).1 =
        Real.exp j • (G.dev q).1 ∧
      G.ρ (trMat G j q) (G.dev (G.sec (SL2.aSL (j : ℝ) • G.pr q))).2 =
        Real.exp (-(j : ℝ)) • (G.dev q).2 := fun {q} hq => by
    have h := congrArg G.dev (hs hq)
    rw [G.dev_deck, G.dev_aSL] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  intro c hcm
  rw [range_splitV hp (hP _)] at hcm
  obtain ⟨v, hv, rfl⟩ := hcm
  obtain ⟨v', hv', he⟩ := hF _ hY _ hY' (trMat G j p) (by
    rw [hs hp, hT, hs hp', G.comp_a, G.comp_a, hc]) v hv
  refine ⟨G.ρ (trMat G j p') v', ?_, ?_⟩
  · rw [range_splitV hp' (hP _)]
    exact ⟨v', hv', rfl⟩
  · have h1 := (hd hp).1
    have h2 := (hd hp').1
    have h3 := (hd hp').2
    change G.ρ (trMat G j p) v = _
    have h4 : G.V.Ωf ((G.dev (G.sec (SL2.aSL (j : ℝ) • G.pr p))).1 -
        (G.dev (G.sec (SL2.aSL (j : ℝ) • G.pr p'))).1) v' =
        Real.exp j * G.V.Ωf ((G.dev p).1 - (G.dev p').1) (G.ρ (trMat G j p') v') := by
      rw [← G.ρ_symp (trMat G j p'), map_sub, h2, ← hT, h1, ← smul_sub, map_smul]
      rfl
    rw [he, hT, map_sub, map_smul, h3, h4, smul_smul]
    congr 2
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end Terminal

/-! ## The section map of one pair of labels -/

/-- the dimension of the period space as a constant of the matching experiment (the norms of this
file do not use the other constants) -/
noncomputable def K85 (G : Cover (g := g) (κ := κ) μ) : DiscreteConstants where
  d := G.V.dV
  m := 0
  B := 0
  q := 0
  ρb := 1
  a₀ := 4⁻¹
  C := 0
  C₀ := 0
  KJ := 1
  Crest := 0
  Cinc := 1
  Cgap := 0
  hB := le_rfl
  hρb := one_pos
  ha₀ := by norm_num
  ha₀' := by norm_num
  hC := le_rfl
  hC₀ := le_rfl
  hKJ := one_pos
  hCrest := le_rfl
  hCinc := one_pos

/-- **The constants of Lemma 8.5** (C): "Choose compact transverse bounds before a sufficiently
small
fixed `c`" (tex 4784–4785): the transverse bounds `M, Cx, Cy, c₁, C₂` first, then the bound `β` of
the graph difference, the size `ηp` of the patches and the margin `ηm` of the retained cube points
(tex 2943–2950, 3211–3212); `ω₀` the norm of the form.  They exist for all transverse bounds and
every margin (`Sat13Rel.exists_bd85`).

Classes: `pos, small` (C) -/
structure Bd85 (ω₀ : ℝ) where
  M : ℝ
  β : ℝ
  Cx : ℝ
  Cy : ℝ
  ηp : ℝ
  ηm : ℝ
  c₁ : ℝ
  C₂ : ℝ
  pos : 0 ≤ M ∧ 0 ≤ β ∧ 0 ≤ Cx ∧ 0 ≤ Cy ∧ 0 < c₁ ∧ 0 ≤ C₂
  small : (1 + 2 * M) * β ≤ 1 / 2 ∧ ω₀ * (M * (β * (2 * Cx))) * Cy ≤ 1 / 2 ∧
    ω₀ * (3 * Cx) * ηp ≤ 1 / 2 ∧
    ηp + (2 * (ω₀ * (3 * Cx) * ηp) * (3 * Cx) + 4 * (1 + M) * β * Cx) ≤ c₁ * ηm

/-- the bound of the inverse section maps -/
noncomputable def Bd85.CT {ω₀ : ℝ} (B : Bd85 ω₀) : ℝ := 9 * (1 + ω₀ * B.Cy *
    (3 * B.Cx)) * B.C₂ / B.c₁

section Pair

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ}
  (P : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV) {ω₀ : ℝ} (B : Bd85 ω₀)

/-- the first row of the point `z` of the plaque `a` -/
noncomputable def rowE (a : ℕ × P.𝒜) (z : Fin p₁ → ℝ) : En K.d :=
  cst G hd (G.dev (P.plaqueEv (a.2, z))).1

/-- **A matched pair of labels in one small patch** (C; tex 2943–2950, 4783–4786): both plaques are
bounded with bounded frames, and their points with one cube coordinate are `ηp`-close.  (That the
partner's plane is the graph of a map of norm `≤ β` over the plane of the source follows from the
cells:
`Sat13Rel.graph_le_of_close`.)

Classes: `yn, near, nearY, lo, lo', up'` (C): the patches are chosen small after the compact
transverse bounds ("Choose compact transverse bounds before a sufficiently small fixed `c`", tex
4784–4785; "a finite family suffices on the retained compact sets", tex 2954–2955), and the bounds
are those of continuous charts on a compact set, no statement of the paper -/
structure LabBd (a a' : ℕ × P.𝒜) : Prop where
  yn : ‖cst G hd (labRow G P a)‖ ≤ B.Cy
  near : ∀ z ∈ Icc (0 : Fin p₁ → ℝ) 1, ‖rowE P hd a' z - rowE P hd a z‖ ≤ B.ηp
  nearY : ‖cst G hd (labRow G P a') - cst G hd (labRow G P a)‖ ≤ B.ηp
  lo : ∀ z z', B.c₁ * dist z z' ≤ ‖rowE P hd a z - rowE P hd a z'‖
  lo' : ∀ z z', B.c₁ * dist z z' ≤ ‖rowE P hd a' z - rowE P hd a' z'‖
  up' : ∀ z z', ‖rowE P hd a' z - rowE P hd a' z'‖ ≤ B.C₂ * dist z z'

variable (s : ℕ) {n : ℕ} (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)
  (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
  (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) (Tm : Set (unitAreaLocus A))

/-- **The compact bounds of a retained source** (tex 3211–3212, 4784–4787): bounded first row, cube
coordinate with the margin `ηm`, and the bound `M` of the decomposition `V = D ⊕ C_j ⊕ Q`.

Classes: `xn, mar` (C); `trb`: the bound is a choice of a compact set, the independence of `D`,
`C_j`, `Q` that it contains is an argument of the paper. -/
structure SrcGeo (j : ℕ) (a : ℕ × P.𝒜) (x : Fin p₁ → ℝ) : Prop where
  xn : ‖rowE P hd a x‖ ≤ B.Cx
  mar : ∀ k, B.ηm ≤ x k ∧ x k ≤ 1 - B.ηm
  trb : ∀ v ∈ colSp (coneMatK G P hd a), ∀ c ∈ (LinearMap.range
    (splitV G PS Hc Kc j (P.plaqueEv (a.2, x)))).map (cst G hd).toLinearMap,
      ∀ q ∈ relQ G P hd s a, ‖c‖ ≤ B.M * ‖v + c + q‖ ∧ ‖q‖ ≤ B.M * ‖v + c + q‖

/-- **A retained source** (tex 3211–3212, 4784–4787): the bounds `SrcGeo`, and a good point with
terminal point in the retained set `Tm`.  `good`, `term`, `tr` are proved for the retained sources
(`Rel24.PatchIn.shr_srcOK`), only the loss of `Tm` is asked -/
structure SrcBd (j : ℕ) (a : ℕ × P.𝒜) (x : Fin p₁ → ℝ) : Prop
    extends SrcGeo P hd B s PS Hc Kc j a x where
  good : G.pr (P.plaqueEv (a.2, x)) ∈ G.good
  term : SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x)) ∈ Tm
  tr : Transv (colSp (coneMatK G P hd a))
    ((LinearMap.range (splitV G PS Hc Kc j (P.plaqueEv (a.2, x)))).map (cst G hd).toLinearMap)
    (relQ G P hd s a) B.M

variable {P hd B s PS Hc Kc Tm}

lemma rowE_mem {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (z : Fin p₁ → ℝ) :
    rowE P hd a z ∈ colSp (coneMatK G P hd a) := by
  refine mem_colSp.2 ⟨Fin.cons 1 z, ?_⟩
  rw [coneMatK_eq_labFrame G P hd ha, labFrame_cons G P ha]
  rfl

/-- **The matched point of a retained source** (tex 4786–4801): the correction exists, the pairing
with `y'` is close to `1`, and the first row of the corrected partner is `ω⁻¹ (x + w)` -/
theorem matched {j : ℕ} {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (hL : LabBd P hd B a a')
    (hH : ∀ v ∈ colSp (coneMatK G P hd a),
      ‖Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a') v‖ ≤ B.β * ‖v‖)
    (hω : ω₀ = ‖Sat6RelRankOne.formCLM (omK G hd)‖) {x Φ : Fin p₁ → ℝ}
    (hx : SrcBd P hd B s PS Hc Kc Tm j a x)
    (hE : MatchEq P s PS Hc Kc j (a, x) a' (a', Φ)) :
    ∃ w ∈ (LinearMap.range (splitV G PS Hc Kc j (P.plaqueEv (a.2, x)))).map
        (cst G hd).toLinearMap ⊔ relQ G P hd s a,
      (∃ u ∈ colSp (coneMatK G P hd a), rowE P hd a x + w =
        u + (Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a')).toLinearMap u) ∧
      ‖w‖ ≤ 4 * (1 + B.M) * B.β * B.Cx ∧ ‖rowE P hd a x + w‖ ≤ 3 * B.Cx ∧
      G.V.Ωf ((cst G hd).symm (rowE P hd a x + w)) (labRow G P a) = 1 ∧
      ∃ ω : ℝ, |ω - 1| ≤ ω₀ * (3 * B.Cx) * B.ηp ∧ 1 / 2 ≤ ω ∧ ω ≤ 3 / 2 ∧
        rowE P hd a' Φ = ω⁻¹ • (rowE P hd a x + w) := by
  obtain ⟨hM, hβ, hCx, hCy, hc₁, hC₂⟩ := B.pos
  obtain ⟨hs1, hs2, hs3, hs4⟩ := B.small
  have hω0 : 0 ≤ ω₀ := by rw [hω]; positivity
  have hxD := rowE_mem (hd := hd) ha x
  obtain ⟨w, hw, hu, hwn, huniq⟩ := match_unique' hx.tr hM (H := Real.exp (-(j : ℝ)) •
    mCLM (relHm G P hd j a a')) hβ hH hs1 hxD
  have hwn' : ‖w‖ ≤ 4 * (1 + B.M) * B.β * B.Cx := hwn.trans
    (mul_le_mul_of_nonneg_left hx.xn (by positivity))
  have hV : ‖rowE P hd a x + w‖ ≤ 3 * B.Cx := by
    refine (norm_add_le _ _).trans ?_
    have h1 : 4 * (1 + B.M) * B.β ≤ 2 := by nlinarith [mul_nonneg hM hβ]
    have h2 := mul_le_mul_of_nonneg_right h1 hCx
    linarith [hx.xn]
  have hrow2 : (G.dev (P.plaqueEv (a.2, x))).2 = labRow G P a := labRow_eq G P ha x
  -- the pairing with `y`
  have h1 : G.V.Ωf ((cst G hd).symm (rowE P hd a x + w)) (labRow G P a) = 1 := by
    obtain ⟨c, hc, q, hq, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨_, ⟨θ, rfl⟩, rfl⟩ := hc
    obtain ⟨k, hk, rfl⟩ := (mem_Kc_iff hd _).1 (relQ_le G P hd s a hq)
    have h2 : (cst G hd).symm (rowE P hd a x) = (G.dev (P.plaqueEv (a.2, x))).1 :=
      LinearEquiv.symm_apply_apply _ _
    have h3 : G.V.Ωf (splitV G PS Hc Kc j (P.plaqueEv (a.2, x)) θ) (labRow G P a) = 0 := by
      rw [← hrow2]; exact splitV_perp hx.good θ
    have h4 : G.V.Ωf k (labRow G P a) = 0 := (G.V.mem_K_iff k).1 hk _
    have h5 : (cst G hd).symm (rowE P hd a x + ((cst G hd).toLinearMap
        (splitV G PS Hc Kc j (P.plaqueEv (a.2, x)) θ) + cst G hd k)) =
        (G.dev (P.plaqueEv (a.2, x))).1 + (splitV G PS Hc Kc j (P.plaqueEv (a.2, x)) θ + k) := by
      rw [LinearEquiv.coe_toLinearMap, ← map_add, map_add _ (rowE P hd a x), h2,
        LinearEquiv.symm_apply_apply]
    rw [h5, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h3, h4, ← hrow2, G.dev_area]
    norm_num
  set ω := G.V.Ωf ((cst G hd).symm (rowE P hd a x + w)) (labRow G P a') with hωd
  have h5 : |ω - 1| ≤ ω₀ * (3 * B.Cx) * B.ηp := by
    have h6 : ω - 1 = G.V.Ωf ((cst G hd).symm (rowE P hd a x + w))
        (labRow G P a' - labRow G P a) := by rw [map_sub, h1]
    rw [h6]
    refine (abs_Ωf_le hd _ _).trans ?_
    rw [LinearEquiv.apply_symm_apply, map_sub, ← hω]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hV hω0) hL.nearY (norm_nonneg _) (by positivity)
  have h7 := abs_le.1 (h5.trans hs3)
  have h8 : 0 < ω := by linarith
  refine ⟨w, hw, hu, hwn', hV, h1, ω, h5, by linarith, by linarith, ?_⟩
  have h9 : (cst G hd).symm (rowE P hd a x + w) =
      (G.dev (ptOf P (a, x))).1 + (cst G hd).symm w := by
    rw [map_add]
    exact congrArg (· + _) (LinearEquiv.symm_apply_apply _ _)
  have h10 := (hE K hd w ⟨hw, hu⟩ (fun w' hw' => huniq w' hw'.1 hw'.2) (by rw [← h9]; exact h8)).2.2
  rw [← h9] at h10
  have h11 := congrArg (cst G hd) h10
  rw [map_smul, LinearEquiv.apply_symm_apply] at h11
  exact h11

/-- **the partner is near its source in the cube coordinate**, by the margin (tex 3143–3146) -/
theorem place_pair {j : ℕ} {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC)
    (hL : LabBd P hd B a a')
    (hH : ∀ v ∈ colSp (coneMatK G P hd a),
      ‖Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a') v‖ ≤ B.β * ‖v‖)
          (hω : ω₀ = ‖Sat6RelRankOne.formCLM (omK G hd)‖)
    {x Φ : Fin p₁ → ℝ} (hx01 : x ∈ Icc (0 : Fin p₁ → ℝ) 1) (hx : SrcBd P hd B s PS Hc Kc Tm j a x)
    (hE : MatchEq P s PS Hc Kc j (a, x) a' (a', Φ)) : dist Φ x ≤ B.ηm := by
  obtain ⟨hM, hβ, hCx, hCy, hc₁, hC₂⟩ := B.pos
  obtain ⟨hs1, hs2, hs3, hs4⟩ := B.small
  obtain ⟨w, hw, hu, hwn, hV, h1, ω, h5, h6, h7, h8⟩ := matched ha hL hH hω hx hE
  have hω0 : 0 < ω := by linarith
  have h9 : ‖ω⁻¹ • (rowE P hd a x + w) - (rowE P hd a x + w)‖ ≤
      2 * (ω₀ * (3 * B.Cx) * B.ηp) * (3 * B.Cx) := by
    have e : ω⁻¹ • (rowE P hd a x + w) - (rowE P hd a x + w) =
        (ω⁻¹ * (1 - ω)) • (rowE P hd a x + w) := by
      rw [mul_sub, mul_one, inv_mul_cancel₀ hω0.ne', sub_smul, one_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hω0), abs_sub_comm]
    have h10 : ω⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hω0 two_pos]; linarith
    exact mul_le_mul (mul_le_mul h10 h5 (abs_nonneg _) two_pos.le) hV (norm_nonneg _)
      (mul_nonneg two_pos.le ((abs_nonneg _).trans h5))
  have h11 : ‖rowE P hd a' Φ - rowE P hd a' x‖ ≤ B.c₁ * B.ηm := by
    have e : rowE P hd a' Φ - rowE P hd a' x =
        (ω⁻¹ • (rowE P hd a x + w) - (rowE P hd a x + w)) + w -
          (rowE P hd a' x - rowE P hd a x) := by rw [h8]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (hL.near x hx01)).trans ?_)
    linarith
  exact le_of_mul_le_mul_left ((hL.lo' Φ x).trans h11) hc₁

/-- **The corrected partner lies in the cube of its label** (tex 2950–2955, 3211–3212), from the
margin of the retained cube points -/
theorem cube_pair {j : ℕ} {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC)
    (hL : LabBd P hd B a a')
    (hH : ∀ v ∈ colSp (coneMatK G P hd a),
      ‖Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a') v‖ ≤ B.β * ‖v‖)
          (hω : ω₀ = ‖Sat6RelRankOne.formCLM (omK G hd)‖)
    {x Φ : Fin p₁ → ℝ} (hx01 : x ∈ Icc (0 : Fin p₁ → ℝ) 1) (hx : SrcBd P hd B s PS Hc Kc Tm j a x)
    (hE : MatchEq P s PS Hc Kc j (a, x) a' (a', Φ)) : Φ ∈ Icc (0 : Fin p₁ → ℝ) 1 := by
  have h13 : ∀ k, |Φ k - x k| ≤ B.ηm := fun k =>
    (dist_le_pi_dist Φ x k).trans (place_pair ha hL hH hω hx01 hx hE)
  exact ⟨fun k => by
    have := abs_le.1 (h13 k); have := hx.mar k; simp only [Pi.zero_apply]; linarith, fun k => by
    have := abs_le.1 (h13 k); have := hx.mar k; simp only [Pi.one_apply]; linarith⟩

/-- the shear relation in the Euclidean model -/
lemma shear_cst {C₁ C₂ : Submodule ℝ (Fin G.V.dV → ℝ)} {δ y : Fin G.V.dV → ℝ}
    (h : ∀ c ∈ C₁, ∃ c' ∈ C₂, c = c' - G.V.Ωf δ c' • y) :
    ∀ c ∈ C₁.map (cst G hd).toLinearMap, ∃ c' ∈ C₂.map (cst G hd).toLinearMap,
      c = c' - G.V.Ωf δ ((cst G hd).symm c') • cst G hd y := by
  rintro _ ⟨c₀, hc₀, rfl⟩
  obtain ⟨c', hc', he⟩ := h c₀ hc₀
  refine ⟨cst G hd c', ⟨c', hc', rfl⟩, ?_⟩
  rw [LinearEquiv.symm_apply_apply, ← map_smul, ← map_sub, ← he]
  rfl

/-- the expansion for complements that are written `C₁, C₂` -/
lemma expands_core {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) {j : ℕ}
    (hL : LabBd P hd B a a')
    (hH : ∀ v ∈ colSp (coneMatK G P hd a),
      ‖Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a') v‖ ≤ B.β * ‖v‖) (hyD : cst G hd
          (labRow G P a) ∈ colSp (coneMatK G P hd a))
    (hω : ω₀ = ‖Sat6RelRankOne.formCLM (omK G hd)‖)
    {x₁ x₂ Φ₁ Φ₂ : Fin p₁ → ℝ} {C₁ C₂ Q : Submodule ℝ (En K.d)}
    (hT₁ : Transv (colSp (coneMatK G P hd a)) C₁ Q B.M)
    (hT₂ : Transv (colSp (coneMatK G P hd a)) C₂ Q B.M)
    (hsh : ∀ c ∈ C₁, ∃ c' ∈ C₂, c = c' - G.V.Ωf ((G.dev (P.plaqueEv (a.2, x₁))).1 -
      (G.dev (P.plaqueEv (a.2, x₂))).1) ((cst G hd).symm c') • cst G hd (labRow G P a))
    (hxn : ‖rowE P hd a x₁‖ ≤ B.Cx) {w₁ w₂ u₁ u₂ : En K.d} (hw₁ : w₁ ∈ C₁ ⊔ Q) (hw₂ : w₂ ∈ C₂ ⊔ Q)
    (hu₁ : u₁ ∈ colSp (coneMatK G P hd a)) (hu₂ : u₂ ∈ colSp (coneMatK G P hd a))
    (e₁ : rowE P hd a x₁ + w₁ =
      u₁ + (Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a')).toLinearMap u₁)
    (e₂ : rowE P hd a x₂ + w₂ =
      u₂ + (Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a')).toLinearMap u₂)
    (hV₂ : ‖rowE P hd a x₂ + w₂‖ ≤ 3 * B.Cx)
    (h1 : G.V.Ωf ((cst G hd).symm (rowE P hd a x₁ + w₁)) (labRow G P a) = 1)
    (h1' : G.V.Ωf ((cst G hd).symm (rowE P hd a x₂ + w₂)) (labRow G P a) = 1) {o₁ o₂ : ℝ}
    (h6 : 1 / 2 ≤ o₁) (h7 : o₁ ≤ 3 / 2) (h6' : 1 / 2 ≤ o₂)
    (h8 : rowE P hd a' Φ₁ = o₁⁻¹ • (rowE P hd a x₁ + w₁))
    (h8' : rowE P hd a' Φ₂ = o₂⁻¹ • (rowE P hd a x₂ + w₂)) :
    dist x₁ x₂ ≤ B.CT * dist Φ₁ Φ₂ := by
  obtain ⟨hM, hβ, hCx, hCy, hc₁, hC₂⟩ := B.pos
  obtain ⟨hs1, hs2, hs3, hs4⟩ := B.small
  have hω0 : 0 ≤ ω₀ := by rw [hω]; positivity
  have e3 : (cst G hd).symm (rowE P hd a x₁ - rowE P hd a x₂) =
      (G.dev (P.plaqueEv (a.2, x₁))).1 - (G.dev (P.plaqueEv (a.2, x₂))).1 := by
    rw [rowE, rowE, ← map_sub, LinearEquiv.symm_apply_apply]
  have hbd : ∀ u v : En K.d, |G.V.Ωf ((cst G hd).symm u) ((cst G hd).symm v)| ≤
      ω₀ * ‖u‖ * ‖v‖ := fun u v => by
    have := abs_Ωf_le hd ((cst G hd).symm u) ((cst G hd).symm v)
    rwa [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ← hω] at this
  have hsm : ω₀ * (B.M * (B.β * (2 * ‖rowE P hd a x₁‖))) * ‖cst G hd (labRow G P a)‖ ≤ 1 / 2 := by
    refine le_trans ?_ hs2
    have := hL.yn
    gcongr
  have hH : ∀ v ∈ colSp (coneMatK G P hd a),
      ‖(Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a')).toLinearMap v‖ ≤ B.β * ‖v‖ :=
    fun v hv => hH v hv
  have hX₁ := rowE_mem (hd := hd) ha x₁
  have hX₂ := rowE_mem (hd := hd) ha x₂
  rw [← e3] at hsh
  have h2 : ‖rowE P hd a x₁ - rowE P hd a x₂‖ ≤
      6 * ‖(rowE P hd a x₁ + w₁) - (rowE P hd a x₂ + w₂)‖ := by
    clear h1 h1' h8 h8' hV₂ e3 hxn hω
    generalize (Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a')).toLinearMap = H at e₁ e₂ hH
    generalize colSp (coneMatK G P hd a) = D at hT₁ hT₂ hu₁ hu₂ hyD hX₁ hX₂ hH
    generalize cst G hd (labRow G P a) = y at hsh hyD hsm
    generalize rowE P hd a x₁ = X₁ at *
    generalize rowE P hd a x₂ = X₂ at *
    exact dist_le_of_match hM hT₁ hT₂ hβ hH hs1 hyD
      (b := fun u v => G.V.Ωf ((cst G hd).symm u) ((cst G hd).symm v)) hω0 hbd
      hX₁ hX₂ hsh hw₁ hw₂ hu₁ hu₂ e₁ e₂ hsm
  have hφ : ∀ v : En K.d, |((G.V.Ωf.flip (labRow G P a)) ∘ₗ (cst G hd).symm.toLinearMap) v| ≤
      ω₀ * B.Cy * ‖v‖ := fun v => by
    have h := hbd v (cst G hd (labRow G P a))
    rw [LinearEquiv.symm_apply_apply] at h
    refine (le_trans (le_of_eq rfl) h).trans ?_
    calc _ ≤ ω₀ * ‖v‖ * B.Cy := mul_le_mul_of_nonneg_left hL.yn (by positivity)
      _ = _ := by ring
  have h3 := dist_le_of_radial hφ (V₁ := rowE P hd a x₁ + w₁) (V₂ := rowE P hd a x₂ + w₂) h1 h1'
    (ω₁ := o₁) (ω₂ := o₂) (by linarith) (by linarith)
  rw [← h8, ← h8'] at h3
  have h4 := hL.lo x₁ x₂
  have h5 := hL.up' Φ₁ Φ₂
  have h9 : o₁ * (1 + ω₀ * B.Cy * ‖rowE P hd a x₂ + w₂‖) ≤
      3 / 2 * (1 + ω₀ * B.Cy * (3 * B.Cx)) := by gcongr
  have h10 : B.c₁ * dist x₁ x₂ ≤
      6 * (3 / 2 * (1 + ω₀ * B.Cy * (3 * B.Cx)) * (B.C₂ * dist Φ₁ Φ₂)) := by
    refine h4.trans (h2.trans ?_)
    refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by norm_num)
    exact mul_le_mul h9 h5 (norm_nonneg _) (by positivity)
  rw [Bd85.CT, div_mul_eq_mul_div, le_div_iff₀ hc₁]
  linarith

/-- **The section map of a branch has a Lipschitz inverse** (tex 3232–3234, 4796–4798): two retained
sources of one plaque with the same transport matrix -/
theorem expands_pair {j : ℕ} {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC)
    (hL : LabBd P hd B a a')
    (hH : ∀ v ∈ colSp (coneMatK G P hd a),
      ‖Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a') v‖ ≤ B.β * ‖v‖)
          (hω : ω₀ = ‖Sat6RelRankOne.formCLM (omK G hd)‖)
    (hyD : cst G hd (labRow G P a) ∈ colSp (coneMatK G P hd a))
    (hF : ShearOK G PS Hc Kc Tm) (hP : ∀ Y, 0 < gramDet (PS Y)) {x₁ x₂ Φ₁ Φ₂ : Fin p₁ → ℝ}
    (hx₁ : SrcBd P hd B s PS Hc Kc Tm j a x₁) (hx₂ : SrcBd P hd B s PS Hc Kc Tm j a x₂)
    (hT : trMat G j (P.plaqueEv (a.2, x₁)) = trMat G j (P.plaqueEv (a.2, x₂)))
    (hE₁ : MatchEq P s PS Hc Kc j (a, x₁) a' (a', Φ₁))
    (hE₂ : MatchEq P s PS Hc Kc j (a, x₂) a' (a', Φ₂)) :
    dist x₁ x₂ ≤ B.CT * dist Φ₁ Φ₂ := by
  obtain ⟨w₁, hw₁, ⟨u₁, hu₁, e₁⟩, -, hV₁, h1, o₁, -, h6, h7, h8⟩ := matched ha hL hH hω hx₁ hE₁
  obtain ⟨w₂, hw₂, ⟨u₂, hu₂, e₂⟩, -, hV₂, h1', o₂, -, h6', h7', h8'⟩ := matched ha hL hH hω hx₂ hE₂
  have hca : ∀ z, G.comp (P.plaqueEv (a.2, z)) = P.cmp a.2 := fun z =>
    P.comp_plaqueEv (y := (a.2, z)) ha
  have hsh := shear_splitV hF hx₁.good hx₂.good hP hx₁.term hx₂.term
    ((hca x₁).trans (hca x₂).symm) hT
  rw [labRow_eq G P ha x₂] at hsh
  exact expands_core ha hL hH hyD hω hx₁.tr hx₂.tr
      (shear_cst hsh) hx₁.xn hw₁ hw₂ hu₁ hu₂ e₁ e₂ hV₂ h1 h1'
    h6 h7 h6' h8 h8'

end Pair

end Sat13Rel
end RationalBilliards
