/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.TerminalComparisonRows
import RationalBilliards.Sec11_Relative.PlaneOfCentres

/-!
# The plane of a plaque label from one regular point: definition and linear algebra

Paper, tex 1884–1889, 4497, 4872–4874.

`D = span(x, y, Ê_n, S)`: `PlnAt` says that the plane `D` of the plaque label `a` is the span of
the first row `x` of the point `q` of the plaque, of a subspace `S ⊆ K` of dimension `s` and of the
plane `ℝy + Ê_n` at `q` (`Sat11Rel.cenPl`), `q` a regular point of Lemma 5.7. It holds at every
complete visit of almost every source of a stage (`Sat14Rel.ae_plnSet`,
`Sec11_Relative/PlaneOfPlaqueLabel.lean`).

* `PlnAt.finrank_inf`: `D ∩ K = S`, so `dim (D ∩ K) = s` and `dim Q = dim K - s`;
* `PlnAt.plane_le`, `PlnAt.le_plane`: `P_d := span(x_*) + ℝy + Ê_n(q) ⊆ D ⊆ P_d + K` for the base
  row `x_*` of the plaque.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageRelV7 RelPins CocyclePinS

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **The plane of the plaque label `a` from the regular point `p` of the plaque** (tex 4497,
4872–4874), see the module docstring -/
def PlnAt (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ) (R : Set (unitAreaLocus A)) (s : ℕ)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)
    (a : ℕ × P.𝒜) (q : G.Mt) : Prop :=
  G.pr q ∈ R ∧ G.pr q ∈ G.good ∧ G.comp q = P.cmp a.2 ∧ P.cmp a.2 ∈ G.completeC ∧
    ∃ S ≤ G.V.K, Module.finrank ℝ S = s ∧ LinearMap.range (StageIncV3.coneV G P a.2) =
      Submodule.span ℝ {(G.dev q).1} ⊔ (S ⊔ Sat11Rel.cenPl G PS q)

/-- the sources with this property at all complete visits -/
def PlnSet (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ) (R : Set (unitAreaLocus A)) (s : ℕ)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p) :
    Set (unitAreaLocus A) :=
  {ω | ∀ j : ℕ, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
    PlnAt G PS R s P (PlaqueAtlasT.earlyPt P j ω).1 (G.sec (SL2.aSL (-(j : ℝ)) • ω))}

/-! ## Consequences -/

section Alg

variable {G : Cover (g := g) (κ := κ) μ} {n : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ} {R : Set (unitAreaLocus A)} {s : ℕ}
  {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas G Wf p}
  {a : ℕ × P.𝒜} {q : G.Mt}

/-- the plane of the skeleton is the plane of the label in the period coordinates -/
lemma colSp_eq_map {K : DiscreteAssembly.DiscreteConstants} (hd : K.d = G.V.dV) (a : ℕ × P.𝒜) :
    StageGraphObjs.colSp (StageGoodBlocks.coneMatK G P hd a) =
      (LinearMap.range (StageIncV3.coneV G P a.2)).map (Sat10Rel.cst G hd).toLinearMap := by
  ext v
  rw [StageGraphObjs.mem_colSp]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨StageIncV3.coneV G P a.2 (WithLp.toLp 2 c), ⟨_, rfl⟩, ?_⟩
    have h : WithLp.toLp 2 (WithLp.ofLp v) = v := rfl
    rw [← h, hc]
    exact congrArg (WithLp.toLp 2) (StageDiscV7.coneMatK_mulVec7 G P hd a c).symm
  · rintro ⟨_, ⟨e, rfl⟩, rfl⟩
    exact ⟨WithLp.ofLp e, (StageDiscV7.coneMatK_mulVec7 G P hd a (WithLp.ofLp e)).symm⟩

namespace PlnAt

variable (h : PlnAt G PS R s P a q)
include h

/-- the second row of the point is that of the label -/
lemma row : (G.dev q).2 = StageTestsV4.labRow G P a :=
  G.comp_fiber _ _ (h.2.2.1.trans (P.comp_plaqueEv (y := (a.2, 0)) h.2.2.2.1).symm)

/-- a vector of `Ê_n + ℝy` in the kernel is zero -/
lemma cenPl_inf (hPS : Function.Injective (PS (G.pr q)).mulVec) {v : Fin G.V.dV → ℝ}
    (hv : v ∈ Sat11Rel.cenPl G PS q) (hK : v ∈ G.V.K) : v = 0 := by
  obtain ⟨_, ⟨w, hw, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have h1 := (G.V.mem_K_iff _).1 hK (G.dev q).1
  have hpp := Sat10Rel.frV_perp h.2.1 w
  have hax := G.dev_area q
  have anti : ∀ u u', G.V.Ωf u u' = - G.V.Ωf u' u := fun u u' => by
    have h := G.V.Ωf_self (u + u')
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, G.V.Ωf_self,
      G.V.Ωf_self] at h
    linarith
  rw [map_add, LinearMap.add_apply, anti, hpp.1, map_smul, LinearMap.smul_apply, anti, hax,
    neg_zero, zero_add, smul_eq_mul, mul_neg, mul_one, neg_eq_zero] at h1
  subst h1
  rw [zero_smul, add_zero] at hK ⊢
  rw [← Sat10Rel.frV_K h.2.1] at hK
  obtain ⟨w', hw', he⟩ := hK
  have h2 := Sat10Rel.frV_injective h.2.1 he
  subst h2
  rw [SetLike.mem_coe, Pencils115.colSpan_eq_range] at hw
  obtain ⟨c, rfl⟩ := hw
  have h3 : PS (G.pr q) *ᵥ c = 0 := by
    rw [← Sat9Rel.bP_hat G.relCocycle (G.pr q)]
    funext i
    exact (Pencils115.mem_Kspace_iff _).1 hw' i
  have h4 : c = 0 := hPS (by rw [h3, Matrix.mulVec_zero])
  rw [h4, map_zero, map_zero]

/-- the second row lies in the plane -/
lemma row_mem : (G.dev q).2 ∈ LinearMap.range (StageIncV3.coneV G P a.2) := by
  obtain ⟨-, -, -, -, S, -, -, hR⟩ := h
  rw [hR]
  exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_sup_right
    (Submodule.mem_span_singleton_self _)))

/-- the first row lies in the plane -/
lemma fst_mem : (G.dev q).1 ∈ LinearMap.range (StageIncV3.coneV G P a.2) := by
  obtain ⟨-, -, -, -, S, -, -, hR⟩ := h
  rw [hR]
  exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)

/-- **`dim (D ∩ K) = s`** (tex 4497) -/
theorem finrank_inf (hPS : Function.Injective (PS (G.pr q)).mulVec)
    {K : DiscreteAssembly.DiscreteConstants} (hd : K.d = G.V.dV) :
    Module.finrank ℝ (StageGraphObjs.colSp (StageGoodBlocks.coneMatK G P hd a) ⊓
      StageGraphObjs.Kc G hd : Submodule ℝ (StageRelV6.En K.d)) = s := by
  obtain ⟨S, hSK, hs, hR⟩ := h.2.2.2.2
  have hKc : StageGraphObjs.Kc G hd = G.V.K.map (Sat10Rel.cst G hd).toLinearMap := by
    rw [StageGraphObjs.Kc, ← Submodule.map_comp]; rfl
  have hin : LinearMap.range (StageIncV3.coneV G P a.2) ⊓ G.V.K = S := by
    rw [hR]
    apply le_antisymm
    · rintro v ⟨hv, hvK⟩
      obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨σ, hσ, e, he, rfl⟩ := Submodule.mem_sup.1 hw
      have h1 := (G.V.mem_K_iff _).1 hvK (G.dev q).2
      have h2 := (G.V.mem_K_iff _).1 (hSK hσ) (G.dev q).2
      have h3 : G.V.Ωf e (G.dev q).2 = 0 := by
        obtain ⟨_, ⟨u, -, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 he
        obtain ⟨t', rfl⟩ := Submodule.mem_span_singleton.1 hz
        have h4 := G.V.Ωf_self (Sat10Rel.frV G q u + (G.dev q).2)
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, G.V.Ωf_self,
          G.V.Ωf_self, (Sat10Rel.frV_perp h.2.1 u).2] at h4
        rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, G.V.Ωf_self, smul_zero]
        linarith
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, G.dev_area, h2, h3, add_zero, add_zero, smul_eq_mul, mul_one] at h1
      subst h1
      rw [zero_smul, zero_add] at hvK ⊢
      have h5 : e ∈ G.V.K := by
        have := G.V.K.sub_mem hvK (hSK hσ)
        rwa [add_sub_cancel_left] at this
      rw [h.cenPl_inf hPS he h5, add_zero]
      exact hσ
    · exact le_inf (le_sup_left.trans le_sup_right) hSK
  rw [colSp_eq_map, hKc, ← Submodule.map_inf _ (Sat10Rel.cst G hd).injective, hin,
    LinearEquiv.finrank_map_eq, hs]

/-- the plane `span(x_*) + ℝy + Ê_n` lies in `D`, for every `x_* ∈ D` -/
theorem plane_le {xs : Fin G.V.dV → ℝ} (hx : xs ∈ LinearMap.range (StageIncV3.coneV G P a.2)) :
    Sat11Rel.cenPl G PS q ⊔ Submodule.span ℝ {xs} ≤
      LinearMap.range (StageIncV3.coneV G P a.2) := by
  refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
  obtain ⟨S, -, -, hR⟩ := h.2.2.2.2
  rw [hR]
  exact le_sup_right.trans le_sup_right

/-- `D ⊆ span(x_*) + ℝy + Ê_n + K` for `x_* ∈ D` with `Ω(x_*, y) = 1` -/
theorem le_plane {xs : Fin G.V.dV → ℝ} (hx : xs ∈ LinearMap.range (StageIncV3.coneV G P a.2))
    (h1 : G.V.Ωf xs (G.dev q).2 ≠ 0) :
    LinearMap.range (StageIncV3.coneV G P a.2) ≤
      (Sat11Rel.cenPl G PS q ⊔ Submodule.span ℝ {xs}) ⊔ G.V.K := by
  obtain ⟨S, hSK, -, hR⟩ := h.2.2.2.2
  rw [hR] at hx ⊢
  have hw : S ⊔ Sat11Rel.cenPl G PS q ≤ (Sat11Rel.cenPl G PS q ⊔ Submodule.span ℝ {xs}) ⊔ G.V.K :=
    sup_le (hSK.trans le_sup_right) (le_sup_left.trans le_sup_left)
  refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) hw
  obtain ⟨x, hx', w, hw', rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  have h2 : G.V.Ωf w (G.dev q).2 = 0 := by
    obtain ⟨σ, hσ, e, he, rfl⟩ := Submodule.mem_sup.1 hw'
    obtain ⟨_, ⟨u, -, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 he
    obtain ⟨t', rfl⟩ := Submodule.mem_span_singleton.1 hz
    have h4 := G.V.Ωf_self (Sat10Rel.frV G q u + (G.dev q).2)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, G.V.Ωf_self,
      G.V.Ωf_self, (Sat10Rel.frV_perp h.2.1 u).2] at h4
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      G.V.Ωf_self, smul_zero, (G.V.mem_K_iff _).1 (hSK hσ)]
    linarith
  have ht : t ≠ 0 := fun h0 => h1 (by
    rw [h0, zero_smul, zero_add]; exact h2)
  have h3 : (G.dev q).1 = t⁻¹ • (t • (G.dev q).1 + w) - t⁻¹ • w := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul, add_sub_cancel_right]
  have h4 := Submodule.sub_mem _ (Submodule.smul_mem _ t⁻¹ (Submodule.mem_sup_left (T := G.V.K)
    (Submodule.mem_sup_right (S := Sat11Rel.cenPl G PS q)
      (Submodule.mem_span_singleton_self (R := ℝ) (t • (G.dev q).1 + w))))) (Submodule.smul_mem _
          t⁻¹ (hw hw'))
  rwa [← h3] at h4

end PlnAt

end Alg

end Sat14Rel
end RationalBilliards
