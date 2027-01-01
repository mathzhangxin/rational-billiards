/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.GraphData

/-!
# The marked frame of `V` at a point of the cover

Paper, tex 1645–1652, 1782–1790 (harmonic coordinates of `𝓑 = π⁻¹B`), 4769–4776 ("The wedge
`p₀` is the same in flat coordinates"), 4866–4876.  In the marked cover every point `p` has the
frame `frV p : ℝ^{dim B} × ℝ^{dim K} → 𝓑_p ⊂ V`, the harmonic frame of `𝓑` at `p`, carried from the
Borel section `sec` by the deck element `mk p` of `p`.  Two facts are proved:

* `frV_smul` (tex 1645–1652): `frV (h p) (M(h, x) u) = frV p u`, `x` the point below `p`: **the
  relative cocycle `M` is the flat transport, which is the identity of `V`, read in these frames**;
  `frV_deck`: deck transformations act on the frames by the deck matrices;
* `mChart`: the chart `(u, s) ↦ frV p u + s₀ x_* + s₁ y` of `V` at `p` with fixed axes `x_*`, `y`
  in the tautological directions.  It maps the kernel coordinates onto `K` (`mChart_K`) and is
  constant along horocycle arcs (`mChart_smul`): the axes do not move, and `frV` is transported.
-/

open MeasureTheory Set Filter Matrix
open scoped MatrixGroups Topology

namespace RationalBilliards
namespace Sat10Rel

open Dynamics Moduli Thm18 RelPins StageCodingV3 StageIncV3 StageGraphObjs Pencils115 CocyclePinS
  DiscreteAssembly

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} (G : Cover (g := g) (κ := κ) μ)

open Classical in
/-- **the marking of a point of the cover**: the deck element with `mk p • sec (pr p) = p` (on the
good locus; unique by freeness, `mk_unique`) -/
noncomputable def mk (p : G.Mt) : G.Γ :=
  if h : ∃ γ : G.Γ, γ • G.sec (G.pr p) = p then h.choose else 1

variable {G}

lemma mk_spec {p : G.Mt} (hp : G.pr p ∈ G.good) : mk G p • G.sec (G.pr p) = p := by
  have h : ∃ γ : G.Γ, γ • G.sec (G.pr p) = p :=
    G.fiber _ _ (G.pr_sec _ hp.2) (by rw [G.pr_sec _ hp.2]; exact hp.1)
  simp only [mk, h, ↓reduceDIte]
  exact h.choose_spec

lemma mk_unique {p : G.Mt} (hp : G.pr p ∈ G.good) {γ : G.Γ} (h : γ • G.sec (G.pr p) = p) :
    mk G p = γ := by
  have h2 : (γ⁻¹ * mk G p) • G.sec (G.pr p) = G.sec (G.pr p) := by
    rw [mul_smul, mk_spec hp, inv_smul_eq_iff, h]
  have := G.deck_free _ _ h2
  rw [inv_mul_eq_one] at this
  exact this.symm

lemma mk_deck {p : G.Mt} (hp : G.pr p ∈ G.good) (γ : G.Γ) : mk G (γ • p) = γ * mk G p := by
  refine mk_unique (by rw [G.pr_deck]; exact hp) ?_
  rw [G.pr_deck, mul_smul, mk_spec hp]

lemma mk_smul {p : G.Mt} (hp : G.pr p ∈ G.good) (h : SL(2, ℝ)) :
    mk G (h • p) = mk G p * G.deckElt h (G.pr p) := by
  refine mk_unique (by rw [G.pr_smul]; exact (G.smul_mem_good_iff h _).2 hp) ?_
  rw [G.pr_smul, mul_smul, G.deckElt_spec h hp, G.deck_comm, mk_spec hp]

variable (G) in
/-- the harmonic coordinates of `𝓑` at the section point over `x` (tex 1645–1652) -/
noncomputable def frS (x : unitAreaLocus A) :
    (Fin (G.V.N - 2 + G.V.r) → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
  G.V.adapt.symm.toLinearMap ∘ₗ LinearMap.prod
    ((G.bframe (G.sec x)).mulVecLin ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.castAdd G.V.r))
    ((G.hs (G.sec x) * G.bframe (G.sec x)).mulVecLin ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.castAdd G.V.r) +
      LinearMap.funLeft ℝ ℝ (Fin.natAdd (G.V.N - 2)))

lemma frS_append (x : unitAreaLocus A) (α : Fin (G.V.N - 2) → ℝ) (z : Fin G.V.r → ℝ) :
    frS G x (Fin.append α z) = G.V.vec (G.bframe (G.sec x) *ᵥ α)
      (G.hs (G.sec x) *ᵥ (G.bframe (G.sec x) *ᵥ α) + z) := by
  have h1 : (LinearMap.funLeft ℝ ℝ (Fin.castAdd G.V.r)) (Fin.append α z) = α := by
    funext i; simp [LinearMap.funLeft_apply]
  have h2 : (LinearMap.funLeft ℝ ℝ (Fin.natAdd (G.V.N - 2))) (Fin.append α z) = z := by
    funext i; simp [LinearMap.funLeft_apply]
  simp only [frS, LinearMap.comp_apply, LinearMap.prod_apply, Function.prod, LinearMap.add_apply,
    h1, h2,
    Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, VModel.vec]
  rfl

variable (G) in
/-- **the marked frame of `𝓑` at a point `p` of the cover**: the harmonic frame at the section
point, carried to the marking of `p` -/
noncomputable def frV (p : G.Mt) : (Fin (G.V.N - 2 + G.V.r) → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
  (G.ρ (mk G p)).toLinearMap ∘ₗ frS G (G.pr p)

lemma frV_apply (p : G.Mt) (u : Fin (G.V.N - 2 + G.V.r) → ℝ) :
    frV G p u = G.ρ (mk G p) (frS G (G.pr p) u) := rfl

/-- **the cocycle is the flat transport read in the marked frames** (tex 1645–1652) -/
theorem frV_smul {p : G.Mt} (hp : G.pr p ∈ G.good) (h : SL(2, ℝ))
    (u : Fin (G.V.N - 2 + G.V.r) → ℝ) :
    frV G (h • p) (G.relCocycle.M h (G.pr p) *ᵥ u) = frV G p u := by
  have hu : u = Fin.append (fun i => u (Fin.castAdd G.V.r i))
      (fun i => u (Fin.natAdd (G.V.N - 2) i)) := (Fin.append_castAdd_natAdd (f := u)).symm
  set α := fun i => u (Fin.castAdd G.V.r i)
  set z := fun i => u (Fin.natAdd (G.V.N - 2) i)
  rw [hu, frV_apply, frV_apply, G.pr_smul]
  have h1 : G.relCocycle.M h (G.pr p) *ᵥ Fin.append α z =
      Fin.append (G.balCocycle h (G.pr p) *ᵥ α) (z + G.shearB h (G.pr p) *ᵥ α) := by
    rw [add_comm z]
    exact extMat_mulVec _ _ _ _
  rw [h1, frS_append, frS_append, ← G.transport_harmonic h hp, mk_smul hp]
  rw [← mul_apply_eq_comp, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]

/-- deck transformations act on the marked frames by the deck matrices -/
theorem frV_deck {p : G.Mt} (hp : G.pr p ∈ G.good) (γ : G.Γ) (u : Fin (G.V.N - 2 + G.V.r) → ℝ) :
    frV G (γ • p) u = G.ρ γ (frV G p u) := by
  rw [frV_apply, frV_apply, G.pr_deck, mk_deck hp, map_mul, mul_apply_eq_comp]

/-- the marked frame in harmonic coordinates at `p` itself -/
theorem frV_append {p : G.Mt} (hp : G.pr p ∈ G.good) (α : Fin (G.V.N - 2) → ℝ)
    (z : Fin G.V.r → ℝ) :
    frV G p (Fin.append α z) = G.V.vec (G.ρabs (mk G p) *ᵥ (G.bframe (G.sec (G.pr p)) *ᵥ α))
      (G.hs p *ᵥ (G.ρabs (mk G p) *ᵥ (G.bframe (G.sec (G.pr p)) *ᵥ α)) + z) := by
  rw [frV_apply, frS_append, G.ρ_vec_add, G.hs_deck_apply, mk_spec hp, Cover.vec_add_vec, add_zero]

/-- the absolute part of the marked frame is orthonormal for the Hodge norm at `p` -/
theorem quad_frV {p : G.Mt} (hp : G.pr p ∈ G.good) (α : Fin (G.V.N - 2) → ℝ)
    (z : Fin G.V.r → ℝ) : G.V.quad (G.hodgeG p) (frV G p (Fin.append α z)) = α ⬝ᵥ α := by
  have h := G.hodge_deck (mk G p) (G.sec (G.pr p)) (frS G (G.pr p) (Fin.append α z))
  rw [mk_spec hp] at h
  rw [frV_apply, h, frS_append, VModel.quad, VModel.absP_vec]
  have h1 := congrArg (fun M => α ⬝ᵥ (M *ᵥ α)) (G.bframe_orth (G.sec (G.pr p)))
  simp only [Matrix.one_mulVec] at h1
  rw [← h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _
    (Matrix.transpose _),
    Matrix.vecMul_transpose]

/-- the marked frame takes values in `𝓑_p = span(x, y)^⊥` -/
theorem frV_perp {p : G.Mt} (hp : G.pr p ∈ G.good) (u : Fin (G.V.N - 2 + G.V.r) → ℝ) :
    G.V.Ωf (G.dev p).1 (frV G p u) = 0 ∧ G.V.Ωf (G.dev p).2 (frV G p u) = 0 := by
  have hu : u = Fin.append (fun i => u (Fin.castAdd G.V.r i))
      (fun i => u (Fin.natAdd (G.V.N - 2) i)) := (Fin.append_castAdd_natAdd (f := u)).symm
  have h1 := G.bframe_perp (G.sec (G.pr p)) (fun i => u (Fin.castAdd G.V.r i))
  have h2 : G.dev p = (G.ρ (mk G p) (G.dev (G.sec (G.pr p))).1,
      G.ρ (mk G p) (G.dev (G.sec (G.pr p))).2) := by
    rw [← G.dev_deck, mk_spec hp]
  rw [h2, hu, frV_apply, G.ρ_symp, G.ρ_symp, frS_append, VModel.Ωf_apply, VModel.Ωf_apply,
    VModel.absP_vec]
  exact h1

theorem frV_injective {p : G.Mt} (hp : G.pr p ∈ G.good) : Function.Injective (frV G p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u h
  have hu : u = Fin.append (fun i => u (Fin.castAdd G.V.r i))
      (fun i => u (Fin.natAdd (G.V.N - 2) i)) := (Fin.append_castAdd_natAdd (f := u)).symm
  set α := fun i => u (Fin.castAdd G.V.r i)
  set z := fun i => u (Fin.natAdd (G.V.N - 2) i)
  have h1 := quad_frV hp α z
  rw [← hu, h, VModel.quad, map_zero, zero_dotProduct] at h1
  have hα : α = 0 := dotProduct_self_eq_zero.1 h1.symm
  rw [hu, frV_append hp, hα] at h
  have h2 := congrArg G.V.adapt h
  rw [Cover.adapt_vec, map_zero, Prod.mk_eq_zero, Matrix.mulVec_zero, Matrix.mulVec_zero,
    Matrix.mulVec_zero, zero_add] at h2
  rw [hu, hα, h2.2]
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp
  · simp

/-- the marked frame maps the kernel coordinates onto the kernel `K` -/
theorem frV_K {p : G.Mt} (hp : G.pr p ∈ G.good) :
    (Kspace (G.V.N - 2) G.V.r).map (frV G p) = G.V.K := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h1 : u = Fin.append 0 (fun i => u (Fin.natAdd (G.V.N - 2) i)) := by
      conv_lhs => rw [← Fin.append_castAdd_natAdd (f := u)]
      exact congrArg₂ Fin.append (funext fun i => (mem_Kspace_iff u).1 hu i) rfl
    rw [h1, frV_append hp]
    change G.V.absP _ = 0
    rw [VModel.absP_vec, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · intro hv
    refine ⟨Fin.append 0 (G.V.adapt v).2, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_Kspace_iff]
      intro i; simp
    · rw [frV_append hp, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add]
      have h2 : (G.V.adapt v).1 = 0 := hv
      rw [VModel.vec, LinearEquiv.symm_apply_eq]
      exact Prod.ext h2.symm rfl

/-! ### The chart with fixed tautological axes -/

variable (G) in
/-- the linear map `(u, s) ↦ frV p u + s₀ x_* + s₁ y` in the coordinates of the builder -/
noncomputable def mChartL {K : DiscreteConstants} (hd : K.d = G.V.dV)
    (e : Fin K.d ≃ Fin (G.V.N - 2 + G.V.r + 2)) (p : G.Mt) (xs : Fin G.V.dV → ℝ) :
    (Fin K.d → ℝ) →ₗ[ℝ] StageRelV6.En K.d :=
  (toE K.d).toLinearMap ∘ₗ (rowCastL G hd).toLinearMap ∘ₗ
    (frV G p ∘ₗ LinearMap.funLeft ℝ ℝ (fun i => e.symm (Fin.castAdd 2 i)) +
      ((LinearMap.proj (e.symm (Fin.natAdd _ 0))).smulRight xs +
        (LinearMap.proj (e.symm (Fin.natAdd _ 1))).smulRight (G.dev p).2))

lemma mChartL_aug {K : DiscreteConstants} (hd : K.d = G.V.dV)
    (e : Fin K.d ≃ Fin (G.V.N - 2 + G.V.r + 2)) (p : G.Mt) (xs : Fin G.V.dV → ℝ)
    (u : Fin (G.V.N - 2 + G.V.r) → ℝ) (s : Fin 2 → ℝ) :
    mChartL G hd e p xs (aug e u s) =
      WithLp.toLp 2 (rowCast G hd (frV G p u + (s 0 • xs + s 1 • (G.dev p).2))) := by
  have h1 : LinearMap.funLeft ℝ ℝ (fun i => e.symm (Fin.castAdd 2 i)) (aug e u s) = u := by
    funext i; simp [LinearMap.funLeft_apply, aug]
  have h2 : ∀ i : Fin 2, aug e u s (e.symm (Fin.natAdd _ i)) = s i := fun i => by simp [aug]
  simp only [mChartL, LinearMap.comp_apply, LinearMap.add_apply, h1, LinearMap.smulRight_apply,
    LinearMap.proj_apply, h2]
  rfl

lemma exists_aug {d k : ℕ} (e : Fin d ≃ Fin (k + 2)) (v : Fin d → ℝ) :
    ∃ u s, v = aug e u s := by
  refine ⟨fun i => v (e.symm (Fin.castAdd 2 i)), fun i => v (e.symm (Fin.natAdd k i)), ?_⟩
  funext i
  obtain ⟨j, rfl⟩ := e.symm.surjective i
  simp only [aug, Equiv.apply_symm_apply]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j <;> simp

lemma mChartL_injective {K : DiscreteConstants} (hd : K.d = G.V.dV)
    (e : Fin K.d ≃ Fin (G.V.N - 2 + G.V.r + 2)) {p : G.Mt} (hp : G.pr p ∈ G.good)
    {xs : Fin G.V.dV → ℝ} (hxs : G.V.Ωf (G.dev p).2 xs ≠ 0) :
    Function.Injective (mChartL G hd e p xs) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨u, s, rfl⟩ := exists_aug e v
  rw [mChartL_aug] at hv
  have h0 : frV G p u + (s 0 • xs + s 1 • (G.dev p).2) = 0 := by
    have h1 : (toE K.d) (rowCastL G hd (frV G p u + (s 0 • xs + s 1 • (G.dev p).2))) = 0 := hv
    exact (rowCastL G hd).map_eq_zero_iff.1 ((toE K.d).map_eq_zero_iff.1 h1)
  have h1 := congrArg (G.V.Ωf (G.dev p).2) h0
  rw [map_add, (frV_perp hp u).2, map_add, map_smul, map_smul, G.V.Ωf_self, smul_zero, add_zero,
    zero_add, map_zero, smul_eq_mul, mul_eq_zero, or_iff_left hxs] at h1
  have h2 := congrArg (G.V.Ωf (G.dev p).1) h0
  rw [h1, zero_smul, zero_add, map_add, (frV_perp hp u).1, map_smul, G.dev_area, zero_add,
    map_zero, smul_eq_mul, mul_one] at h2
  rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at h0
  have h3 : u = 0 := frV_injective hp (h0.trans (map_zero _).symm)
  have h4 : s = 0 := by funext i; fin_cases i; exacts [h1, h2]
  rw [h3, h4]
  funext i
  simp only [aug]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) (e i) <;> simp

variable (G) in
open Classical in
/-- **the period chart at a marked point `p` with fixed axes `x_*`, `y`** (`y` the second row of
`p`), see the module docstring; `Ω(y, x_*) ≠ 0` makes it an isomorphism (`mChart_aug`) -/
noncomputable def mChart {K : DiscreteConstants} (hd : K.d = G.V.dV)
    (e : Fin K.d ≃ Fin (G.V.N - 2 + G.V.r + 2)) (p : G.Mt) (xs : Fin G.V.dV → ℝ) :
    (Fin K.d → ℝ) ≃ₗ[ℝ] StageRelV6.En K.d :=
  if h : Function.Injective (mChartL G hd e p xs) then
    LinearMap.linearEquivOfInjective (mChartL G hd e p xs) h (by simp) else toE K.d

section Chart

variable {K : DiscreteConstants} (hd : K.d = G.V.dV) (e : Fin K.d ≃ Fin (G.V.N - 2 + G.V.r + 2))
  {p : G.Mt} (hp : G.pr p ∈ G.good) {xs : Fin G.V.dV → ℝ} (hxs : G.V.Ωf (G.dev p).2 xs ≠ 0)

include hp hxs

lemma mChart_apply (v : Fin K.d → ℝ) : mChart G hd e p xs v = mChartL G hd e p xs v := by
  simp only [mChart, mChartL_injective hd e hp hxs, ↓reduceDIte]
  rfl

theorem mChart_aug (u : Fin (G.V.N - 2 + G.V.r) → ℝ) (s : Fin 2 → ℝ) :
    mChart G hd e p xs (aug e u s) =
      WithLp.toLp 2 (rowCast G hd (frV G p u + (s 0 • xs + s 1 • (G.dev p).2))) := by
  rw [mChart_apply hd e hp hxs, mChartL_aug]

/-- **the chart maps the kernel coordinates onto `K`** -/
theorem mChart_K : (Kspace (G.V.N - 2) G.V.r).map
    ((mChart G hd e p xs).toLinearMap ∘ₗ Sat6RelGraph.augL e) = Kc G hd := by
  rw [Kc, ← frV_K hp, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun u => ?_
  change mChart G hd e p xs (aug e u 0) = _
  rw [mChart_aug hd e hp hxs, Pi.zero_apply, Pi.zero_apply, zero_smul, zero_smul, add_zero,
    add_zero]
  rfl

/-- **the charts are flat along horocycle arcs** (tex 4866–4876): the transport `M(u_σ) ⊕ 1` of the
coordinates is the identity of `V` -/
theorem mChart_smul (σ : ℝ) (v : Fin K.d → ℝ) :
    mChart G hd e (SL2.uSL σ • p) xs (blk e (G.relCocycle.M (SL2.uSL σ) (G.pr p)) *ᵥ v) =
      mChart G hd e p xs v := by
  obtain ⟨u, s, rfl⟩ := exists_aug e v
  have hp' : G.pr (SL2.uSL σ • p) ∈ G.good := by
    rw [G.pr_smul]; exact (G.smul_mem_good_iff _ _).2 hp
  have hy : (G.dev (SL2.uSL σ • p)).2 = (G.dev p).2 := by
    rw [G.dev_smul]; simp [SL2.uSL, SL2.u]
  rw [blk_mulVec_aug, mChart_aug hd e hp' (by rw [hy]; exact hxs), mChart_aug hd e hp hxs,
    frV_smul hp, hy]

/-- **the plane spanned by the image of a subspace of `𝓑` and the two axes** -/
theorem mem_mChart_plane (U : Submodule ℝ (Fin (G.V.N - 2 + G.V.r) → ℝ)) (v : StageRelV6.En K.d) :
    v ∈ (U.map (frV G p) ⊔ Submodule.span ℝ {xs, (G.dev p).2}).map
        ((toE K.d).toLinearMap ∘ₗ (rowCastL G hd).toLinearMap) ↔
      ∃ u ∈ U, ∃ s, v = mChart G hd e p xs (aug e u s) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ⟨u, hu, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨s0, s1, rfl⟩ := Submodule.mem_span_pair.1 hb
    refine ⟨u, hu, ![s0, s1], ?_⟩
    rw [mChart_aug hd e hp hxs]
    rfl
  · rintro ⟨u, hu, s, rfl⟩
    rw [mChart_aug hd e hp hxs]
    exact ⟨_, Submodule.add_mem_sup ⟨u, hu, rfl⟩
      (Submodule.mem_span_pair.2 ⟨s 0, s 1, rfl⟩), rfl⟩

end Chart

end Sat10Rel
end RationalBilliards
