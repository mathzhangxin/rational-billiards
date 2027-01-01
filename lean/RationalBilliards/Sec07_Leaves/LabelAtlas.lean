/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L716_FromBoxes
import RationalBilliards.Sec15_LShape.PolynomialZeroSets
import RationalBilliards.Sec08_Matching.ChartObjects

/-!
# Per-patch box bounds and plaque atlases that carry the label

Lemma 7.16, second half, with one margin for each box (`Box716.ae_eq_zero_of_box_bounds3`, tex
2638–2655); plaque atlases whose plaque datum contains the label of the point
(`PlaqueLabel.LabelAtlasL`, Definition 8.1, tex 2518–2520); the counting step of Theorem 1.3 from
Theorem 1.1 and [EMM15] (`count_tendsto_of_stratumG_at`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Box716

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

/-- **Lemma 7.16, second half, with one margin per box** (tex 2638–2655).  As
`ae_eq_zero_of_box_bounds2`, except that (7.6) is asked with a margin `δ i > 0` depending on the
box (`hbox`).  The paper uses one `δ` for the finitely many inner boxes covering a compact set of
high earlier mass; every compact part of `M` is covered by finitely many of the (relatively
open) inner boxes, so a margin per box is what the paper has.  Proof: rescale the multiplier
of box `i` by `δ i` and its length by `(δ i)⁻¹` (the product `Λ · ℓ` is unchanged), which turns (7.6) for box
`i` into (7.6) with margin `1`, and apply `ae_eq_zero_of_box_bounds2`. -/
theorem ae_eq_zero_of_box_bounds3 [T2Space Y] [OpensMeasurableSpace Y]
    (m : Measure Y) (hm : m univ ≤ 1) (T : ℕ → Y → Y) (hT : ∀ j, Measurable (T j))
    (F : Y → ℝ) (hF : ∀ y, 0 ≤ F y) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set Y, IsCompact K ∧ ∀ k, m {y | T (φ k) y ∉ K} ≤ ε)
    (inner outer : ℕ → Set Y) (M : Set Y) (hMc : IsClosed M)
    (hinF : FinCover M inner) (hio : ∀ i, inner i ⊆ outer i)
    (hout : ∀ i, MeasurableSet (outer i))
    (hM : ∀ j, m {y | T j y ∉ M} = 0)
    (Λ : ℕ → ℕ → Y → ℝ) (δ : ℕ → ℝ) (hδ : ∀ i, 0 < δ i)
    (hbox : ∀ j i (B : ℝ), (m.map (T j)) (inner i ∩ {x | B ≤ Λ j i x}) ≤
      ENNReal.ofReal (Real.exp (-δ i * B)) * (m.map (T j)) (outer i))
    (ℓ : ℕ → ℕ → Y → ℝ) (hℓm : ∀ j i, Measurable (ℓ j i)) (hℓpos : ∀ j i y, 0 < ℓ j i y)
    (hsame : ∀ j i, ∀ᵐ y ∂m, T j y ∈ inner i → Λ j i (T j y) * ℓ j i y = F y)
    (hlen : ∀ i, ∀ K : Set Y, IsCompact K → ∀ r : ℝ, 0 < r →
      ∀ᵐ y ∂m, ∀ᶠ j in atTop, T j y ∈ K → T j y ∈ outer i → ℓ j i y < r) :
    ∀ᵐ y ∂m, F y = 0 := by
  refine ae_eq_zero_of_box_bounds2 m hm T hT F hF φ hφ htight inner outer M hMc hinF hio hout
    hM (fun j i x => δ i * Λ j i x) one_pos (fun j i B => ?_)
    (fun j i y => ℓ j i y / δ i) (fun j i => (hℓm j i).div_const _)
    (fun j i y => div_pos (hℓpos j i y) (hδ i)) (fun j i => ?_) (fun i K hK r hr => ?_)
  · have hset : inner i ∩ {x | B ≤ δ i * Λ j i x} = inner i ∩ {x | B / δ i ≤ Λ j i x} := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq]
      rw [div_le_iff₀' (hδ i)]
    rw [hset]
    refine (hbox j i (B / δ i)).trans (le_of_eq ?_)
    congr 3
    field_simp [(hδ i).ne']
  · filter_upwards [hsame j i] with y hy hin
    rw [← hy hin]
    field_simp [(hδ i).ne']
  · filter_upwards [hlen i K hK (r * δ i) (mul_pos hr (hδ i))] with y hy
    filter_upwards [hy] with j hj hK' hO
    rw [div_lt_iff₀ (hδ i)]
    exact hj hK' hO

end Box716
end RationalBilliards

namespace RationalBilliards
namespace PlaqueLabel

open Dynamics Moduli Thm18 StratumCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **A per-label plaque atlas whose plaque datum carries its label** (Definition 8.1: "The plaque
label `a` of a point consists of its projected flag data, its second row `y`, its label `η`, its
marked component, and the plane `D`", tex 2518–2520). The fields are those of `LabelAtlas` (classes
and quotes there) except:
* `lbl, hlbl` (D): the label `η` is a **component of the plaque datum** ("its label `η`"), a
  measurable function of it.  In `LabelAtlas` the label of a plaque datum was read at its base
  point `x_*(a)` (section coordinate `0`); the paper's `x_*(a)` is only an affine base point
  ("`x = x_*(a) + L 𝖴(a) z` … All frame choices and `x_*(a)` are functions of the plaque label
  `a`", tex 2963–2967) and need not carry the label `η`, so that reading could be filled only
  degenerately or through a non-Borel selection;
* `hrd_lbl` (D): the plaque datum read at a point of a complete component carries the label of
  that point ("The plaque label `a` of a point consists of … its label `η`");
* `hLrange` (D): the plaque is a coset of the stage plane of **its own label** `lbl a` in its own
  component ("`W = D ∩ y^⊥`", tex 2497; "`𝖴(a)` an isometric frame of `D ∩ y^⊥`", tex 2964),
  whenever that plane has the dimension `p` of the atlas ("`p = dim D - 1`", tex 2964). -/
structure LabelAtlasL (G : Cover (g := g) (κ := κ) μ)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ))
    (p : ℕ) where
  𝒜 : Type
  [m𝒜 : MeasurableSpace 𝒜]
  [t𝒜 : TopologicalSpace 𝒜]
  [p𝒜 : PolishSpace 𝒜]
  [b𝒜 : BorelSpace 𝒜]
  [n𝒜 : Nonempty 𝒜]
  cmp : 𝒜 → G.Cmp
  hcmp : Measurable cmp
  w₀ : 𝒜 → Fin (G.V.dV - 1) → ℝ
  Lsec : 𝒜 → (Fin p → ℝ) →ₗ[ℝ] (Fin (G.V.dV - 1) → ℝ)
  hLinj : ∀ a, Function.Injective (Lsec a)
  hev : Measurable fun y : 𝒜 × (Fin p → ℝ) => G.Φ (cmp y.1) (w₀ y.1 + Lsec y.1 y.2)
  rd : G.Mt → 𝒜 × (Fin p → ℝ)
  hrd : Measurable rd
  hrd_ev : ∀ q, G.comp q ∈ G.completeC →
    cmp (rd q).1 = G.comp q ∧ G.Φ (cmp (rd q).1) (w₀ (rd q).1 + Lsec (rd q).1 (rd q).2) = q
  out : 𝒜 × (Fin p → ℝ)
  hout : cmp out.1 ∉ G.completeC
  lbl : 𝒜 → Measure (unitAreaLocus A)
  hlbl : Measurable lbl
  hrd_lbl : ∀ q, G.comp q ∈ G.completeC → lbl (rd q).1 = lab (G.pr q)
  hLrange : ∀ a, Module.finrank ℝ (Wst (lbl a) (cmp a)) = p →
    LinearMap.range (Lsec a) = Wst (lbl a) (cmp a)

attribute [instance] LabelAtlasL.m𝒜 LabelAtlasL.t𝒜 LabelAtlasL.p𝒜 LabelAtlasL.b𝒜
  LabelAtlasL.n𝒜

namespace LabelAtlasL

variable {G : Cover (g := g) (κ := κ) μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (LA : LabelAtlasL G lab Wst p)

/-- **The atlas as a `StratumCharts.PlaqueAtlas`** (same data; the builders see these plaques). -/
def toPlaqueAtlas (Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ) := fun _ => ⊤) :
    PlaqueAtlas G Wf p where
  𝒜 := LA.𝒜
  cmp := LA.cmp
  hcmp := LA.hcmp
  w₀ := LA.w₀
  Lsec := LA.Lsec
  hLinj := LA.hLinj
  hev := LA.hev
  rd := LA.rd
  hrd := LA.hrd
  hrd_ev := LA.hrd_ev
  out := LA.out
  hout := LA.hout

open Classical in
/-- the earlier point of a source at time `-j` (as `StratumCharts.PlaqueAtlas.earlyPt`) -/
noncomputable def earlyPt (j : ℕ) (ω : unitAreaLocus A) : LA.𝒜 × (Fin p → ℝ) :=
  if ω ∈ goodAt G j then LA.rd (G.sec (SL2.aSL (-(j : ℝ)) • ω)) else LA.out

theorem toPlaqueAtlas_earlyPt (Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)) (j : ℕ) :
    (LA.toPlaqueAtlas Wf).earlyPt j = LA.earlyPt j := rfl

/-- **The label of the earlier plaque** of a good source is the label of `a_{-j} ω`. -/
theorem lbl_earlyPt {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ goodAt G j) :
    LA.lbl (LA.earlyPt j ω).1 = lab (SL2.aSL (-(j : ℝ)) • ω) := by
  classical
  simp only [earlyPt, h, ↓reduceIte]
  rw [LA.hrd_lbl _ h.2, G.pr_sec _ ((G.smul_mem_support_iff _ _).2 h.1)]

end LabelAtlasL

end PlaqueLabel
end RationalBilliards

namespace RationalBilliards

open Real Squeeze PolyNull
open scoped Manifold

section CoverAt

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]

/-- **Theorem 1.3 in situations (a) and (b), from Theorem 1.1 and [EMM15, Thm 2.1] at the
presented stratum only**. The proof uses Theorem 1.1 (`h11`) and the orbit closure theorem (`h21`)
only for the stratum `X` of the presentation `I`. -/
theorem count_tendsto_of_stratumG_at {A : X → ℝ} [hS : IsAbelianStratum g κ A]
    (h11 : ∀ (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
      (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ),
      ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ →
      μ.support = closure (MulAction.orbit SL(2, ℝ) x₀) →
      Tendsto (fun t : ℝ => circleProb t x₀) atTop
        (𝓝 (⟨μ, hμ.isProbabilityMeasure⟩ : ProbabilityMeasure (unitAreaLocus A))))
    (h21 : ∀ x₀ : unitAreaLocus A, ∃ μ : Measure (unitAreaLocus A),
      IsAffineInvariantMeasure (abelianPeriodDim g m) A μ ∧
        ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ ∧
        μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (h22 : NRW20Thm22) (hVo : Vo03Thm13) {ι : Type*} [Finite ι] (P : PolySystem ι)
    (I : StratumCylindersG (g := g) (κ := κ) P A) :
    ∃ c, 0 < c ∧ Tendsto (fun L => (P.count L : ℝ) / L ^ 2) atTop (𝓝 c) := by
  obtain ⟨μ, hμ, herg, hsupp⟩ := h21 I.x₀
  have hlim := h11 I.x₀ μ hμ herg hsupp
  have hsupp' : μ.support = I.M := hsupp
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) μ := hμ.smulInvariantMeasure_sl2
  have hx₀M := I.x₀_mem_M
  have hΞ'smul : ∀ z ∈ I.M, ∀ g' : SL(2, ℝ),
      I.Ξ' (g' • z) = ENNReal.ofReal (xi fun i => matAct g' (I.vec z i)) := fun z hz g' => by
    rw [I.Ξ'_eq (I.smul_mem_M hz g')]; exact I.Ξ_smul z hz g'
  have hequiv : ∀ t θ : ℝ, I.Ξ' ((SL2.aSL t * SL2.rSL θ) • I.x₀) =
      ENNReal.ofReal (xi fun i => aAct t (Complex.exp (θ * Complex.I) * I.vec I.x₀ i)) := by
    intro t θ
    rw [hΞ'smul _ hx₀M]
    simp only [matAct_circle]
  obtain ⟨R, K, hK, hcharge⟩ := I.charge
  have hcharge' : ∀ z ∈ I.M, I.Ξ' z ≤
      K * ((saddleHol (I.𝔐.α (z : X)) ∩ Metric.closedBall 0 R).encard : ℝ≥0∞) := fun z hz => by
    rw [I.Ξ'_eq hz]; exact hcharge z hz
  obtain ⟨C, hC, hmom⟩ := circle_moment_of_charge h22 I.hg I.hκ I.𝔐 I.x₀ I.Ξ' I.measurable_Ξ' R K
    hK hcharge'
  have hmM : μ I.Mᶜ = 0 := by rw [← hsupp']; exact Measure.measure_compl_support
  obtain ⟨hI, hT⟩ := count_tendsto_of_circle_limit_within I.x₀ ⟨μ, hμ.isProbabilityMeasure⟩ hlim
    I.M I.isClosed_M (fun g' => I.smul_mem_M hx₀M g') hmM
    (I.vec I.x₀) (I.vec_ne _) (I.vec_fin _ hx₀M) I.Ξ' I.measurable_Ξ'
    (I.ae_continuousWithinAt μ hμ hsupp') hequiv (p := 6 / 5) (by norm_num) hC hmom
  have h0 : ∫⁻ z, I.Ξ' z ∂μ ≠ 0 :=
    lintegral_ne_zero_of_cylinders μ _ hsupp I.Cyl I.vec I.vec_ne I.vec_fin I.Ξ' I.measurable_Ξ'
      hΞ'smul fun z hz => I.cyl_of_geodesic z hz (hVo g m κ X A I.hg I.hκ I.𝔐 z)
  have hI' : ∫⁻ z, I.Ξ' z ∂μ ≠ ⊤ := hI
  have hcount : ∀ L, (P.count L : ℝ) = count (I.vec I.x₀) (I.s * L) := by
    intro L
    unfold PolySystem.count count
    congr 1
    have himg : I.fam '' P.familiesUpTo L = {i | ‖I.vec I.x₀ i‖ ≤ I.s * L} := by
      ext i
      constructor
      · rintro ⟨F, hF, rfl⟩
        exact (I.fam_len F L).1 hF
      · intro hi
        refine ⟨I.fam.symm i, (I.fam_len _ L).2 ?_, I.fam.apply_symm_apply i⟩
        rw [I.fam.apply_symm_apply]
        exact hi
    rw [← himg, Set.ncard_image_of_injective _ I.fam.injective]
  refine ⟨I.s ^ 2 * (π * (∫⁻ z, I.Ξ' z ∂μ).toReal), ?_, ?_⟩
  · have := ENNReal.toReal_pos h0 hI'
    have := I.s_pos
    positivity
  · refine (tendsto_comp_mul_div_sq I.s_pos hT).congr fun L => ?_
    rw [hcount]

end CoverAt

end RationalBilliards

namespace RationalBilliards
namespace StageChartsV2

open Dynamics Moduli Thm18 StratumSkel StratumDisc StratumDisc2 StratumCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- the index of the cell of `t` when `[0, 1)` is cut into `N + 1` equal intervals
(`⌊(N + 1) t⌋`, clamped to `N` outside `[0, 1)`) -/
noncomputable def cubeCell (N : ℕ) (t : ℝ) : Fin (N + 1) :=
  ⟨min N ⌊((N : ℝ) + 1) * t⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- on `[0, 1)` the cell index is `⌊(N + 1) t⌋`, i.e. `t` lies in the `c`-th of the `N + 1`
equal intervals, `c / (N + 1) ≤ t < (c + 1) / (N + 1)` -/
theorem cubeCell_val {N : ℕ} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ((cubeCell N t : Fin (N + 1)) : ℕ) = ⌊((N : ℝ) + 1) * t⌋₊ := by
  have h1 : ((N : ℝ) + 1) * t < (N : ℝ) + 1 := by
    have : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    nlinarith [ht.2]
  have h2 : ⌊((N : ℝ) + 1) * t⌋₊ ≤ N := by
    have h0 : (0 : ℝ) ≤ ((N : ℝ) + 1) * t := mul_nonneg (by positivity) ht.1
    have h3 : ⌊((N : ℝ) + 1) * t⌋₊ < N + 1 := (Nat.floor_lt h0).2 (by push_cast; exact h1)
    omega
  exact min_eq_right h2

end StageChartsV2
end RationalBilliards
