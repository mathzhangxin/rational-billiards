/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.GridFromCoding
import RationalBilliards.Sec09_Counting.SkeletonOnAtlas

/-!
# The bounds behind the initial cells of the mixed case

Paper, tex 3943–3947 ("At a first visit of index `l`, send the initial cells outright … The
plane depths are `O(l+1)` on the compact bounds, including in the mixed case"), 4137–4146.

* `InitBd`: over the retained earlier points and the retained sources the transport from the
  terminal point to the visit `j` and its inverse are bounded by `c e^j`, and the second row of the
  earlier point is bounded; `exists_initBd`: proved for a retained set over regular points and
  sources in a compact set;
* `termVec_zero`: the transport of the mixed vector for the visit `0` is the identity;
* `alpha_bounds`: **`e^{-j} ≪ |α_j| ≪ e^j`** (the depth of the plane `D̄` is `O(j+1)`), from the
  definition of `α p̂` at the visit and the truncations at the terminal point (tex 4140–4142).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat13Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  Sat10Inc StratumCharts MixedCase Sat12Mix StageChartsV2 Sat11Com StageGoodBlocks StageIncV3
  ExperimentCore DiscreteAssembly Sat9Box StageDiscV7 GeomAtlas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- **the bounds of the retained visits against the terminal point** (tex 3721–3723, 4062–4063) -/
def InitBd {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {p : ℕ} (P : PlaqueAtlas G Wf p) (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
    (Gs : Set (unitAreaLocus A)) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ (j : ℕ), ∀ ω ∈ Gs, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
    PlaqueAtlasT.earlyPt P j ω ∈ Kr →
      (∀ v, eucl (G.ρ (γret G j ω) v) ≤ c * Real.exp j * eucl v ∧
        eucl v ≤ c * Real.exp j * eucl (G.ρ (γret G j ω) v)) ∧
      eucl (rows G j ω).2 ≤ c

theorem InitBd.mono {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas G Wf p}
    {Kr Kr' : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Gs Gs' : Set (unitAreaLocus A)} {c : ℝ}
    (h : InitBd P Kr Gs c) (hK : Kr' ⊆ Kr) (hG : Gs' ⊆ Gs) : InitBd P Kr' Gs' c :=
  ⟨h.1, fun j ω hω hh hk => h.2 j ω (hG hω) hh (hK hk)⟩

/-- constants with a given dimension (only `d` is used) -/
noncomputable def dumK (d : ℕ) : DiscreteConstants where
  d := d
  m := 0
  B := 0
  q := 0
  ρb := 1
  a₀ := 1 / 4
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

/-- **The bounds `InitBd` for a retained set over regular points and sources in a compact set** -/
theorem exists_initBd (GD : GeomData I) (hlb : SysLB 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKr : RetReg P Kr) {Cs : Set (unitAreaLocus A)}
    (hCs : IsCompact Cs) : ∃ c, InitBd P Kr Cs c := by
  obtain ⟨C₀, hC₀, h⟩ := hKr.retBase.base
  obtain ⟨L, hL, hsec⟩ := GD.sec_bdd (C₀ ∪ Cs) (hC₀.union hCs)
  obtain ⟨C, hC, hT⟩ := exists_transport hlb I.G I.shear hL
  obtain ⟨Rb, hRb, hrow⟩ := Sat12Disc.exists_rowBd hKr
  set c := max (max 1 (Real.sqrt (I.G.V.dV * C))) Rb with hc
  refine ⟨c, (hRb.trans (le_max_right _ _)), fun j ω hω hh hk => ⟨fun v => ?_,
    ((hrow j ω hh hk).2).trans (le_max_right _ _)⟩⟩
  have hωs : ω ∈ μ.support := ((P.earlyPt_mem_iff j ω).1 hh.2).1
  have h0 : I.G.sec (SL2.aSL (-((0 : ℕ) : ℝ)) • ω) ∈ L := by
    have e : SL2.aSL (-((0 : ℕ) : ℝ)) • ω = ω := by simp [SL2.aSL_zero]
    rw [e]; exact hsec ω (Or.inr hω) hωs
  have hj : I.G.sec (SL2.aSL (-((0 + j : ℕ) : ℝ)) • ω) ∈ L := by
    rw [zero_add]
    exact hsec _ (Or.inl (h j ω hh hk)) ((I.G.smul_mem_support_iff _ _).2 hωs)
  obtain ⟨K, hd⟩ : ∃ K : DiscreteConstants, K.d = I.G.V.dV := ⟨dumK I.G.V.dV, rfl⟩
  have hb := flatCast_bound hd
    ⟨hC, fun t ht z hz γ hγ v => hT t ht z hz γ (Or.inl hγ) v⟩
    ((le_max_left _ _).trans (le_max_left _ _) : (1 : ℝ) ≤ c)
    ((le_max_right _ _).trans (le_max_left _ _)) h0 hj (rowCast I.G hd v)
  have h1 := norm_pair (hRb.trans (le_max_right _ _)) hb
  rw [flatCast_mulVec, eucl_rowCast7, eucl_rowCast7, zero_add, γint_zero] at h1
  exact h1

/-- **the first matrix by continuation** (tex 3943–3945): the sources of `Gs` have a patch `tp < n`
and a bounded terminal second row, and two sources of one patch whose terminal second rows are
within `cr e^{-2l}` and that both hit at the visit `l` over `Kr` have the same deck element at `l`
-/
def InitCont {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {p : ℕ} (P : PlaqueAtlas G Wf p) (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
    (Gs : Set (unitAreaLocus A)) (n : ℕ) (tp : unitAreaLocus A → ℕ) (cr R : ℝ) : Prop :=
  0 < cr ∧ (∀ ω ∈ Gs, ω ∈ G.good → tp ω < n ∧ eucl (G.dev (G.sec ω)).2 ≤ R) ∧
    ∀ (l : ℕ), ∀ ω ∈ Gs, ∀ ω' ∈ Gs, ω ∈ G.good → ω' ∈ G.good →
      PlaqueAtlasT.earlyPt P l ω ∈ PlaqueAtlasT.hitReg P l → PlaqueAtlasT.earlyPt P l ω ∈ Kr →
      PlaqueAtlasT.earlyPt P l ω' ∈ PlaqueAtlasT.hitReg P l → PlaqueAtlasT.earlyPt P l ω' ∈ Kr →
      tp ω = tp ω' → (∀ i, |(G.dev (G.sec ω)).2 i - (G.dev (G.sec ω')).2 i| ≤
        cr * Real.exp (-(2 * l))) → γret G l ω = γret G l ω'

theorem InitCont.mono {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas G Wf p}
    {Kr Kr' : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {Gs Gs' : Set (unitAreaLocus A)} {n : ℕ}
    {tp : unitAreaLocus A → ℕ} {cr R : ℝ} (h : InitCont P Kr Gs n tp cr R) (hK : Kr' ⊆ Kr)
    (hG : Gs' ⊆ Gs) : InitCont P Kr' Gs' n tp cr R :=
  ⟨h.1, fun ω hω => h.2.1 ω (hG hω), fun l ω hω ω' hω' hg hg' h1 h2 h3 h4 =>
    h.2.2 l ω (hG hω) ω' (hG hω') hg hg' h1 (hK h2) h3 (hK h4)⟩

/-- **the transport of the mixed vector for the visit `0` is the identity** -/
theorem termVec_zero (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Dl : Lbl I → I.CoordData dw dq) {dq' : ℕ} (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
    (ω : unitAreaLocus A) : TermVec lab Dl Dq 0 ω ∧ secAtJ I.G 0 ω = I.G.sec ω := by
  have h1 : γret I.G 0 ω = 1 := by
    have h := γret_cocycle I.G 0 0 ω
    rw [γint_zero] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  have h2 : secAtJ I.G 0 ω = I.G.sec ω := by simp [secAtJ, SL2.aSL_zero]
  have h3 : ∀ v, I.G.ρ (γret I.G 0 ω)⁻¹ v = v := fun v => by rw [h1, inv_one, map_one]; rfl
  refine ⟨⟨fun u => ?_, 1, abs_one, ?_, ?_⟩, h2⟩
  · rw [h3, h2]; exact ⟨u, rfl⟩
  · rw [h3, h2, one_smul, sub_self]; exact Submodule.zero_mem _
  · rw [h2, one_smul]

lemma AlphaPin.mono {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {q : I.G.Mt}
    {p : Fin I.G.V.dV → ℝ} {α C C' : ℝ} (H : AlphaPin lab Dl Dq q p α C) (h : C ≤ C') :
    AlphaPin lab Dl Dq q p α C' :=
  ⟨H.hα0, H.hmix, H.up.trans h, fun k hk u =>
    (H.low k hk u).trans (mul_le_mul_of_nonneg_right h (eucl_nonneg _))⟩

/-- **`e^{-j} ≪ |α_j| ≪ e^j`** (tex 3947: "The plane depths are `O(l+1)` on the compact bounds,
including in the mixed case"): the ratio of `α` between the terminal point, where `α = 1` for the
truncated vector `p₀` (tex 4140–4142), and the visit `j` -/
theorem alpha_bounds {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {j : ℕ}
    {ω : unitAreaLocus A} {p p₀ : Fin I.G.V.dV → ℝ} {α C C' c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (H₀ : AlphaPin lab Dl Dq (I.G.sec ω) p₀ 1 C')
    (H : AlphaPin lab Dl Dq (secAtJ I.G j ω) p α C) (ht : TermVec lab Dl Dq j ω)
    (hi : Function.Injective (planeAt lab Dl (secAtJ I.G j ω)).mulVec)
    (hn : ∀ v, eucl (I.G.ρ (γret I.G j ω) v) ≤ c * Real.exp j * eucl v ∧
      eucl v ≤ c * Real.exp j * eucl (I.G.ρ (γret I.G j ω) v)) :
    |α| ≤ max C C' ^ 2 * c * Real.exp j ∧ 1 ≤ max C C' ^ 2 * c * Real.exp j * |α| := by
  -- the frame of `W` at the terminal point is injective: its range contains an image of the frame
  -- at the visit `j`
  have hi₀ : Function.Injective (planeAt lab Dl (I.G.sec ω)).mulVec := by
    set F := (planeAt lab Dl (I.G.sec ω)).mulVecLin with hF
    have h1 : (LinearMap.range (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin).map
        (I.G.ρ (γret I.G j ω)⁻¹).toLinearMap ≤ LinearMap.range F := by
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ht.plane u
    have h2 := Submodule.finrank_mono h1
    rw [LinearEquiv.finrank_map_eq (I.G.ρ (γret I.G j ω)⁻¹), LinearMap.finrank_range_of_inj
      (f := (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin) hi, Module.finrank_fin_fun] at h2
    have h3 := LinearMap.finrank_range_add_finrank_ker F
    rw [Module.finrank_fin_fun] at h3
    have h4 : Module.finrank ℝ (LinearMap.ker F) = 0 := by omega
    exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h4)
  obtain ⟨h0, e0⟩ := termVec_zero lab Dl Dq ω
  rw [← e0] at H₀ hi₀
  have h := (H₀.mono (le_max_right C C')).ratio (hC.trans (le_max_left _ _))
    (mul_nonneg hc (Real.exp_pos (j : ℝ)).le) (H.mono (le_max_left C C')) h0 ht hi₀ hi
    (fun v => by rw [γint_zero]; exact (hn v).1) fun v => by rw [γint_zero]; exact (hn v).2
  rw [abs_one, mul_one, ← mul_assoc] at h
  exact h

end Sat13Mix
end RationalBilliards
