/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.StarNormStratum
import RationalBilliards.Strata.NaturalChartsSystole
import RationalBilliards.Hodge.EnergyBounds
import RationalBilliards.Strata.FlatAreaAffine
import RationalBilliards.Hodge.EnergyZero

/-!
# Lemma 5.2, the shear bound (5.2)

The proof of tex 1660–1697 in three parts: the zeros of a surface are joined by paths of length
`O(r_Z^{-1})` (tex 1661–1671); the period of a harmonic form along a path is at most the length
times the size of the form (tex 1673–1685); the two representatives of a class differ by the shear
(tex 1687–1692). `HarmPeriods.shear` is (5.2), from the bounds on one surface.
-/

open MeasureTheory Set Matrix
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat11Top

open Dynamics

set_option linter.unusedSectionVars false

open Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **The harmonic splitting of the marked cover through periods on the surfaces** (tex 1645–1649:
"We use the harmonic splitting obtained by integrating the harmonic representative over relative
paths").  `D = 2g + m - 1` is the dimension of `H¹(S, Σ; ℝ)`.  See the head of the file: the
data are the paper's; no step of the proof of Lemma 5.2 is a field. -/
structure HarmData (𝔐 : SurfaceModel g κ A) (V : VModel) {Mt : Type} [MulAction SL(2, ℝ) Mt]
    (pr : Mt → unitAreaLocus A) (dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ))
    (hs : Mt → Matrix (Fin V.r) (Fin V.N) ℝ) (hodgeG : Mt → Matrix (Fin V.N) (Fin V.N) ℝ) where
  /-- (D) the inclusion of the row tangent space `V` into `H¹(S, Σ; ℝ)`, in the marking (tex
  766–772, 2202–2203) -/
  inc : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)
  /-- (D) the coboundary: functions on the labelled zeros to relative classes; its image is the
  full relative kernel `K_all` (tex 782, 986, 1649–1650) -/
  kap : (Fin m → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)
  /-- (D) the pairing of a relative class with a relative path of the surface `α(pr p)`, in the
  marking `p` -/
  ev : Mt → (ℝ → 𝔐.S₀) → (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ
  /-- (D) the relative class of the harmonic representative of the absolute class `a` at `p` (tex
  1645–1646) -/
  harm : Mt → (Fin V.N → ℝ) → (Fin (abelianPeriodDim g m) → ℝ)
  /-- (C) the kernel coordinate: a linear map that reads the coordinate `z` on `V` and vanishes on a
  flat complement of `K` in the full kernel (docstring of `Cover.hs`; tex 1782–1784) -/
  prK : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin V.r → ℝ)
  /-- (D) the periods of the surface are the developed rows (tex 753–769) -/
  ev_dev : ∀ p i j γ, IsRelPath 𝔐.p₀ κ i j γ →
    (⟨ev p γ (inc (dev p).1), ev p γ (inc (dev p).2)⟩ : ℂ) = (𝔐.α (pr p)).pathPeriod γ
  /-- (D) `K = ker π`: a vector of `V` lies in the full kernel exactly when its absolute coordinate
  is zero (tex 770–772, 1649–1650) -/
  inc_K_iff : ∀ a z, (∃ f, inc (V.vec a z) = kap f) ↔ a = 0
  /-- (D) a relative class is its values on relative paths: `H¹(S, Σ; ℝ) = Hom(H₁(S, Σ), ℝ)` (tex
  753–757, 1645–1649), and the arcs between zeros generate `H₁(S, Σ)` (there is a zero, as
  `2 ≤ g`). -/
  ev_inj : ∀ p c, (∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → ev p γ c = 0) → c = 0
  /-- (G) a class of the kernel takes on a path from the zero `i` to the zero `j` the value
  `f j - f i`, whatever the path and the marking: "The kernel `K` is fixed in the labelled frames"
  (tex 782, 986) -/
  ev_kap : ∀ p i j γ, IsRelPath 𝔐.p₀ κ i j γ → ∀ f, ev p γ (kap f) = f j - f i
  /-- (G) in the marked cover the transport is the identity (tex 989–990, 1647–1649): the marking of
  `h • p` is that of `p` carried by a marked equivalence `(S₀, α(h x)) → (S₀, h α(x))`, a
  homeomorphism that is affine in the flat structures and `C¹` off the zeros -/
  ev_smul : ∀ (h : SL(2, ℝ)) (p : Mt), ∃ φ,
    IsMarkedLinear (𝔐.α (pr p)) (𝔐.α (pr (h • p))) h φ ∧
      ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → ev (h • p) γ = ev p (φ ∘ γ)
  /-- (D) **`harm p a` is the relative class of the harmonic form of absolute class `a`**: the only
  relative class whose absolute part is `a` and whose periods are the real parts of those of a
  holomorphic form of the surface (tex 1645–1646; the Hodge theorem, with uniqueness) -/
  harm_spec : ∀ p a c, c = harm p a ↔ (∃ f, c - inc (V.vec a 0) = kap f) ∧
    ∃ ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts,
      (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts
        ϑ x) ∧
      ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → ev p γ c = (formPeriod (𝔐.α (pr p)) ϑ γ).re
  /-- (C) `prK` reads the kernel coordinate on `V` -/
  prK_inc : ∀ a z, prK (inc (V.vec a z)) = z
  /-- (D) the splitting `hs` of the cover is the kernel coordinate of the harmonic representative -/
  hs_eq : ∀ p a, hs p *ᵥ a = prK (harm p a)
  /-- (D) **the Hodge norm** of an absolute class is the `L²` norm of its harmonic representative
  (tex 799–807, 1673, 1679; normalized so that `Re ω` has norm one in area one, tex 806–807).  It
  is the definition of the matrix `G`, a datum of the cover: the field determines it. A holomorphic
  form `ϑ` whose real part has the relative class `harm p a` has energy `(i/2) ∫ ϑ ∧ ϑ̄ = a · G a`,
  for the matrix `G` of the Hodge norm -/
  energy : ∀ p a (ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts),
    (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts ϑ x) →
    (∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
      ev p γ (harm p a) = (formPeriod (𝔐.α (pr p)) ϑ γ).re) →
    Sat13.energy (𝔐.α (pr p)) ϑ = ENNReal.ofReal (a ⬝ᵥ (hodgeG p *ᵥ a))

/-- `HarmData` for the objects of a marked cover `G`.  The structure does not mention the frames of
`G`, so that these can be constructed from it (`MarkedCover/MarkedCover.lean`) -/
abbrev HarmPeriods (𝔐 : SurfaceModel g κ A) (G : Cover (g := g) (κ := κ) μ) :=
  HarmData 𝔐 G.V G.pr G.dev G.hs G.hodgeG

namespace HarmData

variable {𝔐 : SurfaceModel g κ A} {V : VModel} {Mt : Type} [MulAction SL(2, ℝ) Mt]
  {pr : Mt → unitAreaLocus A} {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)}
  {hs : Mt → Matrix (Fin V.r) (Fin V.N) ℝ} {hodgeG : Mt → Matrix (Fin V.N) (Fin V.N) ℝ}
  (P : HarmData 𝔐 V pr dev hs hodgeG)

/-- `K = ker π` lies in the full kernel (tex 770–772, 1649–1650) -/
theorem inc_K (z : Fin V.r → ℝ) : ∃ f, P.inc (V.vec 0 z) = P.kap f := (P.inc_K_iff 0 z).2 rfl

include P in
/-- a constant function on the zeros has coboundary zero -/
theorem kap_one (p : Mt) : P.kap (fun _ => 1) = 0 :=
  P.ev_inj p _ fun i j γ hγ => by rw [P.ev_kap p i j γ hγ, sub_self]

include P in
/-- **The Hodge norm is a norm** (tex 799–800): the energy of a harmonic representative is zero
only for the zero class. -/
theorem hodge_pos (hsym : ∀ p, (hodgeG p)ᵀ = hodgeG p) (p : Mt) : (hodgeG p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun a ha => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsym p
  rw [star_trivial]
  by_contra hneg
  obtain ⟨⟨f, hf⟩, ϑ, h1, h2⟩ := (P.harm_spec p a _).1 rfl
  have h3 := P.energy p a ϑ h1 h2
  rw [ENNReal.ofReal_eq_zero.2 (not_lt.1 hneg)] at h3
  have h4 : P.harm p a = 0 := P.ev_inj p _ fun i j γ hγ => by
    rw [h2 i j γ hγ, Sat15.formPeriod_eq_zero_of_energy h1 h3 hγ, Complex.zero_re]
  refine ha ((P.inc_K_iff a 0).1 ⟨-f, ?_⟩)
  rw [map_neg, ← hf, h4]; abel

/-- the surfaces of the unit area locus have flat area `(i/2) ∫ ω ∧ ω̄` one (tex 753–757, 776,
1661–1671): the last clause of the class of strata. -/
theorem area (𝔐 : SurfaceModel g κ A) (x : unitAreaLocus A) :
    Sat13.energy (𝔐.α x) (𝔐.α x).ω ≤ 1 := (Sat13.flatArea_unit 𝔐 x).le

/-- a vector of `V` whose periods are the real parts of those of a holomorphic form is the harmonic
representative of its absolute class -/
lemma harm_of_form (q : Mt) (v : Fin V.dV → ℝ)
    (ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr q)).complexCharts)
    (hϑ : ∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _
      (𝔐.α (pr q)).complexCharts ϑ x)
    (hv : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
      P.ev q γ (P.inc v) = (formPeriod (𝔐.α (pr q)) ϑ γ).re) :
    P.inc v = P.harm q (V.absP v) := by
  refine (P.harm_spec q _ _).2 ⟨?_, ϑ, hϑ, hv⟩
  obtain ⟨f, hf⟩ := P.inc_K (V.adapt v).2
  refine ⟨f, ?_⟩
  rw [← hf, ← map_sub]
  congr 1
  refine V.adapt.injective ?_
  rw [map_sub]
  ext <;> simp [VModel.absP, VModel.vec]

/-- the periods of a multiple of a form -/
lemma formPeriod_smul {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀]
    [ConnectedSpace S₀] [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
    {p₀ : Fin m → S₀} (α : TranslationStructure S₀ p₀ κ) (c : ℂ) (γ : ℝ → S₀) :
    formPeriod α (c • α.ω) γ = c * α.pathPeriod γ := by
  rw [← formPeriod_ω]
  unfold formPeriod
  rw [← intervalIntegral.integral_const_mul]
  rfl

/-- the Hodge norm of a class of `V` whose periods are those of `c ω` -/
lemma quad_le_of_period (q : Mt) (v : Fin V.dV → ℝ) {c : ℂ} (hc : ‖c‖ = 1)
    (hv : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
      P.ev q γ (P.inc v) = (c * (𝔐.α (pr q)).pathPeriod γ).re) :
    V.absP v ⬝ᵥ (hodgeG q *ᵥ V.absP v) ≤ 1 := by
  have hhol := fun x => @TauCeti.RiemannSurface.OneForm.HolomorphicAt.const_smul 𝔐.S₀ _
    (𝔐.α (pr q)).complexCharts _ _ ((𝔐.α (pr q)).holomorphic x) c
  have hper : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → P.ev q γ (P.inc v) =
      (formPeriod (𝔐.α (pr q)) (c • (𝔐.α (pr q)).ω) γ).re :=
    fun i j γ hγ => by rw [formPeriod_smul]; exact hv i j γ hγ
  have h1 := P.harm_of_form q v (c • (𝔐.α (pr q)).ω) hhol hper
  have h2 := P.energy q (V.absP v) (c • (𝔐.α (pr q)).ω) hhol (by rw [← h1]; exact hper)
  rw [Sat13.energy_smul, ← ofReal_norm, hc, ENNReal.ofReal_one, one_pow, one_mul] at h2
  exact ENNReal.ofReal_le_one.1 (h2.symm.trans_le (area 𝔐 (pr q)))

end HarmData

namespace HarmPeriods

variable {𝔐 : SurfaceModel g κ A} {G : Cover (g := g) (κ := κ) μ} (P : HarmPeriods 𝔐 G)

lemma kap_sub_const (p : G.Mt) (f : Fin m → ℝ) (c : ℝ) : P.kap (fun j => f j - c) = P.kap f := by
  have : (fun j => f j - c) = f - c • (fun _ => (1 : ℝ)) := by
    ext j; simp
  rw [this, map_sub, map_smul, HarmData.kap_one P p, smul_zero, sub_zero]

/-- **The representative of small sup norm** (tex 1673–1685; `Sat12ComCone`): the integral of the
harmonic form of the class `a` over a relative path of length at most `L` is at most
`C r_Z^{-1} ‖a‖ L`. -/
theorem harm_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ p a i j γ, IsRelPath 𝔐.p₀ κ i j γ → ∀ L : ℝ, 0 ≤ L →
    pathLen (𝔐.α (G.pr p)) γ ≤ ENNReal.ofReal L →
      |P.ev p γ (P.harm p a)| * rsys 𝔐 (G.pr p) ≤ C * L * √(a ⬝ᵥ (G.hodgeG p *ᵥ a)) :=
  Sat12Com.harm_le_of_charts 𝔐 G (fun p γ c => P.ev p γ c) P.harm (fun p a => by
    obtain ⟨-, ϑ, h1, h2⟩ := (P.harm_spec p a _).1 rfl
    refine ⟨ϑ, h1, Sat13.energyLe_of_energy ((P.energy p a ϑ h1 h2).trans_le
      (ENNReal.ofReal_le_ofReal ?_)), h2⟩
    rcases le_total 0 (a ⬝ᵥ (G.hodgeG p *ᵥ a)) with h | h
    · rw [Real.sq_sqrt h]
    · exact h.trans (sq_nonneg _)) fun x _ hr => Sat13.natCharts_of_rsys 𝔐 x hr

/-- **Two zeros are joined by a path of length `O(r_Z^{-1})`** (tex 1661–1671; `Sat12ComDisk`). -/
theorem joins (𝔐 : SurfaceModel g κ A) (μ : Measure (unitAreaLocus A)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ∈ μ.support, ∀ i j, ∃ γ,
    Sat12Com.IsC1Path (𝔐.p₀ i) (𝔐.p₀ j) γ ∧ ∃ L : ℝ, 0 ≤ L ∧
      pathLen (𝔐.α x) γ ≤ ENNReal.ofReal L ∧ L * rsys 𝔐 x ≤ C :=
  Sat12Com.joins_of_natCharts 𝔐 μ (fun x _ hr => Sat13.natCharts_of_rsys 𝔐 x hr)
    fun x _ hr => Sat13.flatArea_of_energy (HarmData.area 𝔐 x) hr.le

/-- the two harmonic representatives of one absolute class differ by a class of the kernel -/
lemma exists_diff (p q : G.Mt) (a : Fin G.V.N → ℝ) : ∃ f, P.harm p a - P.harm q a = P.kap f := by
  obtain ⟨f, hf⟩ := ((P.harm_spec p a _).1 rfl).1
  obtain ⟨f', hf'⟩ := ((P.harm_spec q a _).1 rfl).1
  exact ⟨f - f', by rw [map_sub, ← hf, ← hf']; abel⟩

/-- **Evaluation on a path** (tex 1687–1692): the difference of the two representatives, on a path
at `h p` of length at most `L` -/
lemma eval_le {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (h₁ : ∀ p a i j γ, IsRelPath 𝔐.p₀ κ i j γ → ∀ L : ℝ, 0 ≤ L →
      pathLen (𝔐.α (G.pr p)) γ ≤ ENNReal.ofReal L →
        |P.ev p γ (P.harm p a)| * rsys 𝔐 (G.pr p) ≤ C₁ * L * √(a ⬝ᵥ (G.hodgeG p *ᵥ a)))
    (h : SL(2, ℝ)) (p : G.Mt) (a : Fin G.V.N → ℝ) {i j : Fin m} {γ : ℝ → 𝔐.S₀}
    (hγ : IsRelPath 𝔐.p₀ κ i j γ) {L : ℝ} (hL : 0 ≤ L)
    (hlen : pathLen (𝔐.α (G.pr (h • p))) γ ≤ ENNReal.ofReal L)
    (hr : 0 < rsys 𝔐 (G.pr p)) (hr' : 0 < rsys 𝔐 (G.pr (h • p))) :
    |P.ev (h • p) γ (P.harm p a - P.harm (h • p) a)| ≤
      C₁ * L * RelFlat.sz h * √(a ⬝ᵥ (G.hodgeG p *ᵥ a)) *
        ((rsys 𝔐 (G.pr p))⁻¹ + (rsys 𝔐 (G.pr (h • p)))⁻¹) := by
  set s := RelFlat.sz h
  have hs : 0 ≤ s := zero_le_one.trans (RelFlat.one_le_sz h)
  set N := √(a ⬝ᵥ (G.hodgeG p *ᵥ a))
  obtain ⟨φ, hφ, hev⟩ := P.ev_smul h p
  -- at `p`, on the preimage path
  have e1 := h₁ p a i j (φ ∘ γ) (hγ.map hφ) (s * L) (mul_nonneg hs hL)
    ((pathLen_deform hφ hγ).trans (by
      rw [ENNReal.ofReal_mul hs]; exact mul_le_mul_right hlen _))
  rw [← hev i j γ hγ] at e1
  -- at `h p`, with the Hodge norm of the transported class
  have e2 := h₁ (h • p) a i j γ hγ L hL hlen
  have hN : √(a ⬝ᵥ (G.hodgeG (h • p) *ᵥ a)) ≤ s * N := by
    have h3 := Sat10Top.hodge_smul_le G h p (G.V.incl a)
    rw [G.quad_incl, G.quad_incl] at h3
    calc _ ≤ √(s ^ 2 * (a ⬝ᵥ (G.hodgeG p *ᵥ a))) := Real.sqrt_le_sqrt h3
      _ = s * N := by rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]
  have e2' : |P.ev (h • p) γ (P.harm (h • p) a)| * rsys 𝔐 (G.pr (h • p)) ≤ C₁ * L * (s * N) :=
    e2.trans (mul_le_mul_of_nonneg_left hN (mul_nonneg hC₁ hL))
  rw [← le_div_iff₀ hr] at e1
  rw [← le_div_iff₀ hr'] at e2'
  rw [map_sub]
  refine (abs_sub _ _).trans ((add_le_add e1 e2').trans (le_of_eq ?_))
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

lemma sz_le_entrySum (h : SL(2, ℝ)) : RelFlat.sz h ≤ entrySum h.val := by
  have h0 := abs_nonneg (h.val 0 0)
  have h1 := abs_nonneg (h.val 0 1)
  have h2 := abs_nonneg (h.val 1 0)
  have h3 := abs_nonneg (h.val 1 1)
  simp only [RelFlat.sz, RelFlat.szM, entrySum, Fin.sum_univ_two]
  exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))

include P in
/-- **Lemma 5.2, estimate (5.2)** (tex 1654–1658), from the bounds on one surface at a time: "This
gives (5.2)" (tex 1692–1694). -/
theorem shear : ∃ Cs : ℝ, ∀ (h : SL(2, ℝ)) (p : G.Mt) (a : Fin G.V.N → ℝ),
    ((G.hs p - G.hs (h • p)) *ᵥ a) ⬝ᵥ ((G.hs p - G.hs (h • p)) *ᵥ a) *
        (rsys 𝔐 (G.pr p) * rsys 𝔐 (G.pr (h • p)) ^ 2) ^ 2 ≤
      (Cs * entrySum h.val * (rsys 𝔐 (G.pr p) + rsys 𝔐 (G.pr (h • p)))) ^ 2 *
        (a ⬝ᵥ (G.hodgeG p *ᵥ a)) := by
  classical
  obtain ⟨C₁, hC₁, h₁⟩ := P.harm_le
  obtain ⟨C₂, hC₂, h₂⟩ := joins 𝔐 μ
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin G.V.r → ℝ) := P.prK ∘ₗ P.kap
  let M : ℝ := ∑ k, ∑ j, |T (Pi.single j 1) k|
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨((G.V.r : ℝ) + 1) * M * (C₁ * C₂), fun h p a => ?_⟩
  set r₁ := rsys 𝔐 (G.pr p) with hr₁
  set r₂ := rsys 𝔐 (G.pr (h • p)) with hr₂
  set q := a ⬝ᵥ (G.hodgeG p *ᵥ a) with hq
  have hq0 : 0 ≤ q := by
    have := G.quad_hodgeG_nonneg p (G.V.incl a)
    rwa [G.quad_incl] at this
  rcases (rsys_nonneg 𝔐 (G.pr p)).eq_or_lt with h0 | hp
  · rw [← hr₁] at h0
    rw [← h0]
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  rcases (rsys_nonneg 𝔐 (G.pr (h • p))).eq_or_lt with h0 | hp'
  · rw [← hr₂] at h0
    rw [← h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  set s := RelFlat.sz h
  have hs : 0 ≤ s := zero_le_one.trans (RelFlat.one_le_sz h)
  set B := C₁ * C₂ * s * √q * ((r₁⁻¹ + r₂⁻¹) * r₂⁻¹) with hB
  have hB0 : 0 ≤ B := by positivity
  -- the difference of the representatives is the coboundary of `f`, and its values are at most `B`
  obtain ⟨f, hf⟩ := P.exists_diff p (h • p) a
  have hz : (G.hs p - G.hs (h • p)) *ᵥ a = T f := by
    rw [Matrix.sub_mulVec, P.hs_eq, P.hs_eq, ← map_sub, hf]; rfl
  have hval : ∀ i j, |f j - f i| ≤ B := by
    intro i j
    obtain ⟨γ, hγ, L, hL, hlen, hLr⟩ := h₂ (G.pr (h • p)) (G.pr_mem _) i j
    have e : |f j - f i| ≤ (C₁ * s * √q * (r₁⁻¹ + r₂⁻¹)) * L := by
      refine Sat12Com.chain_le _ 𝔐.spec.1 (by positivity) (fun k l γ' hγ' L' hL' hlen' => ?_) hγ hL
        hlen
      have e' := P.eval_le hC₁ h₁ h p a hγ' hL' hlen' hp hp'
      rw [hf, P.ev_kap _ k l γ' hγ'] at e'
      exact e'.trans (le_of_eq (by ring))
    refine (e.trans (le_of_eq (by ring :
      _ = C₁ * L * s * √q * (r₁⁻¹ + r₂⁻¹)))).trans ?_
    have hL' : L ≤ C₂ * r₂⁻¹ := by rwa [← div_eq_mul_inv, le_div_iff₀ hp']
    calc C₁ * L * s * √q * (r₁⁻¹ + r₂⁻¹) ≤ C₁ * (C₂ * r₂⁻¹) * s * √q * (r₁⁻¹ + r₂⁻¹) := by gcongr
      _ = B := by rw [hB]; ring
  -- the kernel coordinate
  have hk : ∀ k, |T f k| ≤ M * B := by
    intro k
    rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨i₀⟩⟩
    · rw [Subsingleton.elim f 0, map_zero, Pi.zero_apply, abs_zero]
      positivity
    have e1 : T f = T fun j => f j - f i₀ := by
      show P.prK (P.kap f) = P.prK (P.kap _)
      rw [P.kap_sub_const p]
    have e2 : (fun j => f j - f i₀) = ∑ j, (f j - f i₀) • (Pi.single j (1 : ℝ) : Fin m → ℝ) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e1, e2, map_sum, Finset.sum_apply]
    calc |∑ j, T ((f j - f i₀) • (Pi.single j (1 : ℝ) : Fin m → ℝ)) k|
        ≤ ∑ j, |T ((f j - f i₀) • (Pi.single j (1 : ℝ) : Fin m → ℝ)) k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |T (Pi.single j 1) k| * B := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (hval i₀ j) (abs_nonneg _)
      _ = (∑ j, |T (Pi.single j 1) k|) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ M * B := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun k => ∑ j, |T (Pi.single j 1) k|)
            (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ k)) hB0
  have hdot : T f ⬝ᵥ T f ≤ (G.V.r : ℝ) * (M * B) ^ 2 := by
    calc T f ⬝ᵥ T f ≤ ∑ _k : Fin G.V.r, (M * B) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hk k) 2
      _ = _ := by simp
  rw [hz]
  have hr : (G.V.r : ℝ) ≤ ((G.V.r : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ G.V.r := Nat.cast_nonneg _
    nlinarith
  have hBr : B * (r₁ * r₂ ^ 2) = C₁ * C₂ * s * √q * (r₁ + r₂) := by
    have n₁ : r₁ ≠ 0 := hp.ne'
    have n₂ : r₂ ≠ 0 := hp'.ne'
    rw [hB]; field_simp; ring
  calc T f ⬝ᵥ T f * (r₁ * r₂ ^ 2) ^ 2
      ≤ (((G.V.r : ℝ) + 1) ^ 2 * (M * B) ^ 2) * (r₁ * r₂ ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (hdot.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))) (sq_nonneg _)
    _ = (((G.V.r : ℝ) + 1) * M * (B * (r₁ * r₂ ^ 2))) ^ 2 := by ring
    _ = (((G.V.r : ℝ) + 1) * M * (C₁ * C₂) * s * (r₁ + r₂)) ^ 2 * √q ^ 2 := by rw [hBr]; ring
    _ = (((G.V.r : ℝ) + 1) * M * (C₁ * C₂) * s * (r₁ + r₂)) ^ 2 * q := by rw [Real.sq_sqrt hq0]
    _ ≤ _ := by
        have := sz_le_entrySum h
        gcongr

end HarmPeriods

end Sat11Top
end RationalBilliards
