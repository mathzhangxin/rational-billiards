/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.ForecastTests
import RationalBilliards.Sec11_Relative.ForwardGrowth
import RationalBilliards.Sec11_Relative.Transversality
import RationalBilliards.Sec08_Matching.ExperimentCore

/-!
# Lemmas 11.2, 11.4 and 11.6 on the stratum

Lemma 11.2 at almost every affine base point (`hgood_of_transversality`), Lemma 11.4, the forward
growth in degree `d₀`, from it (`rel_forward_growth_of_transversality`), and the row forecast of
Lemma 11.6 at a pair of section labels (`RelRowData`). Paper: tex 4503–4951.
-/

open MeasureTheory ProbabilityTheory Set Filter Metric Topology
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace StratumRel

open ExperimentCore DiscreteAssembly DiscreteLoss RelDirections RelForecastTests

section Forecast

variable (V Wq Λ : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Wq]
  [InnerProductSpace ℝ Wq] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

variable {V Wq Λ}

variable (V) in
/-- **The data of Lemma 11.6 (row forecast) at one pair of section labels where the row
forecast fails** (tex 4840–4849), for the retained rows `Ret` of the cube `[0,1]^{p+1}`.
Fields: the hypotheses of `rel_row_label_le` with their classification there:
* `Ω, Dsub, R, y, y'` (D): the form, the plane `D`, the radical `R = Ê_n + S`, the two rows;
* `u, e, hu, hy', he` (G: graph meshes, "`dist(y', D) = O(cd)`");
* `κ, hκ, hnd` (G + D): "on `D` the restriction of the form has a uniformly bounded inverse
  modulo its radical, by the nondegenerate pair of rows";
* `τ, hfail` (D): the row forecast `dist(y' - y, Ê_n + S) ≤ τ` fails;
* `x₀, w, Cb, hCb, hbasis` (G): bounded inverse of the section basis;
* `hσ` (D: late visits, `δ` small); `ζ, hζ0, hζ1` (D: the tolerance of Lemma 7.6);
* `hRet` (E, **Lemma 7.6** with vanishing limiting time): retained rows are on the section and
  have time `-log Ω(x, y')` within `ζ` of `0` ("The time bound implies `|β(x)| ≪ ζ`");
* `hsR` (D, order of choices): the bound at this pair of labels is at most the share `s_R`
  ("If the row forecast fails, then `‖β‖ ≥ σ'` at late visits", with `σ'` uniform).
No field is the conclusion of Lemma 11.6. -/
structure RelRowData (p : ℕ) (Ret : Set (Fin (p + 1) → ℝ)) (sR : ℝ≥0∞) : Type where
  Ω : V →L[ℝ] V →L[ℝ] ℝ
  Dsub : Submodule ℝ V
  R : Submodule ℝ V
  y : V
  y' : V
  u : V
  e : V
  hu : u ∈ Dsub
  hy' : y' - y = u + e
  κ : ℝ
  τ : ℝ
  δ : ℝ
  hκ : 0 ≤ κ
  he : ‖e‖ ≤ δ
  hnd : ∀ v ∈ Dsub, ∃ x ∈ Dsub, ‖x‖ ≤ 1 ∧ κ * infDist v (R : Set V) ≤ |Ω x v|
  hfail : τ ≤ infDist (y' - y) (R : Set V)
  x₀ : V
  w : Fin (p + 1) → V
  Cb : ℝ
  hCb : 0 < Cb
  hbasis : ∀ x ∈ Dsub, ‖x‖ ≤ 1 → ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    x = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb
  hσ : 0 < κ * (τ - δ) - ‖Ω‖ * δ
  ζ : ℝ
  hζ0 : 0 ≤ ζ
  hζ1 : ζ ≤ 1
  hRet : ∀ t ∈ Ret, t ∈ Icc (0 : Fin (p + 1) → ℝ) 1 ∧ Ω (x₀ + ∑ i, t i • w i) y = 1 ∧
    0 < Ω (x₀ + ∑ i, t i • w i) y' ∧ |-Real.log (Ω (x₀ + ∑ i, t i • w i) y') - 0| ≤ ζ
  hsR : ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * (2 * ζ) / ((κ * (τ - δ) - ‖Ω‖ * δ) / Cb))
    ≤ sR

/-- **Lemma 11.6, row failure, at one failing pair of labels**: the retained rows have volume
at most `s_R` (`rel_row_label_le`). -/
theorem RelRowData.volume_le {p : ℕ} {Ret : Set (Fin (p + 1) → ℝ)} {sR : ℝ≥0∞}
    (D : RelRowData V p Ret sR) : volume Ret ≤ sR :=
  (rel_row_label_le D.Ω D.Dsub D.R D.y D.y' D.u D.e D.hu D.hy' D.hκ D.he D.hnd D.hfail D.x₀ D.w
    D.hCb D.hbasis D.hσ D.hζ0 D.hζ1 Ret D.hRet).trans D.hsR

end Forecast

/-! ## The averaged loss of the relative experiment, with Lemma 11.6 at the labels -/

section Experiment

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **(G) The relative key count**: at a fixed block matrix the next messages of the candidates
have boundedly many keys, with no logarithmic factor ("At a fixed exact label and fixed patches,
resample from the outer plaque measure in the same cell of `D` of side `cd`, with no random
depth"; "Only the original coarse patches and graph and row messages are counted", tex 4787,
4935–4936).  This replaces the field `hkey_rest` (`O(1 + h)` scale indices) of the chart grid,
which is not used in the relative experiment. -/
def RelKeyCount (S : Skeleton K p₀) {h : ℕ} (G : ChartGrid S h) (Cp : ℝ) : Prop :=
  ∀ N j (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + h)) →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + h) ω) = S.A (S.out N j (j + h) ω')) →
    ((T.image fun ω => G.key (S.msgOf (S.out N j (j + h) ω))).card : ℝ) ≤ Cp

end Experiment

end StratumRel

/-! ## On the stratum: the relative stages are excluded -/

namespace StratumRel

open RelDirections

section EssentialSpan

open Submodule Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {n : ℕ}

/-- the alternating `n`-forms on a finite-dimensional space form a finite-dimensional space -/
instance finiteDimensional_alternatingMap : FiniteDimensional ℝ (V [⋀^Fin n]→ₗ[ℝ] ℝ) :=
  FiniteDimensional.of_injective (AlternatingMap.toMultilinearMapLM (S := ℝ))
    AlternatingMap.coe_multilinearMap_injective

/-- evaluation of alternating forms at a frame, as a linear map -/
def evalAt (v : Fin n → V) : (V [⋀^Fin n]→ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun a := a v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **(D) The annihilator of the essential span** `𝒲 = span_ess {∧ⁿ Ψ(s)}` (tex 4541–4546:
"This is the smallest subspace containing the lines for almost every `g`"): the alternating
`n`-forms (= linear forms on `∧ⁿV`) vanishing on the generating line `∧ⁿΨ(s)` for almost
every `s`. -/
def essAnn {S : Type*} [MeasurableSpace S] (μ : Measure S) (Ψ : S → Fin n → V) :
    Submodule ℝ (V [⋀^Fin n]→ₗ[ℝ] ℝ) where
  carrier := {a | ∀ᵐ s ∂μ, a (Ψ s) = 0}
  add_mem' {a b} ha hb := by
    have ha' : ∀ᵐ s ∂μ, a (Ψ s) = 0 := ha
    have hb' : ∀ᵐ s ∂μ, b (Ψ s) = 0 := hb
    show ∀ᵐ s ∂μ, (a + b) (Ψ s) = 0
    filter_upwards [ha', hb'] with s h1 h2
    simp [h1, h2]
  zero_mem' := ae_of_all _ fun _ => rfl
  smul_mem' c a ha := by
    have ha' : ∀ᵐ s ∂μ, a (Ψ s) = 0 := ha
    show ∀ᵐ s ∂μ, (c • a) (Ψ s) = 0
    filter_upwards [ha'] with s h
    simp [h]

/-- **The essential span exists** ("This is the smallest subspace containing the lines for
almost every `g` in Haar measure"): almost every generating line lies in the essential span,
i.e. is killed by **all** forms of the annihilator simultaneously.  (Proof: the annihilator is
finite-dimensional; take a basis.)  This is the hypothesis `hgen` of Lemma 11.2
(`rel_transversality`), now proved. -/
theorem ae_forall_mem_essAnn {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (Ψ : S → Fin n → V) : ∀ᵐ s ∂μ, ∀ a ∈ essAnn μ Ψ, a (Ψ s) = 0 := by
  set W := essAnn μ Ψ
  have : Module.Free ℝ W := Module.Free.of_divisionRing ℝ W
  let b := Module.finBasis ℝ W
  have hb : ∀ᵐ s ∂μ, ∀ i, ((b i : W) : V [⋀^Fin n]→ₗ[ℝ] ℝ) (Ψ s) = 0 :=
    ae_all_iff.2 fun i => (b i).2
  filter_upwards [hb] with s hs a ha
  have h := congrArg (fun x : W => evalAt (Ψ s) (x : V [⋀^Fin n]→ₗ[ℝ] ℝ)) (b.sum_repr ⟨a, ha⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h
  have h0 : ∀ i, evalAt (Ψ s) ((b i : W) : V [⋀^Fin n]→ₗ[ℝ] ℝ) = 0 := hs
  simp only [h0, smul_zero, Finset.sum_const_zero] at h
  exact h.symm

end EssentialSpan

section Complements

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- complementarity is preserved by a linear automorphism -/
theorem isCompl_map_iff (e : V ≃ₗ[ℝ] V) (p q : Submodule ℝ V) :
    IsCompl (p.map (e : V →ₗ[ℝ] V)) (q.map (e : V →ₗ[ℝ] V)) ↔ IsCompl p q :=
  ((Submodule.orderIsoMapComap e).isCompl_iff).symm

/-- `IsCompl (e P) Q ↔ IsCompl P (e⁻¹ Q)` -/
theorem isCompl_map_left_iff (e : V ≃ₗ[ℝ] V) (p q : Submodule ℝ V) :
    IsCompl (p.map (e : V →ₗ[ℝ] V)) q ↔ IsCompl p (q.map (e.symm : V →ₗ[ℝ] V)) := by
  rw [← isCompl_map_iff e p (q.map (e.symm : V →ₗ[ℝ] V))]
  congr! 1
  ext x
  simp

end Complements

/-! ## Lemma 11.2 at the base points and Lemma 11.4 -/

section Growth

open Submodule Module

/-- **The bundle of `d₀`-planes in `𝓑` over the affine base** (Section 11.2, tex 4537–4546), in a
measurable trivialization with fibre `V` (`= 𝓑 = π⁻¹B`):
* `proj`, `plane` (D): the base point and the `d₀`-plane of a point of the bundle;
* `Arel` (D): the relative cocycle `A(g, Z)` on `𝓑` in the trivialization (invertible);
* `Nfr` (D): a frame of the lifted forward contracting balanced Lagrangian `N = Ê^-` ("On affine
  regular points let `N = Ê^-` be the lifted forward contracting balanced Lagrangian");
* `proj_smul`, `plane_smul` (D): the action on planes is the cocycle ("the plane `g • z` is the
  image of the plane `z`");
* `Good`, `good_a`, `N_a` (D): on the `a_1`-invariant set of affine regular points `N` is
  equivariant under the diagonal ("`N` is equivariant under the lower triangular group by its
  forward characterization").
The lower space at `Z` is `Bad`: the planes over a regular point which are not complementary to
`N` (first assertion of Lemma 11.2: "the lower space consists of the wedges whose exterior
product with the volume line of `N` vanishes"; for a simple wedge this means `P ∩ N ≠ 0`). -/
structure RelPlaneModel (Ω Z V : Type*) [MulAction SL(2, ℝ) Ω] [MulAction SL(2, ℝ) Z]
    [AddCommGroup V] [Module ℝ V] (n : ℕ) where
  proj : Z → Ω
  plane : Z → Submodule ℝ V
  Arel : SL(2, ℝ) → Ω → V ≃ₗ[ℝ] V
  Nfr : Ω → Fin n → V
  proj_smul : ∀ (g : SL(2, ℝ)) z, proj (g • z) = g • proj z
  plane_smul : ∀ (g : SL(2, ℝ)) z, plane (g • z) = (plane z).map (Arel g (proj z) : V →ₗ[ℝ] V)
  Good : Set Ω
  good_a : ∀ x, SL2.aSL 1 • x ∈ Good ↔ x ∈ Good
  N_a : ∀ x ∈ Good, span ℝ (range (Nfr (SL2.aSL 1 • x))) =
    (span ℝ (range (Nfr x))).map (Arel (SL2.aSL 1) x : V →ₗ[ℝ] V)

namespace RelPlaneModel

variable {Ω Z V : Type*} [MulAction SL(2, ℝ) Ω] [MulAction SL(2, ℝ) Z] [AddCommGroup V]
  [Module ℝ V] {n : ℕ} (M : RelPlaneModel Ω Z V n)

/-- the span of the decaying Lagrangian `N_x` -/
def Nsp (x : Ω) : Submodule ℝ V := span ℝ (range (M.Nfr x))

/-- **the lower space** of Lemma 11.2: planes over a regular point meeting `N` nontrivially
(not complementary to `N`) -/
def Bad : Set Z := {z | M.proj z ∈ M.Good ∧ ¬ IsCompl (M.plane z) (M.Nsp (M.proj z))}

/-- the transported decaying planes along the horocycle, `Ψ_x(s) = A(u_s, x)⁻¹ N_{u_s x}` (the
generating lines of the essential span restricted to the horocycle, tex 4567–4571) -/
def Ψ (x : Ω) (s : ℝ) : Fin n → V :=
  fun k => (M.Arel (SL2.uSL s) x).symm (M.Nfr (SL2.uSL s • x) k)

/-- `u_s Z` is not complementary to `N` iff `Z` is not complementary to the transported plane
`Ψ(s)` (pure linear algebra) -/
theorem isCompl_uSL_iff (z : Z) (s : ℝ) :
    IsCompl (M.plane (SL2.uSL s • z)) (M.Nsp (M.proj (SL2.uSL s • z))) ↔
      IsCompl (M.plane z) (span ℝ (range (M.Ψ (M.proj z) s))) := by
  rw [M.plane_smul, M.proj_smul, isCompl_map_left_iff]
  congr! 1
  rw [Nsp, Submodule.map_span, ← range_comp]
  rfl

/-- **the lower space is `a_1`-invariant** ("The indicator of the lower space is
`a_1`-invariant"), from the equivariance of `N` on the regular set -/
theorem mem_Bad_aSL_iff (z : Z) : SL2.aSL 1 • z ∈ M.Bad ↔ z ∈ M.Bad := by
  simp only [Bad, Set.mem_ofPred_eq, M.proj_smul, M.good_a]
  constructor
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun hc => h ?_⟩
    rw [M.plane_smul, Nsp, M.N_a _ hg]
    exact (isCompl_map_iff _ _ _).2 hc
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun hc => h ?_⟩
    rw [M.plane_smul, Nsp, M.N_a _ hg] at hc
    exact (isCompl_map_iff _ _ _).1 hc

end RelPlaneModel

variable {Z ι : Type*} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z]
  {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω]
  {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {n r : ℕ}

omit [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] in
/-- **Lemma 11.2 at almost every affine base point, in the form used by Lemma 11.4**: the
hypothesis `hgood` of `RelDirections.rel_forward_growth`.  For almost every base point `x` and
every `d₀`-plane `z` over `x`:
(i) if `z` is not in the lower space, its forward rate in the norm of the walk is `Λ_n`;
(ii) `z` does not stay in the lower space along almost every point of its horocycle.

(ii) is the main assertion of Lemma 11.2 (`rel_transversality_of_frameDense`), applied at `x`
with the transported decaying planes `Ψ_x(s)` and the essential span **constructed** as
`essAnn` (its defining properties `hgen`, `hmin` are proved: `ae_forall_mem_essAnn`).

Hypotheses:
* `M` (D): the bundle of `d₀`-planes (`RelPlaneModel`); `hdim` (D): `dim P = d₀ = n + r`; `π`,
  `hπ`, `hK` (D): `𝓑 → B` onto, kernel `K` of dimension `r`; `J`, `hJ`, `hJdet` (D): the symplectic
  form on `B = ℝ^{2n}`; `hgoodx` (D): almost every base point is affine regular.
* `hosel` **Oseledets' multiplicative ergodic theorem on `∧^{d₀}𝓑`** ([Oseledets 1968],
  exterior-power form: the exponents of `∧^k` are the sums of `k` exponents, the forward filtration
  of `∧^k` is induced by that of `𝓑`), with the spectrum on `𝓑` (Theorem 1.11: `λ_1 > ⋯ > λ_n > 0`,
  zero on `K`, negative exactly on `N`): "At an affine regular point the unique fastest `d₀`-wedge
  in `𝓑` has exponent `Λ_n` … The top plane is `Ê^+ + K`, and the other exterior components each
  contain a factor from `N`". Stated for the `J`-norm log-volume increment
  `cJ k z = log ‖∧^{d₀}A(a_k)w_z‖_J / ‖w_z‖_J` and only for planes complementary to `N` (no claim
  on the other planes).
* `hcmp` (G): "Its logarithmic ratio to the `J` norm is sublinear along typical affine integer
  orbits, by the systole moment and summability" (the star norm and the `J` norm differ by at most
  `C^{d₀}r_Z^{-2d₀}` at both ends).
* `hshear` **[EFW18, Definition 2.2 and Theorem 1.2(1)]**: "its stabilizer contains every shear
  `v ↦ v + f(πv)`, `f : B_Z → K` … Stabilizing the determinant line preserves `𝒲_Z`", stated for
  the essential span over the horocycle at almost every base point (G, Remark 11.3: "The same span
  is obtained for `g = u_s` … Fubini's theorem gives this assertion before fixing `Z`"), in
  annihilator form.
* `hdense` (Lemma 4.1 density part): "The absolute projection of the essential span contains the
  volume lines of all Lagrangians"; the projected transported planes are Zariski dense among
  isotropic frames, at almost every base point. -/
theorem hgood_of_transversality (μ : Measure Ω) (M : RelPlaneModel Ω Z V n)
    (hdim : ∀ z, finrank ℝ (M.plane z) = n + r)
    (π : V →ₗ[ℝ] (Fin (2 * n) → ℝ)) (hπ : LinearMap.range π = ⊤)
    (hK : finrank ℝ (LinearMap.ker π) = r)
    (J : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hJ : J.transpose = -J) (hJdet : IsUnit J.det)
    (hgoodx : ∀ᵐ x ∂μ, x ∈ M.Good)
    (c : SL(2, ℝ) → Z → ℝ) (cJ : ℕ → Z → ℝ) (Λ : ℝ)
    (hosel : ∀ᵐ x ∂μ, ∀ z, M.proj z = x → IsCompl (M.plane z) (M.Nsp x) →
      Tendsto (fun k : ℕ => cJ k z / k) atTop (𝓝 Λ))
    (hcmp : ∀ᵐ x ∂μ, ∀ z, M.proj z = x →
      Tendsto (fun k : ℕ => (c (SL2.aSL k) z - cJ k z) / k) atTop (𝓝 0))
    (hshear : ∀ᵐ x ∂μ, ∀ a ∈ essAnn volume (M.Ψ x), ∀ f : (Fin (2 * n) → ℝ) →ₗ[ℝ] V,
      π ∘ₗ f = 0 → a.compLinearMap (shear π f) ∈ essAnn volume (M.Ψ x))
    (hdense : ∀ᵐ x ∂μ, FrameDense J volume (fun s => frameOf (fun k => π (M.Ψ x s k)))) :
    ∀ᵐ x ∂μ, ∀ z : Z, M.proj z = x →
      (z ∉ M.Bad → Tendsto (fun k : ℕ => c (SL2.aSL k) z / k) atTop (𝓝 Λ)) ∧
      ¬ ∀ᵐ s ∂(volume : Measure ℝ), SL2.uSL s • z ∈ M.Bad := by
  filter_upwards [hgoodx, hosel, hcmp, hshear, hdense] with x hxg hxo hxc hxs hxd
  intro z hz
  refine ⟨fun hzB => ?_, fun hall => ?_⟩
  · -- (i): a plane outside the lower space over a regular point is complementary to `N`
    have hcompl : IsCompl (M.plane z) (M.Nsp x) := by
      by_contra hc
      exact hzB ⟨hz ▸ hxg, hz ▸ hc⟩
    have h := (hxo z hz hcompl).add (hxc z hz)
    rw [add_zero] at h
    refine h.congr fun k => ?_
    ring
  · -- (ii): Lemma 11.2 at `x`
    refine rel_transversality_of_frameDense (volume : Measure ℝ) J hJ hJdet π hπ hK (M.Ψ x)
      (essAnn volume (M.Ψ x)) (ae_forall_mem_essAnn _ _) (fun a ha => ha) hxs hxd
      (M.plane z) (hdim z) ?_
    filter_upwards [hall] with s hs hc
    have hc' := (M.isCompl_uSL_iff z s).2 (by rw [hz]; exact hc)
    exact hs.2 hc'

/-- **Lemma 11.4 (forward growth in degree `d₀`), single shear form**, with its hypothesis
`hgood` supplied by **Lemma 11.2** at almost every affine base point
(`hgood_of_transversality`).  `G` is the walk on the bundle of `d₀`-planes in `𝓑` whose cocycle
`c` is the logarithmic increment of the star norm (`Sec11_Relative/StarNorm.lean`; "Run the forward
walk on
`d₀`-planes in `𝓑` with the logarithmic increment of the norm `‖·‖_*` on the determinant line,
and follow the proof of Lemma 4.2").  For every admissible initial distribution `ν` of planes
and an independent shear `s` uniform on `[-1, 1]`, `|c(a_N u_s, z) - Λ_n N| ≤ εN` off mass
`C e^{-cN}`.

Hypotheses: those of `hgood_of_transversality` (see there); `hπp`, `hBadm` (D: measurability of the
base projection and of the lower space); `hc_diag`, `hact_a`, `hf_inv` (D, as in Lemma 4.2);
`hclass` ("Any stationary limit obtained from a subexponential deviation projects to the affine
measure downstairs"); `Cb` ((4.4), heights). -/
theorem rel_forward_growth_of_transversality (G : GrowthSetup Z ι) (μ : Measure Ω)
    (M : RelPlaneModel Ω Z V n) (hπp : Measurable M.proj) (hBadm : MeasurableSet M.Bad)
    (hdim : ∀ z, finrank ℝ (M.plane z) = n + r)
    (π : V →ₗ[ℝ] (Fin (2 * n) → ℝ)) (hπ : LinearMap.range π = ⊤)
    (hK : finrank ℝ (LinearMap.ker π) = r)
    (J : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hJ : J.transpose = -J) (hJdet : IsUnit J.det)
    (hgoodx : ∀ᵐ x ∂μ, x ∈ M.Good) (cJ : ℕ → Z → ℝ) (Λ : ℝ)
    (hosel : ∀ᵐ x ∂μ, ∀ z, M.proj z = x → IsCompl (M.plane z) (M.Nsp x) →
      Tendsto (fun k : ℕ => cJ k z / k) atTop (𝓝 Λ))
    (hcmp : ∀ᵐ x ∂μ, ∀ z, M.proj z = x →
      Tendsto (fun k : ℕ => (G.c (SL2.aSL k) z - cJ k z) / k) atTop (𝓝 0))
    (hshear : ∀ᵐ x ∂μ, ∀ a ∈ essAnn volume (M.Ψ x), ∀ f : (Fin (2 * n) → ℝ) →ₗ[ℝ] V,
      π ∘ₗ f = 0 → a.compLinearMap (shear π f) ∈ essAnn volume (M.Ψ x))
    (hdense : ∀ᵐ x ∂μ, FrameDense J volume (fun s => frameOf (fun k => π (M.Ψ x s k))))
    (hc_diag : ∃ b : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, |G.c (SL2.aSL t) z| ≤ b)
    (hact_a : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (hf_inv : ∀ (a : ι) (g : SL(2, ℝ)) (z : Z), G.f a (g • z) = ∞ ↔ G.f a z = ∞)
    (hclass : ∀ ν' : Measure Z, IsProbabilityMeasure ν' →
      (∀ t : ℝ, ν'.map (fun z => SL2.uSL t • z) = ν') →
      (∀ t : ℝ, ν'.map (fun z => SL2.aSL t • z) = ν') →
      ν'.map (fun z => (-1 : SL(2, ℝ)) • z) = ν' →
      (∀ a, ν' {z | G.f a z = ∞} = 0) → ν'.map M.proj = μ)
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure Z), IsProbabilityMeasure ν →
      G.toWalkSetup.Admissible Cb N ν →
      (unifShear.prod ν).real
        {p : ℝ × Z | ε * N < |G.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|} ≤
          C * Real.exp (-c * N) :=
  rel_forward_growth G μ M.proj hπp M.Bad hBadm M.mem_Bad_aSL_iff Λ
    (hgood_of_transversality μ M hdim π hπ hK J hJ hJdet hgoodx G.c cJ Λ hosel hcmp hshear
      hdense) hc_diag hact_a hf_inv hclass hε Cb hCb

end Growth

end StratumRel
end RationalBilliards
