/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L717_GlobalLift
import RationalBilliards.Sec07_Leaves.L717_SheetAtlas

/-!
# Lemma 7.17: the lifts `P_L` and their sheets

"Lift `g_L` fixing `u` in one frame chosen for the entire enlarged fiber" (tex 2763). For a sheet
of the atlas of the marked cover: the lift of an event stays inside the sheet (`PLglob_mem_Out`,
tex 2779–2783), the event of positive mass exists (`exists_G₀_PLglob`), and the coordinates
converge for `r = 1` (`tendsto_coordsN_PLone`, tex 2814–2817).
-/

open MeasureTheory Filter Set Matrix Topology
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sheets717PL

open Thm18 Thm18.StratumInputs Thm18.GeomCoords Dynamics Moduli
open Thm18.Sheets717Atlas SlicePL SheetInputs Sheets717 GeomIn717 Sheets717D Meas77

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}

/-- **The margin of an atlas sheet for the lift `P_L`, `r = 0`** (tex 2779–2780, 2794–2797): at a
good point `x` of an inner sheet, all of whose deck translates lie on complete components, if
`|f_α(L)| |ξ| ‖e‖ + |f_0(L)| ‖e^h ι_Q d‖ ≤ δ_i` then `P_L x` lies in the outer sheet. -/
theorem PLglob_mem_Out (𝒜 : SheetAtlas I.G) {D : I.CoordData dw dq}
    {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} {α : ℝ} {B : I.G.Mt → ℝ}
    (hF0 : ∀ x, (Fv x).1 = 0) (hFα : ∀ x, (Fv x).2.1 = α) (hFB : ∀ x, (Fv x).2.2.1 = B x)
    (L : ℤ) (i : 𝒜.ι) {x : I.G.Mt} (hxi : x ∈ 𝒜.In i) (hxc : x ∈ deckComplete I.G)
    (hx : GoodF D Pf x)
    (hδ : |fInt α L| * (|xiCoord D B α x| * ‖D.e (Zs D x)‖) +
      |fInt 0 L| * ‖Real.exp (coordsN D x).1.1 • (D.ιQ *ᵥ (Fv x).2.2.2)‖ ≤ 𝒜.δ i) :
    PLglob D Pf (fun y => GfFlow Fv L y) x ∈ 𝒜.Out i := by
  refine 𝒜.margin i x hxi hxc _ (comp_PLglob hF0 L hx) ?_
  rw [dev_PLglob_sub hF0 hFα hFB L hx]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  exact hδ

/-! ### The lift preserves the measure class at every index -/

/-- `P_L` and `P_{-L}` are inverse to each other (flow property of `g_L`). -/
lemma PLglob_flow_inv (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (D : I.CoordData dw dq) {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)}
    (hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y) (L : ℤ) (x : I.G.Mt) :
    PLglob D Pf (fun y => GfFlow Fv L y) (PLglob D Pf (fun y => GfFlow Fv (-L) y) x) = x := by
  refine PLglob_leftInverse (D := D) hPc (fun x y h => by simp only [GfFlow, hFv x y h])
    (fun x b => ?_) x
  simp only [GfFlow, flowE_apply, Int.cast_neg]
  have h := gAct_fieldFlow_neg (Fv x) (-(L : ℝ)) b
  rwa [neg_neg] at h

/-- **The lift `P_L` preserves null sets of the lifted measure at every index** (consequence of
the first formula of (7.10), tex 2768, applied to `P_{-L}`: "This lift is injective, since `g_L`
preserves the fiber data and undoing time is bijective", tex 2774–2776). So a property that holds
almost everywhere for `η̃_j` holds at `P_L x` for almost every `x`: this is what allows the set
`G₀` of the sheets to be chosen with `P_L x ∈ T ∩ eqvGood`. -/
theorem null_preimage_PLglob {η : Measure (unitAreaLocus A)} {D : I.CoordData dw dq}
    {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hPm : Measurable Pf) (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (hgood : ∀ᵐ p ∂(I.G.lift η), GoodF D Pf p)
    {β : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    {lc : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) (qcP Pf) β lc)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt)
    (hΨ : ∀ᵐ p ∂(I.G.lift η), Ψ p = PsiN D p)
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qcP Pf p) = c • ((theta77 φ (Ψ p) (lc (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (Ψ p))
    (hFvm : Measurable Fv) (hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y)
    {χ : I.G.Mt → ℝ} (hχm : Measurable χ) (hχ : ∀ x y, qcP Pf x = qcP Pf y → χ x = χ y)
    (hχdef : ∀ᵐ p ∂(I.G.lift η), ∀ T, MeasurableSet T →
      theta77 φ (Ψ p) (lc (qcP Pf p)) (GfFlow Fv 1 p '' T) =
        ENNReal.ofReal (Real.exp (χ p)) * theta77 φ (Ψ p) (lc (qcP Pf p)) T)
    (L : ℤ) (j : ℕ) {N : Set I.G.Mt} (hN : rhoLift I.G η j N = 0) :
    rhoLift I.G η j (PLglob D Pf (fun y => GfFlow Fv L y) ⁻¹' N) = 0 := by
  obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
  have e : PLglob D Pf (fun y => GfFlow Fv (-L) y) '' N' =
      PLglob D Pf (fun y => GfFlow Fv L y) ⁻¹' N' :=
    congrFun (image_eq_preimage_of_inverse (PLglob_flow_inv hPc D hFv L)
      (fun x => by
        have h := PLglob_flow_inv hPc D hFv (-L) x
        rwa [neg_neg] at h)) N'
  have hm := PLm_of_fibers I7 η hPc hgood hdis φ Ψ hΨ h77 (GfFlow Fv (-L))
    (fun x y h => by simp only [GfFlow, hFv x y h]) (fun x s b => GfFlow_shift Fv (-L) x s b)
    hχm hχ (((-L : ℤ)) : ℝ)
    (hmult_flow (Θp := fun p => theta77 φ (Ψ p) (lc (qcP Pf p))) (I.G.lift η) hχdef (-L))
    (fun E hE => hPE_flow GD D hPm hPc hFvm hFv (-L) E hE) j hN'm
  rw [e, setLIntegral_measure_zero _ _ hN'0] at hm
  exact measure_mono_null (preimage_mono hNN') hm

/-! ### The lift for `r = 1`: `P_L = a_{-L} g_L` and the first formula of (7.10) -/

/-- **The lift of a field with `r = 1`**: `P_L = a_{-rL} g_L` (tex 2766), with `g_L` lifted
through the coordinates of the enlarged coset (`PLglob`) and the time change undone by the
diagonal flow. -/
noncomputable def PLone (D : I.CoordData dw dq)
    (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)) (L : ℤ) (x : I.G.Mt) : I.G.Mt :=
  SL2.aSL (-(L : ℝ)) • PLglob D Pf (fun y => GfFlow Fv L y) x

/-- `η̃_{k+L} = (a_{-L})_* η̃_k` (`Cover.lift_map_smul`). -/
lemma rhoLift_add (η : Measure (unitAreaLocus A)) (k L : ℤ) :
    rhoLift I.G η (k + L) = (rhoLift I.G η k).map fun p => SL2.aSL (-(L : ℝ)) • p := by
  unfold rhoLift
  rw [← I.G.lift_map_smul, Measure.map_map (continuous_const_smul _).measurable
    (continuous_const_smul _).measurable]
  congr 2
  funext x
  simp only [Function.comp_apply]
  rw [← mul_smul, SL2.aSL_mul]
  congr 2
  push_cast
  ring

/-- **(7.10), first formula, for `r = 1`, derived** (tex 2766–2769: "For integer `L` … and a
measurable source set `E` …, `η̃_{j+rL}(P_L E) = ∫_E e^{χL} dη̃_j`. … Indeed, `g_L` fixes the fiber
data and preserves the ray, so integrate (7.7) and undo the time change"): from
`SlicePL.PLm_of_fibers` for the map `g_L` of the coordinates (which commutes with time shifts for
every `r`, `SheetInputs.GfFlow_shift`) and `η̃_{j+L} = (a_{-L})_* η̃_j`. No sign condition on
`j + L` and no sheet are needed. Hypotheses: those of the flow of the sheets. -/
theorem PLm_one {η : Measure (unitAreaLocus A)} {D : I.CoordData dw dq}
    {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hPm : Measurable Pf) (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (hgood : ∀ᵐ p ∂(I.G.lift η), GoodF D Pf p)
    {β : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    {lc : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) (qcP Pf) β lc)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt)
    (hΨ : ∀ᵐ p ∂(I.G.lift η), Ψ p = PsiN D p)
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qcP Pf p) = c • ((theta77 φ (Ψ p) (lc (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (Ψ p))
    (hFvm : Measurable Fv) (hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y)
    {χ : I.G.Mt → ℝ} (hχm : Measurable χ) (hχ : ∀ x y, qcP Pf x = qcP Pf y → χ x = χ y)
    (hχdef : ∀ᵐ p ∂(I.G.lift η), ∀ T, MeasurableSet T →
      theta77 φ (Ψ p) (lc (qcP Pf p)) (GfFlow Fv 1 p '' T) =
        ENNReal.ofReal (Real.exp (χ p)) * theta77 φ (Ψ p) (lc (qcP Pf p)) T)
    (L : ℤ) (j : ℕ) {E : Set I.G.Mt} (hE : MeasurableSet E) :
    rhoLift I.G η ((j : ℤ) + L) (PLone D Pf Fv L '' E) =
      ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂(rhoLift I.G η j) := by
  have hm := PLm_of_fibers I7 η hPc hgood hdis φ Ψ hΨ h77 (GfFlow Fv L)
    (fun x y h => by simp only [GfFlow, hFv x y h]) (fun x s b => GfFlow_shift Fv L x s b)
    hχm hχ (L : ℝ)
    (hmult_flow (Θp := fun p => theta77 φ (Ψ p) (lc (qcP Pf p))) (I.G.lift η) hχdef L)
    (fun E hE => hPE_flow GD D hPm hPc hFvm hFv L E hE) j hE
  let T : I.G.Mt ≃ᵐ I.G.Mt :=
    { toEquiv := MulAction.toPerm (SL2.aSL (-(L : ℝ)))
      measurable_toFun := (I.G.continuous_smul_const _).measurable
      measurable_invFun := (I.G.continuous_smul_const _).measurable }
  have himg : PLone D Pf Fv L '' E = T '' (PLglob D Pf (fun y => GfFlow Fv L y) '' E) := by
    rw [image_image]
    rfl
  have hρ : rhoLift I.G η ((j : ℤ) + L) = (rhoLift I.G η j).map T := rhoLift_add η j L
  rw [hρ, himg, T.map_apply, T.injective.preimage_image]
  exact hm

/-! ### The lift for `r = 1`: displacement, margin and the second formula of (7.10) -/

/-- **The horizontal displacement, derived, for `r = 1`** (tex 2779–2780: "The horizontal
displacement is `f_α(L) ξ_j v + f_{-r}(L) ζ_j`", with `ξ = e^h (B + α t)`, `ζ = e^h (D - r z)`,
tex 2749–2751): at a good point, `P_L = a_{-L} g_L` moves the developed first row by
`f_α(L) ξ e + f_{-1}(L) e^h ι_Q (d - z)`. -/
theorem dev_PLone_sub {D : I.CoordData dw dq} {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} {α : ℝ}
    {B : I.G.Mt → ℝ} (hF1 : ∀ x, (Fv x).1 = 1) (hFα : ∀ x, (Fv x).2.1 = α)
    (hFB : ∀ x, (Fv x).2.2.1 = B x) (L : ℤ) {x : I.G.Mt} (hx : GoodF D Pf x) :
    (I.G.dev (PLone D Pf Fv L x)).1 - (I.G.dev x).1 =
      fInt α L • (xiCoord D B α x • D.e (Zs D x)) +
        fInt (-1) L • (Real.exp (coordsN D x).1.1 •
          (D.ιQ *ᵥ ((Fv x).2.2.2 - (coordsN D x).1.2.2))) := by
  have h2 := (hx.1.psiN_apply (coordsN D x).1.1 (coordsN D x).1.2.1 (coordsN D x).1.2.2
    (coordsN D x).2).2
  simp only [Prod.mk.eta] at h2
  rw [PsiN_coordsN hx.1] at h2
  unfold PLone
  rw [I.G.dev_aSL, PLglob_eq _ hx]
  set c := coordsN D x with hc
  have h1 := (hx.1.psiN_apply (GfFlow Fv L x c.1).1 (GfFlow Fv L x c.1).2.1
    (GfFlow Fv L x c.1).2.2 c.2).2
  simp only [Prod.mk.eta] at h1
  rw [h1, h2]
  simp only [GfFlow, flowE_apply, gAct_fieldFlow, hF1, hFα, hFB, one_mul, xiCoord]
  have hf : Real.exp (α * (L : ℝ)) = α * fInt α L + 1 := (mul_fInt_add_one α (L : ℝ)).symm
  have hg : Real.exp (-(L : ℝ)) = 1 - fInt (-1) L := by
    have := mul_fInt_add_one (-1) (L : ℝ)
    rw [show (-1 : ℝ) * L = -L by ring] at this
    linarith
  have he : Real.exp (-(L : ℝ)) * Real.exp (c.1.1 + L) = Real.exp c.1.1 := by
    rw [← Real.exp_add]; ring_nf
  rw [smul_smul, he]
  rw [hf, hg, ← hc, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_sub]
  module

/-- `P_L = a_{-L} g_L` stays on the component of the point (`r = 1`: `g_L` adds `L` to `h`, and
`a_{-L}` undoes it) -/
lemma comp_PLone {D : I.CoordData dw dq} {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)}
    (hF1 : ∀ x, (Fv x).1 = 1) (L : ℤ) {x : I.G.Mt} (hx : GoodF D Pf x) :
    I.G.comp (PLone D Pf Fv L x) = I.G.comp x := by
  have h2 := (hx.1.psiN_apply (coordsN D x).1.1 (coordsN D x).1.2.1 (coordsN D x).1.2.2
    (coordsN D x).2).1
  simp only [Prod.mk.eta] at h2
  rw [PsiN_coordsN hx.1] at h2
  unfold PLone
  rw [I.G.comp_a, PLglob_eq _ hx]
  have h1 := (hx.1.psiN_apply (GfFlow Fv L x (coordsN D x).1).1
    (GfFlow Fv L x (coordsN D x).1).2.1 (GfFlow Fv L x (coordsN D x).1).2.2
    (coordsN D x).2).1
  simp only [Prod.mk.eta] at h1
  rw [h1, h2, ← I.G.comp_a, smul_smul, SL2.aSL_mul]
  simp only [GfFlow, flowE_apply, gAct_fieldFlow, hF1, one_mul]
  congr 3
  ring

/-- **The margin of an atlas sheet for the lift `P_L = a_{-L} g_L`, `r = 1`** (tex 2779–2780,
2809–2811, 2814–2816): at a good point `x` of an inner sheet, all of whose deck translates lie
on complete components, if `|f_α(L)| |ξ| ‖e‖ + |f_{-1}(L)| ‖e^h ι_Q (d - z)‖ ≤ δ_i` then `P_L x`
lies in the outer sheet. -/
theorem PLone_mem_Out (𝒜 : SheetAtlas I.G) {D : I.CoordData dw dq}
    {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} {α : ℝ} {B : I.G.Mt → ℝ}
    (hF1 : ∀ x, (Fv x).1 = 1) (hFα : ∀ x, (Fv x).2.1 = α) (hFB : ∀ x, (Fv x).2.2.1 = B x)
    (L : ℤ) (i : 𝒜.ι) {x : I.G.Mt} (hxi : x ∈ 𝒜.In i) (hxc : x ∈ deckComplete I.G)
    (hx : GoodF D Pf x)
    (hδ : |fInt α L| * (|xiCoord D B α x| * ‖D.e (Zs D x)‖) +
      |fInt (-1) L| * ‖Real.exp (coordsN D x).1.1 •
        (D.ιQ *ᵥ ((Fv x).2.2.2 - (coordsN D x).1.2.2))‖ ≤ 𝒜.δ i) :
    PLone D Pf Fv L x ∈ 𝒜.Out i := by
  refine 𝒜.margin i x hxi hxc _ (comp_PLone hF1 L hx) ?_
  rw [dev_PLone_sub hF1 hFα hFB L hx]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  exact hδ

/-- **The second formula of (7.10) for `r = 1`, in the coordinates of the enlarged coset**:
`ξ(P_L x) = e^{αL} ξ(x)` at every good point, for `ξ = e^h (B + α t)` (tex 2749–2751, 2768,
2774: "The second formula follows by substitution, in the same chart at the restored row"). -/
theorem xiCoord_PLone (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    {D : I.CoordData dw dq} {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} {α : ℝ}
    {B : I.G.Mt → ℝ} (hF1 : ∀ x, (Fv x).1 = 1) (hFα : ∀ x, (Fv x).2.1 = α)
    (hFB : ∀ x, (Fv x).2.2.1 = B x) (hBc : ∀ x y, qcP Pf x = qcP Pf y → B x = B y)
    (L : ℤ) {x : I.G.Mt} (hx : GoodF D Pf x) :
    xiCoord D B α (PLone D Pf Fv L x) = Real.exp (α * L) * xiCoord D B α x := by
  unfold xiCoord PLone
  rw [coordsN_aSL, coordsN_PLglob hPc _ hx,
    hBc _ _ ((qcP_aSL _ _).trans (qcP_PLglob (D := D) hPc _ x))]
  simp only [GfFlow, flowE_apply, gAct_fieldFlow, hF1, hFα, hFB, one_mul]
  have h1 := mul_fInt_add_one α (L : ℝ)
  have e : (coordsN D x).1.1 + (L : ℝ) + -(L : ℝ) = (coordsN D x).1.1 := by ring
  rw [e]
  linear_combination (Real.exp (coordsN D x).1.1 * B x) * h1

/-! ### The sheets of a field with `r = 1`, `α ≥ 0` from the atlas -/

/-- **`ξ_j` for `r = 1`, read in the coordinates of the enlarged coset at the point**:
`|ξ_j| = |e^h (B + α t)| ‖e‖` (tex 2747–2751); it does not depend on the index. -/
noncomputable def xiOne (D : I.CoordData dw dq) (B : I.G.Mt → ℝ) (α : ℝ) (_k : ℤ)
    (x : I.G.Mt) : ℝ :=
  xiCoord D B α x * ‖D.e (Zs D x)‖

/-- **`‖ζ_j‖` for `r = 1`**: the norm of `e^h ι_Q (D - z)` (tex 2751: `ζ_j = e^h (D - r z)`). -/
noncomputable def zetaOne (D : I.CoordData dw dq) (Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ))
    (_k : ℤ) (x : I.G.Mt) : ℝ :=
  ‖Real.exp (coordsN D x).1.1 • (D.ιQ *ᵥ ((Fv x).2.2.2 - (coordsN D x).1.2.2))‖

/-- **The second formula of (7.10) for `r = 1`** for `xiOne` (tex 2768). -/
theorem xiOne_PLone (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    {D : I.CoordData dw dq} {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} {α : ℝ}
    {B : I.G.Mt → ℝ} (hF1 : ∀ x, (Fv x).1 = 1) (hFα : ∀ x, (Fv x).2.1 = α)
    (hFB : ∀ x, (Fv x).2.2.1 = B x) (hBc : ∀ x y, qcP Pf x = qcP Pf y → B x = B y)
    (L : ℤ) (k k' : ℤ) {x : I.G.Mt} (hx : GoodF D Pf x) :
    xiOne D B α k' (PLone D Pf Fv L x) = Real.exp (α * L) * xiOne D B α k x := by
  have hq : qcP Pf (PLone D Pf Fv L x) = qcP Pf x :=
    (qcP_aSL _ _).trans (qcP_PLglob (D := D) hPc _ x)
  unfold xiOne
  rw [xiCoord_PLone hPc hF1 hFα hFB hBc L hx, Zs_eq_of_qcP hPc hx hq, mul_assoc]

/-- **One sheet of a field `(1, α, B, D)`, `α ≥ 0`, from the atlas**, for the pinned maps
`P_L = a_{-L} g_L` (`PLone`): inner sheet `In i ∩ G₀`, outer sheet `Out i`. Proved: `margin`
(`PLone_mem_Out`), `PLm` (`PLm_one`), `chi_eq` (deck and flow invariance of `χ`), `PLξ`
(`xiOne_PLone`). Pointwise hypotheses on `G₀`: `hgd`; the three links with the index-zero
quantities `ne_of`, `zeta_le`, `xi_le` ("Under transport they transform by `e^{-j} A(a_{-j})` on
the quotient. In particular `ζ_j = e^{-j} ζ_0`, and `|ξ_j|` decays exponentially at compact
returns, by (5.4)", tex 2752–2756). -/
noncomputable def atlasOneSheet {hP : ProperModDeck I.G} {η : Measure (unitAreaLocus A)}
    (𝒜 : SheetAtlas I.G) (i : 𝒜.ι) {D : I.CoordData dw dq}
    {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} {α : ℝ} {B : I.G.Mt → ℝ}
    {ξ0 ζ0n : I.G.Mt → ℝ} {e : ℕ → I.G.Mt → ℝ}
    (hF1 : ∀ x, (Fv x).1 = 1) (hFα : ∀ x, (Fv x).2.1 = α) (hFB : ∀ x, (Fv x).2.2.1 = B x)
    (hBc : ∀ x y, qcP Pf x = qcP Pf y → B x = B y)
    {G₀ : Set I.G.Mt} (hG₀m : MeasurableSet G₀)
    (hgd : ∀ x ∈ G₀, I.G.pr x ∈ I.G.good ∧ x ∈ deckComplete I.G ∧ GoodF D Pf x)
    (hne : ∀ x ∈ G₀, ∀ j : ℕ, ξ0 (retBack hP j x) ≠ 0 → xiOne D B α j x ≠ 0)
    (hζle : ∀ x ∈ G₀, ∀ j : ℕ,
      zetaOne D Fv j x ≤ Real.exp (-(j : ℝ)) * ζ0n (retBack hP j x))
    (hξle : ∀ x ∈ G₀, ∀ j : ℕ, |xiOne D B α j x| ≤ e j (retBack hP j x))
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hPm : Measurable Pf) (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (hgood : ∀ᵐ p ∂(I.G.lift η), GoodF D Pf p)
    {β : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    {lc : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) (qcP Pf) β lc)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt)
    (hΨ : ∀ᵐ p ∂(I.G.lift η), Ψ p = PsiN D p)
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qcP Pf p) = c • ((theta77 φ (Ψ p) (lc (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (Ψ p))
    (hFvm : Measurable Fv) (hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y)
    {χ : I.G.Mt → ℝ} (hχm : Measurable χ) (hχ : ∀ x y, qcP Pf x = qcP Pf y → χ x = χ y)
    (hdeckχ : ∀ (γ : I.G.Γ) x, χ (γ • x) = χ x)
    (hχdef : ∀ᵐ p ∂(I.G.lift η), ∀ T, MeasurableSet T →
      theta77 φ (Ψ p) (lc (qcP Pf p)) (GfFlow Fv 1 p '' T) =
        ENNReal.ofReal (Real.exp (χ p)) * theta77 φ (Ψ p) (lc (qcP Pf p)) T) :
    OneSheetE hP η (PLone D Pf Fv) (xiOne D B α) (zetaOne D Fv) ξ0 ζ0n e α χ χ where
  I := 𝒜.In i ∩ G₀
  O := 𝒜.Out i
  measurableSet_I := (𝒜.mIn i).inter hG₀m
  measurableSet_O := 𝒜.mOut i
  injOn_O := 𝒜.inj i
  δ := 𝒜.δ i
  δ_pos := 𝒜.hδ i
  margin L j x hx hlt := by
    refine PLone_mem_Out 𝒜 hF1 hFα hFB L i hx.1 (hgd x hx.2).2.1 (hgd x hx.2).2.2 (le_of_lt ?_)
    simpa only [xiOne, zetaOne, abs_mul, abs_norm] using hlt
  PLm L j _ E hE _ := PLm_one I7 GD hPm hPc hgood hdis φ Ψ hΨ h77 hFvm hFv hχm hχ hχdef L j hE
  chi_eq j x hx := by
    obtain ⟨γ, hγ⟩ := exists_deck_retBack (hP := hP) (j := j) (hgd x hx.2).1
    rw [← hγ, hdeckχ, hχ _ _ (qcP_aSL _ x)]
  PLξ L j _ x hx := xiOne_PLone hPc hF1 hFα hFB hBc L _ _ (hgd x hx.2).2.2
  ne_of j x hx := hne x hx.2 j
  zeta_le j x hx := hζle x hx.2 j
  xi_le j x hx := hξle x hx.2 j

/-! ### Measurability, the full-measure set of the lifts, and the limit of step P-7 -/

/-- the lift `P_L = a_{-L} g_L` of a measurable field is measurable -/
theorem measurable_PLone (GD : GeomData I) (D : I.CoordData dw dq) (hPm : Measurable Pf)
    {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} (hFvm : Measurable Fv) (L : ℤ) :
    Measurable (PLone D Pf Fv L) := by
  have h := measurable_GfFlow_uncurry hFvm (L : ℝ)
  have h2 : Measurable (PLglob D Pf (fun y => GfFlow Fv L y)) :=
    measurable_PLglob GD D hPm (by simpa only [GfFlow, flowE_apply] using h)
  exact (I.G.continuous_smul_const _).measurable.comp h2

/-- `xiOne` is measurable (for a measurable coefficient `B`) -/
theorem measurable_xiOne (GD : GeomData I) (D : I.CoordData dw dq) {B : I.G.Mt → ℝ}
    (hB : Measurable B) (α : ℝ) (k : ℤ) : Measurable (xiOne D B α k) := by
  have hc := measurable_coordsN D
  have h1 : Measurable fun x : I.G.Mt => (coordsN D x).1.1 := measurable_fst.fst.comp hc
  have h2 : Measurable fun x : I.G.Mt => (coordsN D x).1.2.1 := measurable_fst.snd.fst.comp hc
  have he : Measurable fun x : I.G.Mt => ‖D.e (Zs D x)‖ :=
    (D.measurable_e.comp (measurable_Zs GD D)).norm
  unfold xiOne xiCoord
  exact ((Real.measurable_exp.comp h1).mul (hB.add (h2.const_mul α))).mul he

/-- **A set of full measure at every index stays of full measure after intersecting with its
preimages under all the lifts `P_L`** (from `null_preimage_PLglob`): the set of the points `x`
with `P_L x ∈ T` for every `L ∈ ℤ`. -/
theorem null_compl_forall_PLglob {η : Measure (unitAreaLocus A)} {D : I.CoordData dw dq}
    {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hPm : Measurable Pf) (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (hgood : ∀ᵐ p ∂(I.G.lift η), GoodF D Pf p)
    {β : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    {lc : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) (qcP Pf) β lc)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt)
    (hΨ : ∀ᵐ p ∂(I.G.lift η), Ψ p = PsiN D p)
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qcP Pf p) = c • ((theta77 φ (Ψ p) (lc (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (Ψ p))
    (hFvm : Measurable Fv) (hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y)
    {χ : I.G.Mt → ℝ} (hχm : Measurable χ) (hχ : ∀ x y, qcP Pf x = qcP Pf y → χ x = χ y)
    (hχdef : ∀ᵐ p ∂(I.G.lift η), ∀ T, MeasurableSet T →
      theta77 φ (Ψ p) (lc (qcP Pf p)) (GfFlow Fv 1 p '' T) =
        ENNReal.ofReal (Real.exp (χ p)) * theta77 φ (Ψ p) (lc (qcP Pf p)) T)
    (j : ℕ) {T : Set I.G.Mt} (hT : rhoLift I.G η j Tᶜ = 0) :
    rhoLift I.G η j {x | ∀ L : ℤ, PLglob D Pf (fun y => GfFlow Fv L y) x ∈ T}ᶜ = 0 := by
  have e : {x | ∀ L : ℤ, PLglob D Pf (fun y => GfFlow Fv L y) x ∈ T}ᶜ =
      ⋃ L : ℤ, PLglob D Pf (fun y => GfFlow Fv L y) ⁻¹' Tᶜ := by
    ext x
    simp
  rw [e]
  exact measure_iUnion_null fun L =>
    null_preimage_PLglob I7 GD hPm hPc hgood hdis φ Ψ hΨ h77 hFvm hFv hχm hχ hχdef L j hT

/-- **The coordinates of `P_L x`, `r = 1`**: `(h, e^{αL} t + f_α(L) B, e^{-L} z + f_{-1}(L) d, u)`
(tex 2725–2727, 2766). -/
theorem coordsN_PLone (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    {D : I.CoordData dw dq} {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} {α : ℝ}
    {B : I.G.Mt → ℝ} (hF1 : ∀ x, (Fv x).1 = 1) (hFα : ∀ x, (Fv x).2.1 = α)
    (hFB : ∀ x, (Fv x).2.2.1 = B x) (L : ℤ) {x : I.G.Mt} (hx : GoodF D Pf x) :
    coordsN D (PLone D Pf Fv L x) =
      (((coordsN D x).1.1, Real.exp (α * L) * (coordsN D x).1.2.1 + fInt α L * B x,
        Real.exp (-(L : ℝ)) • (coordsN D x).1.2.2 + fInt (-1) L • (Fv x).2.2.2),
        (coordsN D x).2) := by
  unfold PLone
  rw [coordsN_aSL, coordsN_PLglob hPc _ hx]
  simp only [GfFlow, flowE_apply, gAct_fieldFlow, hF1, hFα, hFB, one_mul]
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  simp only
  ring

/-- **The limit of step P-7** (tex 2814–2817: "For all positive integers `L` the images under
`P_L` … converge in fiber coordinates to `(h, -B/α, D, u)`"): for `α < 0` and a good point. -/
theorem tendsto_coordsN_PLone (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    {D : I.CoordData dw dq} {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} {α : ℝ} (hα : α < 0)
    {B : I.G.Mt → ℝ} (hF1 : ∀ x, (Fv x).1 = 1) (hFα : ∀ x, (Fv x).2.1 = α)
    (hFB : ∀ x, (Fv x).2.2.1 = B x) {x : I.G.Mt} (hx : GoodF D Pf x) :
    Tendsto (fun L : ℕ => coordsN D (PLone D Pf Fv (L : ℤ) x)) atTop
      (𝓝 (((coordsN D x).1.1, -(B x) / α, (Fv x).2.2.2), (coordsN D x).2)) := by
  have hL : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun L : ℕ => Real.exp (α * (L : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hL.const_mul_atTop_of_neg hα)
  have h2 : Tendsto (fun L : ℕ => Real.exp (-(L : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL)
  have h3 : Tendsto (fun L : ℕ => fInt α (L : ℝ)) atTop (𝓝 (-1 / α)) := by
    have : (fun L : ℕ => fInt α (L : ℝ)) = fun L : ℕ => (Real.exp (α * L) - 1) / α :=
      funext fun L => fInt_of_ne hα.ne _
    rw [this]
    have := (h1.sub_const 1).div_const α
    simpa using this
  have h4 : Tendsto (fun L : ℕ => fInt (-1) (L : ℝ)) atTop (𝓝 1) := by
    have : (fun L : ℕ => fInt (-1) (L : ℝ)) = fun L : ℕ => 1 - Real.exp (-(L : ℝ)) := by
      funext L
      rw [fInt_of_ne (by norm_num : (-1 : ℝ) ≠ 0)]
      rw [show (-1 : ℝ) * L = -L by ring]
      ring
    rw [this]
    simpa using h2.const_sub 1
  have e : (fun L : ℕ => coordsN D (PLone D Pf Fv (L : ℤ) x)) = fun L : ℕ =>
      (((coordsN D x).1.1, Real.exp (α * (L : ℝ)) * (coordsN D x).1.2.1 + fInt α L * B x,
        Real.exp (-(L : ℝ)) • (coordsN D x).1.2.2 + fInt (-1) L • (Fv x).2.2.2),
        (coordsN D x).2) := by
    funext L
    rw [coordsN_PLone hPc hF1 hFα hFB (L : ℤ) hx]
    push_cast
    rfl
  rw [e]
  refine Tendsto.prodMk_nhds (Tendsto.prodMk_nhds tendsto_const_nhds
    (Tendsto.prodMk_nhds ?_ ?_)) tendsto_const_nhds
  · have := (h1.mul_const (coordsN D x).1.2.1).add (h3.mul_const (B x))
    convert this using 2
    ring
  · have := (h2.smul_const (coordsN D x).1.2.2).add (h4.smul_const (Fv x).2.2.2)
    simpa using this

/-! ### The set `G₀` -/

/-- **The set `G₀` of the sheets, constructed** (measure theory): from a measurable set `E` of full
measure for `η̃_j` at every index `j`, the set `G₀ = E ∩ ⋂_L P_L ⁻¹' E` is measurable, its points
`x` have `x ∈ E` and `P_L x ∈ E` for every `L`, and the project-and-return maps visit it almost
surely.  Uses that `P_L` preserves the measure class (`null_compl_forall_PLglob`) and
`(projRet j)_* η̃ = η̃_j` (`Sheets717.map_projRet`). -/
theorem exists_G₀_PLglob {hP : ProperModDeck I.G} {η : Measure (unitAreaLocus A)}
    {D : I.CoordData dw dq} {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)}
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hPm : Measurable Pf) (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (hgood : ∀ᵐ p ∂(I.G.lift η), GoodF D Pf p)
    {β : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    {lc : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) (qcP Pf) β lc)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt)
    (hΨ : ∀ᵐ p ∂(I.G.lift η), Ψ p = PsiN D p)
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qcP Pf p) = c • ((theta77 φ (Ψ p) (lc (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (Ψ p))
    (hFvm : Measurable Fv) (hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y)
    {χ : I.G.Mt → ℝ} (hχm : Measurable χ) (hχ : ∀ x y, qcP Pf x = qcP Pf y → χ x = χ y)
    (hχdef : ∀ᵐ p ∂(I.G.lift η), ∀ T, MeasurableSet T →
      theta77 φ (Ψ p) (lc (qcP Pf p)) (GfFlow Fv 1 p '' T) =
        ENNReal.ofReal (Real.exp (χ p)) * theta77 φ (Ψ p) (lc (qcP Pf p)) T)
    (hgη : ∀ᵐ x ∂η, x ∈ I.G.good) {E : Set I.G.Mt} (hEm : MeasurableSet E)
    (hE : ∀ j : ℕ, rhoLift I.G η j Eᶜ = 0) :
    ∃ G₀ : Set I.G.Mt, MeasurableSet G₀ ∧
      (∀ x ∈ G₀, x ∈ E ∧ ∀ L : ℤ, PLglob D Pf (fun y => GfFlow Fv L y) x ∈ E) ∧
      ∀ j, I.G.lift η (projRet hP j ⁻¹' G₀ᶜ) = 0 := by
  have hPLm : ∀ L : ℤ, Measurable (PLglob D Pf (fun y => GfFlow Fv L y)) := fun L =>
    measurable_PLglob GD D hPm
      (by simpa only [GfFlow, flowE_apply] using measurable_GfFlow_uncurry hFvm (L : ℝ))
  refine ⟨E ∩ ⋂ L : ℤ, PLglob D Pf (fun y => GfFlow Fv L y) ⁻¹' E,
    hEm.inter (MeasurableSet.iInter fun L => hPLm L hEm), fun x hx => ⟨hx.1, fun L => ?_⟩,
    fun j => ?_⟩
  · exact mem_iInter.1 hx.2 L
  · have hm : MeasurableSet (E ∩ ⋂ L : ℤ, PLglob D Pf (fun y => GfFlow Fv L y) ⁻¹' E)ᶜ :=
      (hEm.inter (MeasurableSet.iInter fun L => hPLm L hEm)).compl
    rw [← Measure.map_apply (measurable_projRet hP j) hm, map_projRet hP η hgη j,
      ← rhoLift_natCast]
    have h2 := null_compl_forall_PLglob I7 GD hPm hPc hgood hdis φ Ψ hΨ h77 hFvm hFv hχm hχ
      hχdef j (hE j)
    refine measure_mono_null (fun x hx => ?_) (measure_union_null (hE j) h2)
    by_contra hcon
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hcon
    exact hx ⟨hcon.1, mem_iInter.2 hcon.2⟩

end Sheets717PL
end RationalBilliards
