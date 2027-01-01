/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# One depth for the scales, for the first-row estimate and near the Hodge depth

Tex 1940–1960, 2856–2863 (`W_j = -log D_j`) and 2976–3004. `exists_depth`: one function `W` with
`W_j = j - t + log ‖v_j‖` at a complete visit, for which `⌊W_j - W_J⌋` is a function of the history
at the hits of a patch, `|W_J| ≤ 2N + O(1)` (tex 2989–3004, 3043–3045), and which is at bounded
distance from the Hodge depth on a compact restriction (tex 1950–1952). `FlatLineIn` lists the flat
geometry of the quotient line.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat8Depth

/-! ## The flat norm on the quotient line, by the plaque label -/

section Flat

variable {Z 𝒜 : Type} [MeasurableSpace Z] [MeasurableSpace 𝒜] {n : ℕ}

/-- **The flat line data of a stage** ((G)/(D); tex 1942–1960, 2989–3002).  `H j` are the sources
with a complete visit at time `-j`, `lbl j ω` the plaque label there.  `Fp a ⊃ Gp a` are the planes
`F, G` of a label in the flat frame of its component, `ln a` the unit vector of `F ∩ G^⊥` ("choose
a flat Euclidean norm on `F/G` by the orthogonal representative in `F`", tex 1946–1947), `Tm J j ω`
the matrix `T_{J,j}` of the transport from the visit `J` to the later point at `j ≤ J` ("one knows
`T_{J,j} = 𝖠(a_{J-j}, Z_J)`", tex 2994–2995), `v j ω` the terminal representative of `F_Y/G_Y`
transported to the visit `j`.  Everything is asked at labels of complete visits only. -/
structure FlatLineIn (Z 𝒜 : Type) [MeasurableSpace Z] [MeasurableSpace 𝒜] (n : ℕ) where
  lbl : ℕ → Z → 𝒜
  H : ℕ → Set Z
  Fp : 𝒜 → Submodule ℝ (Fin n → ℝ)
  Gp : 𝒜 → Submodule ℝ (Fin n → ℝ)
  ln : 𝒜 → Fin n → ℝ
  Tm : ℕ → ℕ → Z → Matrix (Fin n) (Fin n) ℝ
  v : ℕ → Z → Fin n → ℝ
  hH : ∀ j, MeasurableSet (H j)
  hlbl : ∀ j, Measurable (lbl j)
  hln : Measurable ln
  hTm : ∀ J j, Measurable (Tm J j)
  hv : ∀ j, Measurable (v j)
  /-- (D) `F = G ⊕ ℝ ln` -/
  hlnF : ∀ j, ∀ ω ∈ H j, Fp (lbl j ω) ≤ Gp (lbl j ω) ⊔ Submodule.span ℝ {ln (lbl j ω)}
  /-- (D) `ln ⟂ G` -/
  hlnG : ∀ j, ∀ ω ∈ H j, ∀ u ∈ Gp (lbl j ω), ln (lbl j ω) ⬝ᵥ u = 0
  /-- (D) `ln` is a unit vector -/
  hln1 : ∀ j, ∀ ω ∈ H j, ln (lbl j ω) ⬝ᵥ ln (lbl j ω) = 1
  /-- (G) the transported terminal representative lies in `F_j ∖ G_j` (equivariance of the flag) -/
  hvF : ∀ j, ∀ ω ∈ H j, v j ω ∈ Fp (lbl j ω)
  hvG : ∀ j, ∀ ω ∈ H j, v j ω ∉ Gp (lbl j ω)
  /-- (G) the transport maps `G_J` into `G_j` -/
  hTG : ∀ J j, j ≤ J → ∀ ω ∈ H j, ω ∈ H J → ∀ u ∈ Gp (lbl J ω), Tm J j ω *ᵥ u ∈ Gp (lbl j ω)
  /-- (G) the representatives are transported by the matrices ("By multiplication of the revealed
  matrices", tex 2994) -/
  hTv : ∀ J j, j ≤ J → ∀ ω ∈ H j, ω ∈ H J → v j ω = Tm J j ω *ᵥ v J ω

namespace FlatLineIn

variable (L : FlatLineIn Z 𝒜 n)

/-- the logarithm of the flat norm of the class of `v_j` in `F_j/G_j` -/
noncomputable def flatLog (j : ℕ) (ω : Z) : ℝ := Real.log |L.ln (L.lbl j ω) ⬝ᵥ L.v j ω|

/-- the logarithm of `‖T_{J,j} : F_J/G_J → F_j/G_j‖`, a function of the two labels and of the
matrix alone -/
noncomputable def ratLog (aj aJ : 𝒜) (T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.log |L.ln aj ⬝ᵥ T *ᵥ L.ln aJ|

lemma measurable_dot {Y : Type*} [MeasurableSpace Y] {f g : Y → Fin n → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun y => f y ⬝ᵥ g y := by
  unfold dotProduct
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

lemma measurable_flatLog (j : ℕ) : Measurable (L.flatLog j) :=
  (continuous_abs.measurable.comp (measurable_dot (L.hln.comp (L.hlbl j)) (L.hv j))).log

lemma measurable_ratLog {Y : Type*} [MeasurableSpace Y] {f g : Y → 𝒜}
    {T : Y → Matrix (Fin n) (Fin n) ℝ} (hf : Measurable f) (hg : Measurable g)
    (hT : ∀ i k, Measurable fun y => T y i k) : Measurable fun y => L.ratLog (f y) (g y) (T y) := by
  have h1 : Measurable fun y => T y *ᵥ L.ln (g y) := Measurable.of_eval fun i =>
    measurable_dot (Measurable.of_eval fun k => hT i k) (L.hln.comp hg)
  exact (continuous_abs.measurable.comp (measurable_dot (L.hln.comp hf) h1)).log

/-- the class of `v_j` does not vanish -/
lemma dot_ne_zero {j : ℕ} {ω : Z} (h : ω ∈ L.H j) : L.ln (L.lbl j ω) ⬝ᵥ L.v j ω ≠ 0 := by
  intro h0
  obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.1 (L.hlnF j ω h (L.hvF j ω h))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have h1 : c = 0 := by
    rw [← he, dotProduct_add, L.hlnG j ω h u hu, dotProduct_smul, L.hln1 j ω h] at h0
    simpa using h0
  apply L.hvG j ω h
  rw [← he, h1]
  simpa using hu

/-- **(eq:WjWJ), the algebra** ("Multiplicativity of one-dimensional norms", tex 2996): the flat
norms at two visits differ by the norm of the transport of the quotient lines, which depends on the
labels and the matrix only -/
theorem flatLog_sub {J j : ℕ} (hjJ : j ≤ J) {ω : Z} (h : ω ∈ L.H j) (h' : ω ∈ L.H J) :
    L.flatLog j ω - L.flatLog J ω = L.ratLog (L.lbl j ω) (L.lbl J ω) (L.Tm J j ω) := by
  have hj := L.dot_ne_zero h
  have hJ := L.dot_ne_zero h'
  obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.1 (L.hlnF J ω h' (L.hvF J ω h'))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hc : L.ln (L.lbl J ω) ⬝ᵥ L.v J ω = c := by
    rw [← he, dotProduct_add, L.hlnG J ω h' u hu, dotProduct_smul, L.hln1 J ω h']
    simp
  have hm : L.ln (L.lbl j ω) ⬝ᵥ L.v j ω =
      c * (L.ln (L.lbl j ω) ⬝ᵥ L.Tm J j ω *ᵥ L.ln (L.lbl J ω)) := by
    rw [L.hTv J j hjJ ω h h', ← he, mulVec_add, dotProduct_add,
      L.hlnG j ω h _ (L.hTG J j hjJ ω h h' u hu), mulVec_smul, dotProduct_smul, zero_add,
      smul_eq_mul]
  rw [hm] at hj
  rw [flatLog, flatLog, ratLog, hc, hm, abs_mul,
    Real.log_mul (abs_ne_zero.2 (left_ne_zero_of_mul hj)) (abs_ne_zero.2 (right_ne_zero_of_mul hj))]
  ring

open Classical in
/-- **the depth**: `W_0 = 0`; at a complete visit `j ≥ 1` the flat norm of the plaque label and the
terminal term `t`; elsewhere the Hodge depth ("Extend the depth arbitrarily outside hits",
tex 2907) -/
noncomputable def depth (W₀ : ℕ → Z → ℝ) (t : Z → ℝ) (j : ℕ) (ω : Z) : ℝ :=
  if j = 0 then 0 else if ω ∈ L.H j then (j : ℝ) - t ω + L.flatLog j ω else W₀ j ω

variable {L} {W₀ : ℕ → Z → ℝ} {t : Z → ℝ}

lemma depth_zero (ω : Z) : L.depth W₀ t 0 ω = 0 := by simp [depth]

lemma depth_of_mem {j : ℕ} (hj : 1 ≤ j) {ω : Z} (h : ω ∈ L.H j) :
    L.depth W₀ t j ω = (j : ℝ) - t ω + L.flatLog j ω := by
  simp [depth, h, Nat.one_le_iff_ne_zero.1 hj]

lemma measurable_depth (hW₀ : ∀ j, Measurable (W₀ j)) (ht : Measurable t) (j : ℕ) :
    Measurable (L.depth W₀ t j) := by
  unfold depth
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]
    exact measurable_const
  · simp only [hj, ↓reduceIte]
    exact Measurable.ite (L.hH j) ((measurable_const.sub ht).add (L.measurable_flatLog j)) (hW₀ j)

/-- **the terminal norm cancels** (tex 3001–3004): the depths at two complete visits differ by a
function of the labels and the transport matrix -/
theorem depth_sub {J j : ℕ} (hj : 1 ≤ j) (hjJ : j ≤ J) {ω : Z} (h : ω ∈ L.H j) (h' : ω ∈ L.H J) :
    L.depth W₀ t j ω - L.depth W₀ t J ω =
      (j : ℝ) - J + L.ratLog (L.lbl j ω) (L.lbl J ω) (L.Tm J j ω) := by
  rw [depth_of_mem hj h, depth_of_mem (hj.trans hjJ) h', ← L.flatLog_sub hjJ h h']
  ring

end FlatLineIn

open FlatLineIn in
/-- **One depth with the three properties** (tex 1940–1960, 2995–3004, 3043–3045).

Inputs: the flat line data `L` (G/D); the Hodge depth `W₀` with `W₀ 0 = 0`, written at the complete
visits as `W₀_j = j - tH + eH_j` (`tH`, `eH_j` the logarithms of the Hodge norms of the
representative at the two ends); the terminal flat norm `tF` ("in a fixed flat chart") at distance
at most `Ct` from `tH` on a set `Kt` of terminal points (compactness, (G)); the comparison of the
flat and the Hodge norm on the visits `Kv` in the compact restriction ((G), tex 1950–1951).

Conclusions: (0) `W` is measurable and `W_0 = 0`; (1) bounded distance from `W₀` on `Kv`
(`DepthCmp`); (2) on `Kt` the depth is the flat one at both ends, exactly (tex 3383–3396);
(3) differences at complete visits are functions of the labels and the matrix (what `hvF` needs);
(4) `|W_j| ≤ c j + C` at every set of visits where the norms are comparable and the Hodge depth has
such a bound (what `hrec` needs). -/
theorem exists_depth (L : FlatLineIn Z 𝒜 n) {W₀ : ℕ → Z → ℝ} (hW₀ : ∀ j, Measurable (W₀ j))
    (hW₀0 : ∀ ω, W₀ 0 ω = 0) {tH tF : Z → ℝ} (htH : Measurable tH) (htF : Measurable tF)
    {eH : ℕ → Z → ℝ} (hW₀e : ∀ j, ∀ ω ∈ L.H j, W₀ j ω = (j : ℝ) - tH ω + eH j ω)
    {Kt : Set Z} (hKt : MeasurableSet Kt) {Ct : ℝ} (hCt : ∀ ω ∈ Kt, |tF ω - tH ω| ≤ Ct)
    {Kv : ℕ → Set Z} {Ce : ℝ} (hCe : ∀ j, ∀ ω ∈ Kv j ∩ L.H j, |L.flatLog j ω - eH j ω| ≤ Ce) :
    ∃ W : ℕ → Z → ℝ, (∀ j, Measurable (W j)) ∧ (∀ ω, W 0 ω = 0) ∧
      (∃ C : ℝ, ∀ j, ∀ ω ∈ Kv j, |W j ω - W₀ j ω| ≤ C) ∧
      (∀ j, 1 ≤ j → ∀ ω ∈ L.H j ∩ Kt, W j ω = (j : ℝ) - tF ω + L.flatLog j ω) ∧
      (∀ J j, 1 ≤ j → j ≤ J → ∀ ω ∈ L.H j, ω ∈ L.H J → W j ω - W J ω =
        (j : ℝ) - J + L.ratLog (L.lbl j ω) (L.lbl J ω) (L.Tm J j ω)) ∧
      (∀ (Hs : ℕ → Set Z) (C c C' : ℝ), (∀ j, Hs j ⊆ L.H j) →
        (∀ j, ∀ ω ∈ Hs j, |L.flatLog j ω - eH j ω| ≤ C) →
        (∀ j, ∀ ω ∈ Hs j, |W₀ j ω| ≤ c * j + C') →
        ∀ j, ∀ ω ∈ Hs j, |W j ω| ≤ c * j + (|C'| + |C| + |Ct|)) := by
  classical
  set t : Z → ℝ := fun ω => if ω ∈ Kt then tF ω else tH ω with ht
  have htm : Measurable t := Measurable.ite hKt htF htH
  have htd : ∀ ω, |t ω - tH ω| ≤ |Ct| := fun ω => by
    by_cases h : ω ∈ Kt
    · simp only [ht, h, ↓reduceIte]
      exact (hCt ω h).trans (le_abs_self _)
    · simp only [ht, h, ↓reduceIte, sub_self, abs_zero, abs_nonneg]
  have hdist : ∀ j ω C, (ω ∈ L.H j → |L.flatLog j ω - eH j ω| ≤ C) →
      |L.depth W₀ t j ω - W₀ j ω| ≤ |C| + |Ct| := by
    intro j ω C h
    have hnn : 0 ≤ |C| + |Ct| := by positivity
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [depth_zero, hW₀0, sub_self, abs_zero]
      exact hnn
    by_cases hH : ω ∈ L.H j
    · rw [depth_of_mem hj hH, hW₀e j ω hH]
      have e : (j : ℝ) - t ω + L.flatLog j ω - (j - tH ω + eH j ω) =
          (L.flatLog j ω - eH j ω) - (t ω - tH ω) := by ring
      rw [e]
      exact (abs_sub _ _).trans (add_le_add ((h hH).trans (le_abs_self _)) (htd ω))
    · have e : L.depth W₀ t j ω = W₀ j ω := by
        simp [depth, hH, Nat.pos_iff_ne_zero.1 hj]
      rw [e, sub_self, abs_zero]
      exact hnn
  refine ⟨L.depth W₀ t, measurable_depth hW₀ htm, depth_zero, ⟨|Ce| + |Ct|, fun j ω hω =>
    hdist j ω Ce fun h => hCe j ω ⟨hω, h⟩⟩, fun j hj ω hω => ?_, fun J j hj hjJ ω h h' =>
    depth_sub hj hjJ h h', fun Hs C c C' _ hC hb j ω hω => ?_⟩
  · rw [depth_of_mem hj hω.1]
    simp only [ht, hω.2, ↓reduceIte]
  · have h1 := hdist j ω C fun _ => hC j ω hω
    have h2 := hb j ω hω
    have h3 := abs_sub_abs_le_abs_sub (L.depth W₀ t j ω) (W₀ j ω)
    linarith [le_abs_self C']

end Flat

end Sat8Depth
end RationalBilliards
