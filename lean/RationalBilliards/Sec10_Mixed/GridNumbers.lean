/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.RowPackingPlaneData

/-!
# The numbers of the grid of a mixed stage

Paper, tex 4149-4168, 4418-4430, 4448-4484.

"We work at late retained hits, where `|α|` is arbitrarily small" (tex 4149).  With the bounds
`|y| ≤ C`, `|α| ≤ δ` of the restriction (`Sat16Mix.LowV`) every condition of `Sat15Mix.NearNum` and
`Sat15Mix.PlaneNum` "at every retained source" is one inequality between numbers, at the first late
visit `j₀`:

* `NearNum0`, `NearNum0.toNear`; `PlaneNum0`, `PlaneNum0.toPlane`;
* `exists_late_numbers`: for given meshes and constants the conditions that tend to zero hold for
  all small `δ` and late `j₀`, so the prover meets them by "work at late visits".
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat16Mix

open DiscreteAssembly DiscreteLoss MixedAssembly MixedRelCounts StratumMixed Sat11Com
  Sat12Mix StageIncV3 Sat13Mix MixedCase StageMixedV6 StageMixedV7 StageGraphObjs LabelMeas
  StageDiscV7 Sat9Mix Sat14Mix MixedForecast StageMixedV8 Sat15Mix

/-- **The numbers of the two successor estimates** (classes: `hc` (C), `hsm` (C), `hrt` (C), `hR₁`
(C), `hR₂` (C); tex 4425-4427, 4460-4482): `CJ` the norm of the form, `C` the bound of the second
rows, `δ` that of `|α|`, `j₀` the first late visit, the rest as in `Sat15Mix.NearNum` -/
structure NearNum0 (K : MixedConstants) (h : ℕ) (CJ C δ : ℝ) (j₀ : ℕ) (Cs Cp : ℝ) (T : MixPar)
    (cz ct R : ℝ) (q : Bool) : Prop where
  hc : 0 ≤ T.c ∧ 0 ≤ T.cr ∧ 0 ≤ T.Cu ∧ 0 ≤ T.Cw
  hsm : hSize Cs (CJ * C) T.Cu Cp 1 * (T.c * Real.exp (-(j₀ : ℝ)) * δ) * Cs +
      (CJ * C * T.Cw + 1) * (T.cr * Real.exp (-(j₀ : ℝ))) ≤ smallC K h
  hrt : q = true → Cs * T.c * δ ≤ Real.exp (-(10 * (h : ℝ))) * T.cr
  hR₁ : 4 * (2 * (CJ * C * T.Cu * Cp + K.C * K.C * K.Cα)) * (Cs * T.c) * Real.exp 1 ≤ R * cz
  hR₂ : q = true → 4 * (2 * (CJ * C * T.Cw + K.C * K.C *
    (1 + hSize Cs (CJ * C) T.Cu Cp 1))) * T.cr ≤ R * ct

/-- the numbers at every retained source -/
noncomputable def NearNum0.toNear {X 𝒜 : Type} {K : MixedConstants} {h : ℕ}
    {J : Matrix (Fin K.d) (Fin K.d) ℝ} {Ret : ℕ → ℕ → Set X} {lb : ℕ → X → ℕ × 𝒜}
    {al : ℕ × 𝒜 → ℝ} {yv : ℕ × 𝒜 → Fin K.d → ℝ} {C δ Cs Cp : ℝ} {j₀ : ℕ} {T : MixPar}
    {cz ct R : ℝ} {q : Bool} (N : NearNum0 K h (matN J) C δ j₀ Cs Cp T cz ct R q) (hC : 0 ≤ C)
    (hCs : 0 ≤ Cs) (hCp : 0 ≤ Cp) (hj : ∀ N j, ∀ ω ∈ Ret N j, j₀ ≤ j)
    (hy : ∀ N j, ∀ ω ∈ Ret N j, eucl (yv (lb j ω)) ≤ C)
    (ha : ∀ N j, ∀ ω ∈ Ret N j, |al (lb j ω)| ≤ δ) :
    NearNum (K := K) h J Ret lb al yv Cs Cp T cz ct R q where
  Cy := C
  hCy := ⟨hC, hy⟩
  hc := N.hc
  hsm := fun n j ω hω => by
    refine le_trans ?_ N.hsm
    obtain ⟨h1, h2, h3, h4⟩ := N.hc
    have hJ := matN_nonneg J
    have hS : 0 ≤ hSize Cs (matN J * C) T.Cu Cp 1 := by unfold hSize; positivity
    have he : Real.exp (-(j : ℝ)) ≤ Real.exp (-(j₀ : ℝ)) :=
      Real.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 (hj n j ω hω)))
    have hα := ha n j ω hω
    have hα0 := abs_nonneg (al (lb j ω))
    gcongr
  hrt := fun hq n j ω hω => le_trans (mul_le_mul_of_nonneg_left (ha n j ω hω)
    (mul_nonneg hCs N.hc.1)) (N.hrt hq)
  hR₁ := N.hR₁
  hR₂ := N.hR₂

/-- **The numbers of the plane data for `ℓ > 0`** (classes: `hKC` (C), `hmesh` (C), `hh` (C), `hCm`
(C); tex 4418-4430): `C` the bound of the second rows, `δ` that of `|α|`, `κ₁` the constant of the
transversality of `v̂ + z₀`, the rest as in `Sat15Mix.PlaneNum` -/
structure PlaneNum0 (K : MixedConstants) (h : ℕ) (C δ κ₁ : ℝ) (j₀ : ℕ) (ρb cz ct Cm : ℝ) :
    Prop where
  hKC : K.d * C < K.C₀
  hmesh : cz * Real.exp (-(j₀ : ℝ)) * δ + ct * Real.exp (-(j₀ : ℝ)) ≤
    ρb * Real.exp (-(4 * (h : ℝ)))
  hh : 4 * K.d * K.C ^ 2 ≤ Real.exp (2 * h) ∧ 2 * K.d ≤ Real.exp (4 * h)
  hCm : 2 * κ₁ ≤ Real.exp Cm

/-- the numbers at every retained source -/
noncomputable def PlaneNum0.toPlane {𝒳 𝒜 : Type} {n : ℕ} {K : MixedConstants} {h : ℕ}
    {Ret : ℕ → ℕ → Set 𝒳} {lb : ℕ → 𝒳 → ℕ × 𝒜} {F : ℕ × 𝒜 → Matrix (Fin K.d) (Fin n) ℝ}
    {v : ℕ × 𝒜 → Fin K.d → ℝ} {al : ℕ × 𝒜 → ℝ} {yv : ℕ × 𝒜 → Fin K.d → ℝ} {C δ κ₁ : ℝ} {j₀ : ℕ}
    {ρb cz ct Cm : ℝ} (P : PlaneNum0 K h C δ κ₁ j₀ ρb cz ct Cm) (hC : 0 ≤ C) (hκ : 0 < κ₁)
    (hcz : 0 < cz) (hct : 0 < ct) (hj : ∀ N j, ∀ ω ∈ Ret N j, j₀ ≤ j)
    (hy : ∀ N j, ∀ ω ∈ Ret N j, eucl (yv (lb j ω)) ≤ C)
    (ha : ∀ N j, ∀ ω ∈ Ret N j, |al (lb j ω)| ≤ δ)
    (hfar : ∀ N j, ∀ ω ∈ Ret N j, ∀ c, κ₁⁻¹ ≤ eucl (v (lb j ω) - F (lb j ω) *ᵥ c)) :
    PlaneNum K h Ret lb F v al yv ρb cz ct Cm where
  Cy := C
  hCy := ⟨hC, hy⟩
  hKC := P.hKC
  hmesh := fun n j ω hω => by
    refine le_trans ?_ P.hmesh
    have he : Real.exp (-(j : ℝ)) ≤ Real.exp (-(j₀ : ℝ)) :=
      Real.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 (hj n j ω hω)))
    have hα := ha n j ω hω
    have hα0 := abs_nonneg (al (lb j ω))
    gcongr
  hh := P.hh
  δe := κ₁⁻¹
  hδe := inv_pos.2 hκ
  hfar := hfar
  hCm := by rw [div_inv_eq_mul]; exact P.hCm

/-- **"We work at late retained hits"** (tex 4149-4150, 4425-4427, 4460-4461): for given constants
and meshes with `c_r > 0` the inequalities that contain `|α| ≤ δ` or `e^{-j₀}` hold for some `δ > 0`
and all late `j₀`: the splitting is stable, the graphs are small, `r_j ≤ e^{-10h} t_j`, the meshes
are small against the row bins -/
theorem exists_late_numbers {d a₁ a₂ a₃ s₀ e₁ e₂ e₃ cz ct : ℝ} (hs : 0 < s₀) (he₁ : 0 < e₁)
    (he₂ : 0 < e₂) (he₃ : 0 < e₃) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ a₃ * δ ≤ e₁ ∧ ∀ᶠ j₀ : ℕ in atTop,
      d * (cz * Real.exp (-(j₀ : ℝ)) * δ + ct * Real.exp (-(j₀ : ℝ))) ≤ e₃ ∧
      a₁ * Real.exp (-(j₀ : ℝ)) * δ + a₂ * Real.exp (-(j₀ : ℝ)) ≤ s₀ ∧
      cz * Real.exp (-(j₀ : ℝ)) * δ + ct * Real.exp (-(j₀ : ℝ)) ≤ e₂ := by
  obtain ⟨δ, h1, h2, h3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ a₃ * δ ≤ e₁ := by
    refine ⟨min 1 (e₁ / (|a₃| + 1)), by positivity, min_le_left _ _, ?_⟩
    have h0 : 0 < |a₃| + 1 := by positivity
    calc a₃ * min 1 (e₁ / (|a₃| + 1)) ≤ (|a₃| + 1) * (e₁ / (|a₃| + 1)) :=
          mul_le_mul (by linarith [le_abs_self a₃]) (min_le_right _ _) (by positivity) h0.le
      _ = e₁ := by field_simp
  refine ⟨δ, h1, h2, h3, ?_⟩
  have hexp : Tendsto (fun j : ℕ => Real.exp (-(j : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have t1 : Tendsto (fun j : ℕ => cz * Real.exp (-(j : ℝ)) * δ + ct * Real.exp (-(j : ℝ))) atTop
      (𝓝 0) := by simpa using ((hexp.const_mul cz).mul_const δ).add (hexp.const_mul ct)
  have t2 : Tendsto (fun j : ℕ => a₁ * Real.exp (-(j : ℝ)) * δ + a₂ * Real.exp (-(j : ℝ))) atTop
      (𝓝 0) := by simpa using ((hexp.const_mul a₁).mul_const δ).add (hexp.const_mul a₂)
  have t3 : Tendsto (fun j : ℕ => d * (cz * Real.exp (-(j : ℝ)) * δ + ct * Real.exp (-(j : ℝ))))
      atTop (𝓝 0) := by simpa using t1.const_mul d
  filter_upwards [t1.eventually (ge_mem_nhds he₂), t2.eventually (ge_mem_nhds hs),
    t3.eventually (ge_mem_nhds he₃)] with j k1 k2 k3
  exact ⟨k3, k2, k1⟩

end Sat16Mix
end RationalBilliards
