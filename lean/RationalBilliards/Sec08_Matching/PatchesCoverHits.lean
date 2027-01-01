/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.HitUniformity

/-!
# A family of patches covering almost every hit, and `huni` on patch hits

Section 8.2 (tex 2936–2955): "Use one fixed patch at a time … A *hit* `H_j` requires that the
earlier label belongs to the patch and `z ∈ I`". Countably many inner patches cover almost every
centre, finitely many cover all but a small mass, and on the hits of a patch the coordinate `z` is
uniform given the label.
-/

open MeasureTheory Set
open scoped ENNReal

namespace RationalBilliards
namespace GeomPatches

open GeomCharts

section Abstract

variable {n p : ℕ} {fr : Fin p → Fin n → ℝ} {L : ℝ}

theorem measurableSet_Ib : MeasurableSet (Ib p) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem sh_sub (s t : Fin p → ℝ) : sh fr L (s - t) = sh fr L s - sh fr L t := by
  simp only [sh, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, smul_sub]

end Abstract

section Geom

open Dynamics Moduli Thm18 StratumCharts PlaqueLabel GeomAtlas
open scoped MatrixGroups

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- the same atlas data with another cube side `L'` -/
def withSide (D : AtlasData I.G lab Wst p) (L' : ℝ) (hL' : 0 < L') : AtlasData I.G lab Wst p :=
  { D with L := L', hL := hL' }

@[simp] theorem withSide_L (D : AtlasData I.G lab Wst p) (L' : ℝ) (hL' : 0 < L') :
    (withSide D L' hL').L = L' := rfl

@[simp] theorem withSide_F (D : AtlasData I.G lab Wst p) (L' : ℝ) (hL' : 0 < L') :
    (withSide D L' hL').F = D.F := rfl

/-! ### Cube sides per box -/

end Geom

section Bridge

open ProbabilityTheory GeomAtlas

variable {Ω 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] {d : ℕ}

instance isProbabilityMeasure_volume_Icc :
    IsProbabilityMeasure (volume.restrict (Icc (0 : Fin d → ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc_pi]; simp⟩

/-- **Uniqueness of the disintegration** (the bridge from `FlatLaw` to the conditional law):
if `Z` is uniform on `[0,1]^d` and independent of `V`, then given `V` almost surely the
conditional law of `Z` (`Measure.condKernel`) is the uniform law. -/
theorem condKernel_eq_of_flatLaw (ρ : Measure Ω) [IsFiniteMeasure ρ] {V : Ω → 𝒜}
    {Z : Ω → Fin d → ℝ} (hV : Measurable V) (hZ : Measurable Z) (h : FlatLaw ρ V Z) :
    ∀ᵐ a ∂(ρ.map fun ω => (V ω, Z ω)).fst,
      (ρ.map fun ω => (V ω, Z ω)).condKernel a = volume.restrict (Icc (0 : Fin d → ℝ) 1) := by
  have hfst : (ρ.map fun ω => (V ω, Z ω)).fst = ρ.map V := Measure.fst_map_prodMk hV hZ
  have hκ : (ρ.map fun ω => (V ω, Z ω)) = (ρ.map fun ω => (V ω, Z ω)).fst ⊗ₘ
      Kernel.const 𝒜 (volume.restrict (Icc (0 : Fin d → ℝ) 1)) := by
    rw [Measure.compProd_const, hfst]
    exact h
  filter_upwards [eq_condKernel_of_measure_eq_compProd _ hκ] with a ha
  rw [← ha, Kernel.const_apply]

/-- the cube cell of a hit coordinate: each coordinate cut into `N + 1` equal intervals
(`StageChartsV2.cubeCell`) -/
noncomputable def cubeCells (N : ℕ) (z : Fin d → ℝ) : Fin d → Fin (N + 1) :=
  fun k => StageChartsV2.cubeCell N (z k)

private theorem cell1_sub (N : ℕ) (c : Fin (N + 1)) :
    Ico ((c : ℝ) / (N + 1)) (((c : ℝ) + 1) / (N + 1)) ⊆
      {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ StageChartsV2.cubeCell N t = c} := by
  intro t ht
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hc : (c : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 c.2
  have h1 : (c : ℝ) ≤ ((N : ℝ) + 1) * t := by
    have := (div_le_iff₀ hN).1 ht.1; linarith
  have h2 : ((N : ℝ) + 1) * t < (c : ℝ) + 1 := by
    have := (lt_div_iff₀ hN).1 ht.2; linarith
  have h0 : (0 : ℝ) ≤ t := by
    have : (0 : ℝ) ≤ (c : ℝ) / (N + 1) := by positivity
    linarith [ht.1]
  have hlt : t < 1 := by
    have : ((c : ℝ) + 1) / (N + 1) ≤ 1 := by rw [div_le_one hN]; linarith
    linarith [ht.2]
  refine ⟨⟨h0, hlt.le⟩, Fin.ext ?_⟩
  rw [StageChartsV2.cubeCell_val ⟨h0, hlt⟩, Nat.floor_eq_iff (by positivity)]
  exact ⟨h1, h2⟩

private theorem cell1_sup (N : ℕ) (c : Fin (N + 1)) :
    {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ StageChartsV2.cubeCell N t = c} ⊆
      Icc ((c : ℝ) / (N + 1)) (((c : ℝ) + 1) / (N + 1)) := by
  rintro t ⟨ht, rfl⟩
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h0 : (0 : ℝ) ≤ ((N : ℝ) + 1) * t := mul_nonneg hN.le ht.1
  have hv : ((StageChartsV2.cubeCell N t : Fin (N + 1)) : ℕ) = min N ⌊((N : ℝ) + 1) * t⌋₊ := rfl
  have hfl := Nat.floor_le h0
  have hfl2 := Nat.lt_floor_add_one (((N : ℝ) + 1) * t)
  have key : (((StageChartsV2.cubeCell N t : Fin (N + 1)) : ℕ) : ℝ) ≤ ((N : ℝ) + 1) * t ∧
      ((N : ℝ) + 1) * t ≤ (((StageChartsV2.cubeCell N t : Fin (N + 1)) : ℕ) : ℝ) + 1 := by
    rcases le_total ⌊((N : ℝ) + 1) * t⌋₊ N with hle | hle
    · rw [hv, min_eq_right hle]; exact ⟨hfl, hfl2.le⟩
    · rw [hv, min_eq_left hle]
      have h1 : (N : ℝ) ≤ ⌊((N : ℝ) + 1) * t⌋₊ := by exact_mod_cast hle
      constructor
      · linarith
      · nlinarith [ht.2]
  exact ⟨(div_le_iff₀ hN).2 (by linarith [key.1]), (le_div_iff₀ hN).2 (by linarith [key.2])⟩

private theorem volume_cell1 (N : ℕ) (c : Fin (N + 1)) :
    volume {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ StageChartsV2.cubeCell N t = c} =
      ((N : ℝ≥0∞) + 1)⁻¹ := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hlen : ((c : ℝ) + 1) / (N + 1) - (c : ℝ) / (N + 1) = 1 / ((N : ℝ) + 1) := by
    field_simp; ring
  have hval : ENNReal.ofReal (1 / ((N : ℝ) + 1)) = ((N : ℝ≥0∞) + 1)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hN]
    congr 1
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  refine le_antisymm ?_ ?_
  · refine (measure_mono (cell1_sup N c)).trans ?_
    rw [Real.volume_Icc, hlen, hval]
  · refine le_trans ?_ (measure_mono (cell1_sub N c))
    rw [Real.volume_Ico, hlen, hval]

/-- **The volume of a cube cell**: the uniform law on `[0,1]^d` gives each of the `(N+1)^d`
cells the mass `1/(N+1)^d` ("Subdivide `I` into `N^p` equal cubes", tex 2985). -/
theorem volume_cubeCells (N : ℕ) (c : Fin d → Fin (N + 1)) :
    volume.restrict (Icc (0 : Fin d → ℝ) 1) (cubeCells N ⁻¹' {c}) =
      (Fintype.card (Fin d → Fin (N + 1)) : ℝ≥0∞)⁻¹ := by
  have he : cubeCells N ⁻¹' {c} ∩ Icc (0 : Fin d → ℝ) 1 =
      pi univ fun k => {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ StageChartsV2.cubeCell N t = c k} := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, ← pi_univ_Icc, mem_pi,
      mem_univ, true_imp_iff, Pi.zero_apply, Pi.one_apply]
    constructor
    · rintro ⟨hc, hI⟩ k
      exact ⟨hI k, by rw [← hc]; rfl⟩
    · intro h
      exact ⟨funext fun k => (h k).2, fun k => (h k).1⟩
  rw [Measure.restrict_apply' measurableSet_Icc, he, volume_pi_pi]
  simp only [volume_cell1, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun]
  rw [← ENNReal.inv_pow]
  push_cast
  rfl

end Bridge

end GeomPatches
end RationalBilliards
