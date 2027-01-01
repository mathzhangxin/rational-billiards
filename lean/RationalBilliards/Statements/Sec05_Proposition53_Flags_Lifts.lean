/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec05_Lemma52
import RationalBilliards.Statements.Sec10_Lemma101
import RationalBilliards.Sec11_Relative.PencilTailsStratum

/-!
# Proposition 5.3 (i) and (iii) for the points of a stratum

* `Initial.prop_5_3_i` (tex 1698–1712): one flag `F_0 ⊂ F_1 ⊂ … ⊂ F_{2n} = B` for `ν` and all
  earlier laws; every `U`-invariant lift to complete flags is this flag; `F_i^{⊥_B} = F_{2n-i}`; the
  flags at negative times are the transports;
* `Initial.prop_5_3_iii` (tex 1717–1720, 1737–1741): the unique decaying lift of `E_n`, the series
  (5.2), and the `U`-equivariant planes `Ê_i`;
* `Initial.prop_5_3_iii_tail` (tex 1750–1755): the size of the lift.

In (iii) the kernel coordinate is the one in the tangent kernel `K`; the statements in the ambient
norm of the paper are in `Statements/Sec05_Proposition53_FullKernel.lean`.

Part (ii) is `Setting.prop_5_3_ii`.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Cor59Alg MixedCase

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-! ### Part (i) -/

/-- (D) the space of the (not necessarily nested) sequences of planes of dimensions `0, …, 2n`; a
complete flag of `B` is an element with a common base point and with nested planes -/
abbrev FlagSeq : Type := ∀ k : Fin (S.dimB + 1), S.Planes k

variable {S} in
/-- **Proposition 5.3 (i)** (tex 1698–1712).  `ν` satisfies the hypotheses of Theorem 1.10 and
`ρ_s` is the lift to `M̃ / Γ` of `(a_{-s})_* ν`, `s ≥ 0`.  There is **one** family of measurable
fields `F_i` of `i`-planes of `B`, `0 ≤ i ≤ 2n`, the canonical flag of all `ρ_s` (`IsCanonFlag`),
such that for every `s`

1. almost surely `F_0 ⊂ F_1 ⊂ … ⊂ F_{2n}` (for the frames: the frame of `F_i` is the frame of
   `F_{i+1}` times a matrix);
2. it is `U`-equivariant: `F_i(u_t Y) = u_t F_i(Y)` almost surely, for each `t`;
3. "any `U`-invariant lift of `ρ` to complete flags of `B` equals `(F_i)` almost surely": if `σ` is
   a probability measure on complete flags, invariant under `U`, with base law `ρ_s`, then `σ` is
   the image of `ρ_s` under `Y ↦ (F_i(Y))_i`, and `σ`-almost every flag is `(F_i)` at its base
   point;
4. `F_i^{⊥_B} = F_{2n-i}` almost surely, for all `i` (`perpB` is the symplectic complement in `B`);
5. "the flags at negative times are the flat transports of these flags":
   `F_i(a_{-j} Y) = a_{-j} F_i(Y)` almost surely, for each `j ≥ 0`.

In 3 the nestedness of the flags is not needed and not assumed. -/
theorem Initial.prop_5_3_i {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν) :
    ∃ Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k,
      (∀ s : ℕ, S.I.IsCanonFlag S.FI (S.lawAt ν s) Fl) ∧ ∀ s : ℕ,
      (∀ᵐ Y ∂((S.lawAt ν s).map (τB S.FI)), ∀ (i : ℕ) (hi : i + 1 ≤ S.dimB),
        ∃ c : Matrix (Fin (i + 1)) (Fin i) ℝ, frS S.FI i (Fl i (Nat.le_of_succ_le hi) Y).1 =
          frS S.FI (i + 1) (Fl (i + 1) hi Y).1 * c) ∧
      (∀ t : ℝ, ∀ᵐ Y ∂((S.lawAt ν s).map (τB S.FI)), ∀ (i : ℕ) (hi : i ≤ S.dimB),
        Fl i hi (SL2.uSL t • Y) = SL2.uSL t • Fl i hi Y) ∧
      (∀ σ : Measure S.FlagSeq, IsProbabilityMeasure σ →
        (∀ t : ℝ, σ.map (fun z => SL2.uSL t • z) = σ) →
        (∀ᵐ z ∂σ, ∀ k, S.base (z k) = S.base (z 0)) →
        σ.map (fun z => S.base (z 0)) = (S.lawAt ν s).map (τB S.FI) →
        σ = ((S.lawAt ν s).map (τB S.FI)).map
            (fun Y (k : Fin (S.dimB + 1)) => Fl k (Nat.le_of_lt_succ k.2) Y) ∧
          ∀ᵐ z ∂σ, ∀ k : Fin (S.dimB + 1),
            z k = Fl k (Nat.le_of_lt_succ k.2) (S.base (z 0))) ∧
      (∀ᵐ Y ∂((S.lawAt ν s).map (τB S.FI)), ∀ (i : ℕ) (hi : i ≤ S.dimB),
        perpB S.FI i (Fl i hi Y) = Fl (S.dimB - i) (Nat.sub_le _ _) Y) ∧
      ∀ j : ℕ, ∀ᵐ Y ∂((S.lawAt ν s).map (τB S.FI)), ∀ (i : ℕ) (hi : i ≤ S.dimB),
        Fl i hi (SL2.aSL (-(j : ℝ)) • Y) = SL2.aSL (-(j : ℝ)) • Fl i hi Y := by
  have := S.coverFacts
  obtain ⟨Fl, hFl⟩ := h.exists_flag
  refine ⟨Fl, hFl, fun s => ?_⟩
  have hs := h.earlier s
  have := hs.prob
  obtain ⟨Cb, hCb, hL⟩ := hs.exists_law
  obtain ⟨hm, hπ, hFU, hUe, hun, -⟩ := hFl s
  set ρ := (S.lawAt ν s).map (τB S.FI) with hρ
  have hρp : IsProbabilityMeasure ρ := hL.prob
  refine ⟨?_, fun t => ?_, fun σ hσ hσU hσb hσρ => ?_, ?_, fun j => ?_⟩
  · refine ae_all_iff.2 fun i => ?_
    by_cases hi : i + 1 ≤ S.dimB
    · have h1 := ae_nested_stratum S.FI i (fun a : S.Loci => a.1) S.ht S.ht_reg S.loc₀ hi Cb hCb ρ
        hL.uInv hL.height (hm i (Nat.le_of_succ_le hi)) (hπ i (Nat.le_of_succ_le hi))
        (hun i (Nat.le_of_succ_le hi)) (hm (i + 1) hi) (hπ (i + 1) hi) (hun (i + 1) hi)
      exact h1.mono fun Y hY _ => hY
    · exact ae_of_all _ fun Y h => absurd h hi
  · refine ae_all_iff.2 fun i => ?_
    by_cases hi : i ≤ S.dimB
    · exact (hUe i hi t).mono fun Y hY _ => hY
    · exact ae_of_all _ fun Y h => absurd h hi
  · -- uniqueness for the complete flags
    have hbm : ∀ k : ℕ, Measurable fun z : S.Planes k => S.base z := fun k =>
      ((continuous_piB S.FI k).comp continuous_subtypeVal).measurable
    have hsS : ∀ (k : ℕ) (b : SL(2, ℝ)), Measurable fun z : S.Planes k => b • z := fun k b =>
      (((continuous_const_smul b).comp continuous_subtypeVal).subtype_mk _).measurable
    have hall : ∀ᵐ z ∂σ, ∀ k : Fin (S.dimB + 1),
        z k = Fl k (Nat.le_of_lt_succ k.2) (S.base (z 0)) := by
      refine ae_all_iff.2 fun k => ?_
      have hk : (k : ℕ) ≤ S.dimB := Nat.le_of_lt_succ k.2
      have hev : Measurable fun z : S.FlagSeq => z k := measurable_pi_apply k
      -- the marginal is the graph measure of `F_k`
      have h1 : σ.map (fun z => z k) = ρ.map (Fl k hk) := by
        refine hun k hk _ ((Measure.isProbabilityMeasure_map_iff hev.aemeasurable).2 hσ)
          (fun t => ?_) ?_
        · conv_rhs => rw [← hσU t]
          have hUm : Measurable fun z : S.FlagSeq => SL2.uSL t • z :=
            Measurable.of_eval fun k' => (hsS k' _).comp (measurable_pi_apply k')
          rw [Measure.map_map (hsS k _) hev, Measure.map_map hev hUm]
          rfl
        · rw [Measure.map_map (hbm k) hev, ← hσρ]
          exact Measure.map_congr (hσb.mono fun z hz => hz k)
      have h2 : ∀ᵐ w ∂(σ.map fun z => z k), w = Fl k hk (S.base w) := by
        rw [h1]
        have hms : MeasurableSet {w : S.Planes k | w = Fl k hk (S.base w)} :=
          measurableSet_eq_fun measurable_id ((hm k hk).comp (hbm k))
        rw [ae_map_iff (hm k hk).aemeasurable hms]
        refine ae_of_all _ fun Y => ?_
        congr 1
        exact (hπ k hk Y).symm
      filter_upwards [ae_of_ae_map hev.aemeasurable h2, hσb] with z hz hzb
      rw [hz, hzb k]
    refine ⟨?_, hall⟩
    have hFm : Measurable fun Y (k : Fin (S.dimB + 1)) => Fl k (Nat.le_of_lt_succ k.2) Y :=
      Measurable.of_eval fun k => hm k _
    have h0m : Measurable fun z : S.FlagSeq => S.base (z 0) := (hbm 0).comp (measurable_pi_apply 0)
    rw [← hσρ, Measure.map_map hFm h0m]
    conv_lhs => rw [← Measure.map_id (μ := σ)]
    exact Measure.map_congr (hall.mono fun z hz => funext hz)
  · refine ae_all_iff.2 fun i => ?_
    by_cases hi : i ≤ S.dimB
    · have h1 := ae_perpB_eq S.FI i (fun a : S.Loci => a.1) S.ht S.ht_reg S.loc₀ hi ρ (hm i hi)
        (hπ i hi) (hFU i hi) (hm _ (Nat.sub_le _ _)) (hπ _ (Nat.sub_le _ _))
        (hun _ (Nat.sub_le _ _))
      exact h1.mono fun Y hY _ => hY
    · exact ae_of_all _ fun Y h => absurd h hi
  · refine ae_all_iff.2 fun i => ?_
    by_cases hi : i ≤ S.dimB
    · have e : (S.lawAt ν s).map (fun y => SL2.aSL (-(j : ℝ)) • y) = S.lawAt ν (s + j) := by
        rw [lawAt, lawAt, Measure.map_map (measurable_smul_unitArea _) (measurable_smul_unitArea _)]
        congr 1
        funext y
        simp only [Function.comp_apply, ← mul_smul, SL2.aSL_mul]
        congr 2
        push_cast; ring
      have h1 := FlagFlow.canonFlag_map_aSL S.I S.FI (S.lawAt ν s) hs.ae_good (hFl s) (-(j : ℝ))
        (by rw [e]; exact hFl (s + j)) i hi
      exact h1.mono fun Y hY _ => hY
    · exact ae_of_all _ fun Y h => absurd h hi

/-! ### Part (iii) -/

variable {S} in
/-- the frames of the canonical flag at `u_t Y` are the transported frames (Proposition 5.3: the
flag is `U`-equivariant) -/
theorem Initial.ae_Pk_uSL {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k} (hFl : S.I.IsCanonFlag S.FI ν Fl) {k : ℕ}
    (hk : k ≤ S.dimB) (t : ℝ) :
    ∀ᵐ Y ∂ν, ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧
      S.Pk Fl k (SL2.uSL t • Y) = S.I.G.relCocycle.A (SL2.uSL t) Y * S.Pk Fl k Y * c := by
  have h1 := ae_of_ae_map (measurable_τB S.FI).aemeasurable (hFl.2.2.2.1 k hk t)
  filter_upwards [h1, h.ae_good] with Y hfl hY
  have hπ : piB S.FI k (Fl k hk (τB S.FI Y)).1 = τB S.FI Y := hFl.2.1 k hk _
  have e1 : S.I.G.relCocycle.A (SL2.uSL t) Y * S.Pk Fl k Y =
      (orthB S.FI (SL2.uSL t • Y)).transpose *
        (cocB S.FI (SL2.uSL t) (τB S.FI Y) * frS S.FI k (Fl k hk (τB S.FI Y)).1) := by
    rw [S.Pk_eq Fl hk]
    exact balCocycle_mul_relFrame S.FI k _ hY _
  obtain ⟨c, hcu, hfr⟩ := frS_smul_bSub S.FI (SL2.uSL t) (Fl k hk (τB S.FI Y))
  refine ⟨c, hcu, ?_⟩
  rw [e1, S.Pk_eq Fl hk, relFrame, τB_smul S.FI _ hY, hfl, hfr, hπ]
  simp only [Matrix.mul_assoc]

/-- the shear of the relative cocycle along a bounded group element is `O(r_Z⁻²)` (Lemma 5.2) -/
theorem relC_bounded (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : SL(2, ℝ), entrySum b.val ≤ R →
    entrySum (b⁻¹).val ≤ R → ∀ (Z : unitAreaLocus S.P.A), Z ∈ S.I.G.good →
      ∀ w : Fin (S.I.G.V.N - 2) → ℝ, eucl (S.I.G.relCocycle.C b Z *ᵥ w) ≤
        C * ((rsys S.P.𝔐 Z) ^ 2)⁻¹ * eucl w := by
  obtain ⟨C, hC, h⟩ := S.lemma_5_2_bounded R
  refine ⟨C, hC, fun b hb hb' Z hZ w => ?_⟩
  have h1 := h b hb hb' (S.I.G.sec Z) (S.I.G.bframe (S.I.G.sec Z) *ᵥ w)
  have hpr : S.I.G.pr (S.I.G.sec Z) = Z := S.I.G.pr_sec Z hZ.2
  rw [rZ, hpr] at h1
  have e1 : S.I.G.relCocycle.C b Z = S.shearC b (S.I.G.sec Z) * S.I.G.bframe (S.I.G.sec Z) := by
    change S.I.G.shearB b Z = _
    simp only [Cover.shearB, hZ, ite_true, shearC]
  have e2 : S.hodgeN (S.I.G.sec Z) (S.I.G.bframe (S.I.G.sec Z) *ᵥ w) = eucl w := by
    rw [hodgeN, eucl]
    congr 1
    have h3 := S.I.G.bframe_orth (S.I.G.sec Z)
    calc _ = w ⬝ᵥ (((S.I.G.bframe (S.I.G.sec Z))ᵀ * S.I.G.hodgeG (S.I.G.sec Z) *
          S.I.G.bframe (S.I.G.sec Z)) *ᵥ w) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w,
            Matrix.vecMul_transpose]
      _ = _ := by rw [h3, Matrix.one_mulVec]
  rw [e2, Matrix.mulVec_mulVec, ← e1] at h1
  exact h1

variable {S} in
/-- **Proposition 5.3 (iii) with (5.2)** (tex 1717–1720, 1737–1741).  `F_•` is the canonical flag of
`ν` and its earlier laws, `2n = dim B`, `P_k(Z)` a frame of `E_k = F_k` at `Z` in Hodge-orthonormal
coordinates of `B` (`Pk`).  Vectors of `𝓑 = π⁻¹ B` have coordinates `(v, z) ∈ B ⊕ K` in the harmonic
splitting, and `M(b, Z)` is the transport of `𝓑` along `b` (`relCocycle`), `A`, `C` its blocks.  For
every `s ≥ 0` and `(a_{-s})_* ν`-almost every `Z`, for all `1 ≤ k ≤ n` and every `v = P_k(Z) u` in
`E_k(Z)`:

1. the series (5.2) converges, `lift v = - ∑_{l ≥ 0} C(a_{-1}, a_{-l} Z) A(a_{-l}, Z) v`;
2. `(v, lift v)` decays in backward time: `M(a_{-L}, Z)(v, lift v) → 0`;
3. it is the only lift of `v` that decays;
4. the lifted planes `Ê_k = {(v, lift v)}` are nested: `Ê_k ⊂ Ê_{k+1}` for `k + 1 ≤ n`;

and for each `t`, almost surely, `Ê_k(u_t Z) = M(u_t, Z) Ê_k(Z)`: the planes are `U`-equivariant.
`Hk k` is the frame `(P_k, lift P_k)` of `Ê_k`; the case `k = n` is the assertion on `E_n`.

**Difference from the paper.**  There (5.2) is the *ambient* kernel coordinate, in the full kernel
`K_all`, and decay is in the harmonic norm of the relative bundle; here the kernel coordinate is the
one in `K`, and decay is in the `J` norm of Section 5.3.  On compact sets the two norms are
comparable.  The statement in the norm of the paper is `Initial.prop_5_3_iii_full`
(`Statements/Sec05_Proposition53_FullKernel.lean`); it also identifies the two lifts. -/
theorem Initial.prop_5_3_iii {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k}
    (hFl : ∀ s : ℕ, S.I.IsCanonFlag S.FI (S.lawAt ν s) Fl) (s : ℕ) :
    (∀ᵐ Z ∂(S.lawAt ν s), ∀ k : ℕ, 0 < k → 2 * k ≤ S.dimB →
      (∀ u : Fin k → ℝ,
        Tendsto (fun L : ℕ => ∑ l ∈ Finset.range L,
          S.I.G.relCocycle.C (SL2.aSL (-1)) (SL2.aSL (-(l : ℝ)) • Z) *ᵥ
            (S.I.G.relCocycle.A (SL2.aSL (-(l : ℝ))) Z *ᵥ (S.Pk Fl k Z *ᵥ u))) atTop
          (𝓝 (-(S.I.G.relCocycle.lift Z (S.Pk Fl k Z) *ᵥ u))) ∧
        Tendsto (fun L : ℕ => S.I.G.relCocycle.M (SL2.aSL (-(L : ℝ))) Z *ᵥ (S.Hk Fl k Z *ᵥ u))
          atTop (𝓝 0) ∧
        ∀ z : Fin S.I.G.V.r → ℝ,
          Tendsto (fun L : ℕ => S.I.G.relCocycle.M (SL2.aSL (-(L : ℝ))) Z *ᵥ
            Fin.append (S.Pk Fl k Z *ᵥ u) z) atTop (𝓝 0) →
          Fin.append (S.Pk Fl k Z *ᵥ u) z = S.Hk Fl k Z *ᵥ u) ∧
      (2 * (k + 1) ≤ S.dimB → ∃ c : Matrix (Fin (k + 1)) (Fin k) ℝ,
        S.Hk Fl k Z = S.Hk Fl (k + 1) Z * c)) ∧
    ∀ t : ℝ, ∀ᵐ Z ∂(S.lawAt ν s), ∀ k : ℕ, 0 < k → 2 * k ≤ S.dimB →
      ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧
        S.Hk Fl k (SL2.uSL t • Z) = S.I.G.relCocycle.M (SL2.uSL t) Z * S.Hk Fl k Z * c := by
  have := S.coverFacts
  have hs := h.earlier s
  have := hs.prob
  set ρ := S.lawAt ν s with hρ
  set R := S.I.G.relCocycle
  -- the kernel coordinate of the lift
  have hkey := (hFl s).2.2.2.2.2
  have hvec0 : ∀ {d : ℕ} (f : ℕ → Fin d → ℝ), Tendsto (fun L => eucl (f L)) atTop (𝓝 0) →
      Tendsto f atTop (𝓝 0) := by
    intro d f hf
    refine squeeze_zero_norm (fun L => ?_) hf
    exact StageLift.norm_le_sqrt_dot (f L)
  -- the absolute part contracts
  have habs : ∀ᵐ Z ∂ρ, ∀ k : ℕ, 0 < k → 2 * k ≤ S.dimB → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ L : ℕ in atTop, ∀ u : Fin k → ℝ,
        eucl (R.A (SL2.aSL (-(L : ℝ))) Z *ᵥ (S.Pk Fl k Z *ᵥ u)) ≤
          Real.exp (-(δ * L)) * eucl (S.Pk Fl k Z *ᵥ u) := by
    have h1 : ∀ᵐ Z ∂ρ, ∀ k : ℕ, ∀ hk : 0 < k, ∀ h2k : 2 * k ≤ S.dimB, ∀ ε > 0,
        ∀ᶠ j : ℕ in atTop, ∀ v : Fin k → ℝ,
          eucl (Abw S.FI j (τB S.FI Z) *ᵥ (frS S.FI k (Fl k (by omega) (τB S.FI Z)).1 *ᵥ v)) ≤
            Real.exp (j * (-S.lam k + ε)) * eucl (frS S.FI k (Fl k (by omega) (τB S.FI Z)).1 *ᵥ v)
        := by
      refine ae_all_iff.2 fun k => ?_
      by_cases hk : 0 < k ∧ 2 * k ≤ S.dimB
      · have h2 := (S.prop_5_3_ii h Fl hFl hk.1 (i := k) (by omega)).1 s
        exact (ae_of_ae_map (measurable_τB S.FI).aemeasurable h2).mono fun Z hZ _ _ => hZ.2
      · exact ae_of_all _ fun Z h1 h2 => absurd ⟨h1, h2⟩ hk
    filter_upwards [h1, hkey, hs.ae_good] with Z hZ hZ' hgood k hk h2k
    have hkd : k ≤ S.dimB := by omega
    have hlam : 0 < S.lam k := sub_pos.2 (hZ'.1 k hk h2k).1
    refine ⟨S.lam k / 2, by linarith, ?_⟩
    filter_upwards [hZ k hk h2k (S.lam k / 2) (by linarith)] with L hL u
    have e1 := L57R.dot_balCocycle_canon S.I S.FI Fl hkd hgood L u
    have e0 := L57R.dot_balCocycle_canon S.I S.FI Fl hkd hgood 0 u
    have ea : eucl (R.A (SL2.aSL (-(L : ℝ))) Z *ᵥ (S.Pk Fl k Z *ᵥ u)) =
        eucl (Abw S.FI L (τB S.FI Z) *ᵥ (frS S.FI k (Fl k hkd (τB S.FI Z)).1 *ᵥ u)) := by
      rw [eucl, eucl, Matrix.mulVec_mulVec u (Abw S.FI L (τB S.FI Z))]
      exact congrArg Real.sqrt e1
    have eb : eucl (S.Pk Fl k Z *ᵥ u) = eucl (frS S.FI k (Fl k hkd (τB S.FI Z)).1 *ᵥ u) := by
      rw [eucl, eucl]
      refine congrArg Real.sqrt ?_
      have h3 : S.I.G.balCocycle (SL2.aSL (-((0 : ℕ) : ℝ))) Z = 1 := by
        rw [Nat.cast_zero, neg_zero, SL2.aSL_zero]; exact R.A_one Z
      rw [h3, Matrix.one_mulVec, Abw_zero, Matrix.one_mul] at e0
      exact e0
    rw [ea, eb]
    refine (hL u).trans (le_of_eq ?_)
    congr 2; ring
  have habs0 : ∀ᵐ Z ∂ρ, ∀ k : ℕ, 0 < k → 2 * k ≤ S.dimB → ∀ u : Fin k → ℝ,
      Tendsto (fun L : ℕ => R.A (SL2.aSL (-(L : ℝ))) Z *ᵥ (S.Pk Fl k Z *ᵥ u)) atTop (𝓝 0) := by
    filter_upwards [habs] with Z hZ k hk h2k u
    obtain ⟨δ, hδ, hL⟩ := hZ k hk h2k
    refine hvec0 _ (squeeze_zero' (Eventually.of_forall fun _ => eucl_nonneg _)
      (hL.mono fun L hL => hL u) ?_)
    have h5 : Tendsto (fun L : ℕ => Real.exp (-(δ * L))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ))
    simpa using h5.mul_const (eucl (S.Pk Fl k Z *ᵥ u))
  -- the kernel coordinate of the lift tends to zero
  have hker : ∀ᵐ Z ∂ρ, ∀ k : ℕ, 0 < k → 2 * k ≤ S.dimB →
      (∀ u : Fin k → ℝ, Tendsto (fun L : ℕ => kerCoord (R.stepA Z) (R.stepC Z) (S.Pk Fl k Z) L u
        (R.lift Z (S.Pk Fl k Z) *ᵥ u)) atTop (𝓝 0)) ∧
      ∀ (u : Fin k → ℝ) (z : Fin S.I.G.V.r → ℝ), Tendsto (fun L : ℕ =>
        kerCoord (R.stepA Z) (R.stepC Z) (S.Pk Fl k Z) L u z) atTop (𝓝 0) →
          z = R.lift Z (S.Pk Fl k Z) *ᵥ u := by
    filter_upwards [hkey] with Z hZ k hk h2k
    obtain ⟨hlam, hdec, huniq⟩ := hZ.1 k hk h2k
    rw [S.Pk_eq Fl (show k ≤ S.dimB by omega)]
    refine ⟨fun v => ?_, huniq⟩
    set δ := S.I.Λ k - S.I.Λ (k - 1) with hδ
    have hδ0 : 0 < δ := sub_pos.2 hlam
    have h4 : Tendsto (fun L : ℕ => Real.exp (-(δ - δ / 2) * L) * ‖v‖) atTop (𝓝 0) := by
      have h5 : Tendsto (fun L : ℕ => Real.exp (-(δ - δ / 2) * L)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by linarith))
      simpa using h5.mul_const ‖v‖
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [hdec (δ / 2) (by positivity)] with L hL using hL v
  have hMapp : ∀ (L : ℕ) (Z : unitAreaLocus S.P.A) (k : ℕ) (u : Fin k → ℝ)
      (z : Fin S.I.G.V.r → ℝ), R.M (SL2.aSL (-(L : ℝ))) Z *ᵥ Fin.append (S.Pk Fl k Z *ᵥ u) z =
        Fin.append (R.A (SL2.aSL (-(L : ℝ))) Z *ᵥ (S.Pk Fl k Z *ᵥ u))
          (kerCoord (R.stepA Z) (R.stepC Z) (S.Pk Fl k Z) L u z) := by
    intro L Z k u z
    rw [RelCocycle.M, extMat_mulVec, kerCoord_eq_C, add_comm z]
  refine ⟨?_, fun t => ?_⟩
  · filter_upwards [habs0, hker, hkey] with Z hZa hZk hZ k hk h2k
    refine ⟨fun u => ⟨?_, ?_, fun z hz => ?_⟩, fun h2k1 => ?_⟩
    · have h1 := (hZk k hk h2k).1 u
      have h2 := h1.const_add (-(R.lift Z (S.Pk Fl k Z) *ᵥ u))
      rw [add_zero] at h2
      refine h2.congr fun L => ?_
      rw [kerCoord, neg_add_cancel_left]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [RelCocycle.segProd_stepA', RelCocycle.stepC]
    · have h1 := (hZk k hk h2k).1 u
      rw [tendsto_pi_nhds]
      intro i
      simp only [hatFrame_mulVec, hMapp]
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · simpa only [Fin.append_left, Pi.zero_apply] using
          (tendsto_pi_nhds.1 (hZa k hk h2k u)) a
      · simpa only [Fin.append_right, Pi.zero_apply] using (tendsto_pi_nhds.1 h1) a
    · rw [hatFrame_mulVec, (hZk k hk h2k).2 u z ?_]
      rw [tendsto_pi_nhds] at hz ⊢
      intro a
      have h1 := hz (Fin.natAdd _ a)
      simpa only [hMapp, Fin.append_right, Pi.zero_apply] using h1
    · obtain ⟨c, hc1, hc2⟩ := hZ.2 k h2k1
      rw [← S.Pk_eq Fl (show k ≤ S.dimB by omega), ← S.Pk_eq Fl (show k + 1 ≤ S.dimB by omega)]
        at hc1 hc2
      refine ⟨c, FlatGr.mat_ext_mulVec fun v => ?_⟩
      rw [← Matrix.mulVec_mulVec, hatFrame_mulVec, hatFrame_mulVec, hc2]
      conv_lhs => rw [hc1]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  · -- equivariance under `u_t`, by conjugation to bounded steps and the loss of the systole
    have hUm : Measurable fun Z : unitAreaLocus S.P.A => SL2.uSL t • Z :=
      (continuous_const_smul _).measurable
    have hPk : ∀ᵐ Z ∂ρ, ∀ k : ℕ, k ≤ S.dimB → ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧
        S.Pk Fl k (SL2.uSL t • Z) = R.A (SL2.uSL t) Z * S.Pk Fl k Z * c := by
      refine ae_all_iff.2 fun k => ?_
      by_cases hk : k ≤ S.dimB
      · exact (hs.ae_Pk_uSL (hFl s) hk t).mono fun Z hZ _ => hZ
      · exact ae_of_all _ fun Z h => absurd h hk
    have hUρ : ρ.map (fun Z => SL2.uSL t • Z) = ρ := hs.uInv t
    have hker0 := hker
    rw [← hUρ] at hker0
    have hker' := ae_of_ae_map hUm.aemeasurable hker0
    -- the radius along the backward orbit
    obtain ⟨M, hM, hMs⟩ := BackwardMoments.sysmoment S.hg S.hκ S.P.𝔐 (Sat6.hlen S.P.𝔐) ρ hs.sys ρ
      ENNReal.one_ne_top (by rw [one_smul])
    have hrad : ∀ᵐ Z ∂ρ, ∀ n : ℕ, ∀ᶠ L : ℕ in atTop,
        Real.exp (-(1 / ((n : ℝ) + 1) * L)) ≤ rsys S.P.𝔐 (SL2.aSL (-(L : ℝ)) • Z) := by
      refine ae_all_iff.2 fun n => ?_
      have hξ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h1 := L57R.ae_eventually_notMem_of_exp ρ (S := fun L : ℕ => {Z | rsys S.P.𝔐
        (SL2.aSL (-(L : ℝ)) • Z) < Real.exp (-(1 / ((n : ℝ) + 1) * L))})
        (C := 1000 * (M.toReal + 1)) (c := 3 / 2 * (1 / ((n : ℝ) + 1))) (by positivity)
        (fun L => by
          have hLm : Measurable fun Z : unitAreaLocus S.P.A => SL2.aSL (-(L : ℝ)) • Z :=
            (continuous_const_smul _).measurable
          have hLp : IsProbabilityMeasure (ρ.map fun Z => SL2.aSL (-(L : ℝ)) • Z) :=
            (Measure.isProbabilityMeasure_map_iff hLm.aemeasurable).2 inferInstance
          have h2 := measureReal_rsys_lt_le S.hg S.hκ S.P.𝔐 _ hM (hMs L (Nat.cast_nonneg L))
            (1 / ((n : ℝ) + 1) * L)
          refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _)
            (Measure.le_map_apply hLm.aemeasurable {y | rsys S.P.𝔐 y <
              Real.exp (-(1 / ((n : ℝ) + 1) * L))})) (h2.trans (le_of_eq ?_))
          congr 2; ring)
      filter_upwards [h1] with Z hZ
      filter_upwards [hZ] with L hL using not_lt.1 hL
    obtain ⟨C, hC, hbdd⟩ := S.relC_bounded (2 + |t|)
    filter_upwards [hPk, hker, hker', habs, hrad, hs.ae_good] with Z h1 h2 h3 h4 h5 hgood k hk h2k
    obtain ⟨c, hc, hP⟩ := h1 k (by omega)
    refine ⟨c, hc, FlatGr.mat_ext_mulVec fun v => ?_⟩
    set w := c *ᵥ v with hw
    set P := S.Pk Fl k Z
    have hQv : S.Pk Fl k (SL2.uSL t • Z) *ᵥ v = R.A (SL2.uSL t) Z *ᵥ (P *ᵥ w) := by
      rw [hP]; simp only [hw, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hu := (h3 k hk h2k).2 v (R.lift Z P *ᵥ w + R.C (SL2.uSL t) Z *ᵥ (P *ᵥ w)) ?_
    · rw [hatFrame_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hatFrame_mulVec,
        RelCocycle.M, extMat_mulVec, hQv, ← hu]
      exact congrArg (Fin.append _) (add_comm _ _)
    obtain ⟨δ, hδ, hcontr⟩ := h4 k hk h2k
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 4 by positivity)
    -- the error is the shear along the short unipotent segment at `a_{-L} Z`
    have hs0 : ∀ L : ℕ, |Real.exp (2 * -(L : ℝ)) * t| ≤ |t| := fun L => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
      have := Nat.cast_nonneg (α := ℝ) L
      linarith
    have hE : ∀ x : ℝ, |x| ≤ |t| → entrySum (SL2.uSL x).val ≤ 2 + |t| := fun x hx => by
      have : entrySum (SL2.uSL x).val = 2 + |x| := by
        simp [entrySum, Fin.sum_univ_two, SL2.uSL, SL2.u]; ring
      linarith
    have hinv : ∀ x : ℝ, (SL2.uSL x)⁻¹ = SL2.uSL (-x) := fun x => by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [SL2.uSL_mul, add_neg_cancel, SL2.uSL_zero]
    have herr : Tendsto (fun L : ℕ => R.C (SL2.uSL (Real.exp (2 * -(L : ℝ)) * t))
        (SL2.aSL (-(L : ℝ)) • Z) *ᵥ (R.A (SL2.aSL (-(L : ℝ))) Z *ᵥ (P *ᵥ w))) atTop (𝓝 0) := by
      refine hvec0 _ ?_
      have hb : Tendsto (fun L : ℕ => C * eucl (P *ᵥ w) * Real.exp (-(δ / 2 * L))) atTop (𝓝 0) := by
        have h6 : Tendsto (fun L : ℕ => Real.exp (-(δ / 2 * L))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity)))
        simpa using h6.const_mul (C * eucl (P *ᵥ w))
      refine squeeze_zero' (Eventually.of_forall fun _ => eucl_nonneg _) ?_ hb
      filter_upwards [hcontr, h5 n] with L hL1 hL2
      have hg' : SL2.aSL (-(L : ℝ)) • Z ∈ S.I.G.good := (S.I.G.smul_mem_good_iff _ _).2 hgood
      have h6 := hbdd (SL2.uSL (Real.exp (2 * -(L : ℝ)) * t)) (hE _ (hs0 L))
        (by rw [hinv]; exact hE _ (by rw [abs_neg]; exact hs0 L)) _ hg'
        (R.A (SL2.aSL (-(L : ℝ))) Z *ᵥ (P *ᵥ w))
      refine h6.trans ?_
      have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      have h7 : Real.exp (-(δ / 4 * L)) ≤ rsys S.P.𝔐 (SL2.aSL (-(L : ℝ)) • Z) := by
        refine le_trans (Real.exp_le_exp.2 ?_) hL2
        have := mul_le_mul_of_nonneg_right hn.le hL0
        linarith
      have h8 : ((rsys S.P.𝔐 (SL2.aSL (-(L : ℝ)) • Z)) ^ 2)⁻¹ ≤ Real.exp (δ / 2 * L) := by
        rw [show δ / 2 * L = -(((2 : ℕ) : ℝ) * -(δ / 4 * L)) by push_cast; ring, Real.exp_neg,
          Real.exp_natCast_mul]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le h7 2)
      calc _ ≤ C * Real.exp (δ / 2 * L) * (Real.exp (-(δ * L)) * eucl (P *ᵥ w)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h8 hC) (hL1 w) (eucl_nonneg _) (by positivity)
        _ = C * eucl (P *ᵥ w) * (Real.exp (δ / 2 * L) * Real.exp (-(δ * L))) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have h9 := ((h2 k hk h2k).1 w).add herr
    rw [add_zero] at h9
    refine h9.congr fun L => ?_
    rw [kerCoord_eq_C, kerCoord_eq_C, hQv]
    have e1 : R.C (SL2.aSL (-(L : ℝ)) * SL2.uSL t) Z =
        R.C (SL2.aSL (-(L : ℝ))) (SL2.uSL t • Z) * R.A (SL2.uSL t) Z + R.C (SL2.uSL t) Z :=
      R.C_mul _ _ _
    have e2 : R.C (SL2.aSL (-(L : ℝ)) * SL2.uSL t) Z =
        R.C (SL2.uSL (Real.exp (2 * -(L : ℝ)) * t)) (SL2.aSL (-(L : ℝ)) • Z) *
          R.A (SL2.aSL (-(L : ℝ))) Z + R.C (SL2.aSL (-(L : ℝ))) Z := by
      rw [SL2.aSL_mul_uSL_comm]; exact R.C_mul _ _ _
    have e3 := congrArg (fun X => X *ᵥ (P *ᵥ w)) (e1.symm.trans e2)
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at e3
    rw [add_assoc, add_assoc, add_comm (R.C (SL2.uSL t) Z *ᵥ _), e3,
      add_comm (R.C (SL2.aSL (-(L : ℝ))) Z *ᵥ _)]

variable {S} in
/-- **The size of the lift** (tex 1750–1755): "The entire lift has norm at most `C_ξ e^{ξL}` outside
mass `O_ξ(e^{-c_ξ L})`, for any `ξ > 0`", uniformly over the earlier laws, for every `k ≤ n`.  The
kernel coordinate is the one in `K`; in the ambient norm of the paper this is
`Initial.prop_5_3_iii_tail_full` (`Statements/Sec05_Proposition53_FullKernel.lean`). -/
theorem Initial.prop_5_3_iii_tail {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k}
    (hFl : ∀ s : ℕ, S.I.IsCanonFlag S.FI (S.lawAt ν s) Fl) {k : ℕ} (hk : 2 * k ≤ S.dimB)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ L s : ℕ, S.lawAt ν s {Z | ∃ u : Fin k → ℝ,
      C * Real.exp (ξ * L) * eucl (S.Pk Fl k Z *ᵥ u) <
        eucl (S.I.G.relCocycle.lift Z (S.Pk Fl k Z) *ᵥ u)} ≤
          ENNReal.ofReal (C * Real.exp (-c * L)) := by
  have := S.coverFacts
  have := h.prob
  exact Sat8Rel.liftTail_stratum S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support S.hdich
    S.huniq (Sat6.hlen S.P.𝔐) S.I S.FI S.osel ν h.uInv h.sys h.height h.ae_good Fl hFl k
    (by change k ≤ S.dimB / 2; omega) ξ hξ

end Setting

end Sat21
end RationalBilliards
