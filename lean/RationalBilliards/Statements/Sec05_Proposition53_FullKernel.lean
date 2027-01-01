/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec05_Proposition53_Flags_Lifts
import RationalBilliards.Statements.Sec05_ErgodicTheorem_RelativeNorms

/-!
# Proposition 5.3 (iii) with (5.2) in the ambient kernel coordinate

In the paper the lift of `v ∈ E_n` is a class of the relative bundle; its "ambient kernel
coordinate" is the series (5.2), whose terms are the shears `C(a_{-1}, Z_l)` of Lemma 5.2 with
values in the full kernel `K_all`, and "decays" and "the entire lift has norm at most `C_ξ e^{ξL}`"
are said of the harmonic norm of the relative bundle (tex 1636–1646, 1735–1766).
`Initial.prop_5_3_iii` and `Initial.prop_5_3_iii_tail` have the kernel coordinate in the tangent
kernel `K` (the `J` coordinates of Section 5.3); the two norms are comparable on compact sets
only.  Here are the statements of the paper, for every Euclidean norm on `K_all` (`KallCoord`):

* `Setting.HkAll`: the frame of `Ê_k` in the coordinates `B ⊕ K_all`;
* `Initial.prop_5_3_iii_full`: the series (5.2), the decay, the uniqueness, "the lift belongs to `V`
  even if the harmonic splitting does not preserve `V`", the nested and `U`-equivariant planes;
* `Initial.prop_5_3_iii_tail_full` (tex 1750–1755): the size of the lift.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Cor59Alg MixedCase

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {R : ℕ} (c : S.KallCoord R)

/-- (D) the frame of `Ê_k(Z)`, the decaying lift of `E_k(Z)`, in the coordinates `(v, z)` of the
entire relative bundle: `v ∈ B` in Hodge-orthonormal coordinates, `z ∈ K_all` the difference from
the harmonic representative; the kernel coordinate is the series (5.2) with the shears of
`relFull` -/
noncomputable abbrev HkAll (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (k : ℕ)
    (Z : unitAreaLocus S.P.A) : Matrix (Fin (S.I.G.V.N - 2 + R)) (Fin k) ℝ :=
  RelPins.hatFrame (relFull c) Z (S.Pk Fl k Z)

variable {ν : Measure (unitAreaLocus S.P.A)}

/-- arbitrarily late compact returns, for the earlier laws (Corollary 4.5, tex 1757–1758) -/
theorem Initial.ae_returns (h : S.Initial ν) (s : ℕ) :
    ∀ᵐ Z ∂(S.lawAt ν s), ∃ K : Set (unitAreaLocus S.P.A), IsCompact K ∧
      ∃ᶠ l : ℕ in atTop, SL2.aSL (-(l : ℝ)) • Z ∈ K := by
  have := S.coverFacts
  exact ae_lateCompactReturns _ (tight_bwd_of_height S.hg S.hκ S.P.𝔐 S.x₀ _ (h.earlier s).height)

/-- the unique decaying kernel coordinate in `K_all` over the planes `E_k`, `1 ≤ k ≤ n` -/
private theorem Initial.ae_lift_full (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k}
    (hFl : ∀ s : ℕ, S.I.IsCanonFlag S.FI (S.lawAt ν s) Fl) (s : ℕ) :
    ∀ᵐ Z ∂(S.lawAt ν s), ∀ k : ℕ, 0 < k → 2 * k ≤ S.dimB →
      (∀ u : Fin k → ℝ, Tendsto (fun L : ℕ => kerCoord ((relFull c).stepA Z) ((relFull c).stepC Z)
        (S.Pk Fl k Z) L u ((relFull c).lift Z (S.Pk Fl k Z) *ᵥ u)) atTop (𝓝 0)) ∧
      ∀ (u : Fin k → ℝ) (z : Fin R → ℝ), Tendsto (fun L : ℕ => kerCoord ((relFull c).stepA Z)
        ((relFull c).stepC Z) (S.Pk Fl k Z) L u z) atTop (𝓝 0) →
          z = (relFull c).lift Z (S.Pk Fl k Z) *ᵥ u := by
  have := S.coverFacts
  have hs := h.earlier s
  have := h.prob
  have := hs.prob
  choose Cb hCb hH using fun a : S.Loci => hs.height a.1 a.2
  obtain ⟨hm, hπ, hFU, -, -, hkey⟩ := hFl s
  have hsh := RelCocycle.ae_stepC_le (relFull c) measurable_smul_unitArea (backwardClass ν)
    (fun ρ' h' => backwardClass_prob measurable_smul_unitArea ν h')
    (fun ρ' h' s' => backwardClass_map measurable_smul_unitArea h' (Nat.cast_nonneg s'))
    (h.stepTails_full c) (S.lawAt ν s) ⟨s, Nat.cast_nonneg s, rfl⟩
  have hc : ∀ᵐ Z ∂(S.lawAt ν s), ∀ k : ℕ, 0 < k → ∀ hk : k ≤ S.dimB, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ l : ℕ in atTop, ∀ v : Fin k → ℝ,
      (segProd (S.I.G.relCocycle.stepA Z) 0 l *ᵥ (relFrame S.FI k (Fl k hk) Z *ᵥ v)) ⬝ᵥ
          (segProd (S.I.G.relCocycle.stepA Z) 0 l *ᵥ (relFrame S.FI k (Fl k hk) Z *ᵥ v)) ≤
        Real.exp (2 * l * (-(S.I.Λ k - S.I.Λ (k - 1)) + ε)) *
          ((relFrame S.FI k (Fl k hk) Z *ᵥ v) ⬝ᵥ (relFrame S.FI k (Fl k hk) Z *ᵥ v)) := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : 0 < k ∧ k ≤ S.dimB
    · have h1 := ae_relFrame_contraction S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
        S.hμ.support S.hdec S.hdich S.huniq S.ht S.ht_reg S.loc₀ S.osel (S.lawAt ν s) hs.uInv
        hs.ae_good Cb hCb (fun j a => hH a j) k hk.1 hk.2 (hm k hk.2) (hπ k hk.2) (hFU k hk.2)
      exact h1.mono fun Z hZ _ _ => hZ.2
    · exact ae_of_all _ fun Z h1 h2 => absurd ⟨h1, h2⟩ hk
  filter_upwards [hsh, hc, hkey] with Z h1 h2 h3 k hk h2k
  have hkd : k ≤ S.dimB := by omega
  rw [S.Pk_eq Fl hkd]
  exact (decaying_lift_of_rates _ _ _ (sub_pos.2 (h3.1 k hk h2k).1) (h2 k hk hkd) h1).2

variable (S) in
/-- the transported lift in coordinates -/
private lemma M_append {r : ℕ} (Q : RelCocycle (unitAreaLocus S.P.A) (S.I.G.V.N - 2) r) (L : ℕ)
    (Z : unitAreaLocus S.P.A) {k : ℕ} (P : Matrix (Fin (S.I.G.V.N - 2)) (Fin k) ℝ)
    (u : Fin k → ℝ) (z : Fin r → ℝ) :
    Q.M (SL2.aSL (-(L : ℝ))) Z *ᵥ Fin.append (P *ᵥ u) z =
      Fin.append (Q.A (SL2.aSL (-(L : ℝ))) Z *ᵥ (P *ᵥ u))
        (kerCoord (Q.stepA Z) (Q.stepC Z) P L u z) := by
  rw [RelCocycle.M, extMat_mulVec, kerCoord_eq_C, add_comm z]

/-- **Proposition 5.3 (iii) with (5.2), in the ambient kernel coordinate** (tex 1717–1720,
1735–1743, 1756–1766).  `F_•` is the canonical flag of `ν` and its earlier laws, `2n = dim B`,
`P_k(Z)` a frame of `E_k = F_k` at `Z` in Hodge-orthonormal coordinates of `B` (`Pk`).  A class of
the entire relative bundle over `B` has the coordinates `(v, z)`, `v ∈ B`, `z ∈ K_all` its
difference from the harmonic representative; `M(b, Z)` is the transport in these coordinates
(`relFull`, `relFull_transport`), `A`, `C` its blocks, and `eucl` of a vector `(v, z)` is the
harmonic norm for a Euclidean norm of `K_all`, which is arbitrary (`c`).  For every `s ≥ 0` and
`(a_{-s})_* ν`-almost every `Z`, for all `1 ≤ k ≤ n` and every `v = P_k(Z) u` in `E_k(Z)`:

1. the series (5.2) converges, `lift v = - ∑_{l ≥ 0} C(a_{-1}, a_{-l} Z) A(a_{-l}, Z) v`;
2. `(v, lift v)` decays in backward time: `M(a_{-L}, Z)(v, lift v) → 0` along all `L → ∞`;
3. it is the only class over `v` that decays, among all classes of the entire relative bundle, not
   only those of `V`;
4. "the lift belongs to `V` even if the harmonic splitting does not preserve `V`": there is
   `w ∈ V` with absolute class `v` and ambient kernel coordinate `lift v` (`ambRes`);
5. it is the lift of `Initial.prop_5_3_iii`: `ambM Z` maps the `J` coordinates of a vector of `V` to
   its ambient coordinates;
6. the lifted planes `Ê_k = {(v, lift v)}` are nested: `Ê_k ⊂ Ê_{k+1}` for `k + 1 ≤ n`;

and for each `t`, almost surely, `Ê_k(u_t Z) = M(u_t, Z) Ê_k(Z)`: the planes are `U`-equivariant.
`HkAll c Fl k` is the frame `(P_k, lift P_k)` of `Ê_k`; the case `k = n` is the assertion on `E_n`.

Differences from the paper: the decay is along integer times, and the laws are those of integer
times; the null set in the last assertion depends on `t`, as everywhere in Section 5. -/
theorem Initial.prop_5_3_iii_full (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k}
    (hFl : ∀ s : ℕ, S.I.IsCanonFlag S.FI (S.lawAt ν s) Fl) (s : ℕ) :
    (∀ᵐ Z ∂(S.lawAt ν s), ∀ k : ℕ, 0 < k → 2 * k ≤ S.dimB →
      (∀ u : Fin k → ℝ,
        Tendsto (fun L : ℕ => ∑ l ∈ Finset.range L,
          (relFull c).C (SL2.aSL (-1)) (SL2.aSL (-(l : ℝ)) • Z) *ᵥ
            ((relFull c).A (SL2.aSL (-(l : ℝ))) Z *ᵥ (S.Pk Fl k Z *ᵥ u))) atTop
          (𝓝 (-((relFull c).lift Z (S.Pk Fl k Z) *ᵥ u))) ∧
        Tendsto (fun L : ℕ => (relFull c).M (SL2.aSL (-(L : ℝ))) Z *ᵥ (HkAll c Fl k Z *ᵥ u))
          atTop (𝓝 0) ∧
        (∀ z : Fin R → ℝ,
          Tendsto (fun L : ℕ => (relFull c).M (SL2.aSL (-(L : ℝ))) Z *ᵥ
            Fin.append (S.Pk Fl k Z *ᵥ u) z) atTop (𝓝 0) →
          Fin.append (S.Pk Fl k Z *ᵥ u) z = HkAll c Fl k Z *ᵥ u) ∧
        ∃ w : Fin S.I.G.V.dV → ℝ,
          S.I.G.V.absP w = S.I.G.bframe (S.I.G.sec Z) *ᵥ (S.Pk Fl k Z *ᵥ u) ∧
          ambRes c (S.I.G.sec Z) w = (relFull c).lift Z (S.Pk Fl k Z) *ᵥ u) ∧
      HkAll c Fl k Z = ambM c Z * S.Hk Fl k Z ∧
      (2 * (k + 1) ≤ S.dimB → ∃ c' : Matrix (Fin (k + 1)) (Fin k) ℝ,
        HkAll c Fl k Z = HkAll c Fl (k + 1) Z * c')) ∧
    ∀ t : ℝ, ∀ᵐ Z ∂(S.lawAt ν s), ∀ k : ℕ, 0 < k → 2 * k ≤ S.dimB →
      ∃ c' : Matrix (Fin k) (Fin k) ℝ, IsUnit c'.det ∧
        HkAll c Fl k (SL2.uSL t • Z) = (relFull c).M (SL2.uSL t) Z * HkAll c Fl k Z * c' := by
  have hs := h.earlier s
  obtain ⟨hJ, hJU⟩ := h.prop_5_3_iii hFl s
  -- the lift in `K_all` is the ambient coordinate of the lift in `K`
  have hamb : ∀ᵐ Z ∂(S.lawAt ν s), ∀ k : ℕ, 0 < k → 2 * k ≤ S.dimB →
      HkAll c Fl k Z = ambM c Z * S.Hk Fl k Z := by
    filter_upwards [h.ae_lift_full c hFl s, hJ, h.ae_returns s, hs.ae_good]
      with Z h1 h2 ⟨K, hK, hret⟩ hZ k hk h2k
    obtain ⟨B, hB⟩ := exists_ambM_bound c hK
    refine FlatGr.mat_ext_mulVec fun u => ?_
    set z₀ := (relFull c).lift Z (S.Pk Fl k Z) *ᵥ u with hz₀
    set z₁ := ambRes c (S.I.G.sec Z) (S.I.harmVec Z (S.Pk Fl k Z *ᵥ u)
      (S.I.G.relCocycle.lift Z (S.Pk Fl k Z) *ᵥ u)) with hz₁
    have e1 : ambM c Z *ᵥ (S.Hk Fl k Z *ᵥ u) = Fin.append (S.Pk Fl k Z *ᵥ u) z₁ := by
      rw [hatFrame_mulVec, ambM_mulVec]
    rw [← Matrix.mulVec_mulVec, e1, hatFrame_mulVec, ← hz₀]
    congr 1
    -- both kernel coordinates are small at late compact returns, and their difference is constant
    have t0 := (h1 k hk h2k).1 u
    have t1 := ((h2 k hk h2k).1 u).2.1
    funext a
    rw [← sub_eq_zero]
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    have t2 : Tendsto (fun L : ℕ => ∑ j, |B| * |(S.I.G.relCocycle.M (SL2.aSL (-(L : ℝ))) Z *ᵥ
        (S.Hk Fl k Z *ᵥ u)) j|) atTop (𝓝 0) := by
      have e2 : (0 : ℝ) = ∑ _j : Fin (S.I.G.V.N - 2 + S.I.G.V.r), |B| * |(0 : ℝ)| := by simp
      rw [e2]
      exact tendsto_finsetSum _ fun j _ => ((tendsto_pi_nhds.1 t1 j).abs).const_mul _
    have t3 := (tendsto_pi_nhds.1 t0 a).abs
    rw [Pi.zero_apply, abs_zero] at t3
    obtain ⟨L, hLK, hL2, hL3⟩ := (hret.and_eventually
      ((t2.eventually_lt_const (half_pos hε)).and (t3.eventually_lt_const (half_pos hε)))).exists
    set q := SL2.aSL (-(L : ℝ)) • Z with hq
    have hqg : q ∈ S.I.G.good := (S.I.G.smul_mem_good_iff _ _).2 hZ
    have e3 : (relFull c).M (SL2.aSL (-(L : ℝ))) Z *ᵥ Fin.append (S.Pk Fl k Z *ᵥ u) z₁ =
        ambM c q *ᵥ (S.I.G.relCocycle.M (SL2.aSL (-(L : ℝ))) Z *ᵥ (S.Hk Fl k Z *ᵥ u)) := by
      rw [← e1, Matrix.mulVec_mulVec, ← ambM_relM c _ hZ, ← Matrix.mulVec_mulVec]
    have e4 := congrFun e3 (Fin.natAdd _ a)
    rw [S.M_append, Fin.append_right] at e4
    have h5 : |kerCoord ((relFull c).stepA Z) ((relFull c).stepC Z) (S.Pk Fl k Z) L u z₁ a| <
        ε / 2 := by
      rw [e4]
      refine lt_of_le_of_lt ?_ hL2
      rw [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hB q hLK hqg _ _).trans (le_abs_self B)) (abs_nonneg _)
    have e6 : z₀ a - z₁ a =
        kerCoord ((relFull c).stepA Z) ((relFull c).stepC Z) (S.Pk Fl k Z) L u z₀ a -
        kerCoord ((relFull c).stepA Z) ((relFull c).stepC Z) (S.Pk Fl k Z) L u z₁ a := by
      simp only [kerCoord, Pi.add_apply]; ring
    rw [e6]
    refine (abs_sub _ _).trans ?_
    linarith
  refine ⟨?_, fun t => ?_⟩
  · filter_upwards [h.ae_lift_full c hFl s, hJ, hamb] with Z h1 h2 h3 k hk h2k
    refine ⟨fun u => ⟨?_, ?_, fun z hz => ?_, ?_⟩, h3 k hk h2k, fun h2k1 => ?_⟩
    · have t0 := ((h1 k hk h2k).1 u).const_add (-((relFull c).lift Z (S.Pk Fl k Z) *ᵥ u))
      rw [add_zero] at t0
      refine t0.congr fun L => ?_
      rw [kerCoord, neg_add_cancel_left]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [RelCocycle.segProd_stepA', RelCocycle.stepC]
    · have t0 := (h1 k hk h2k).1 u
      have t1 := ((h2 k hk h2k).1 u).2.1
      rw [tendsto_pi_nhds] at t0 t1 ⊢
      intro i
      simp only [hatFrame_mulVec, S.M_append] at t1 ⊢
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · have t2 := t1 (Fin.castAdd _ a)
        simp only [Fin.append_left, Pi.zero_apply] at t2 ⊢
        exact t2
      · simpa only [Fin.append_right, Pi.zero_apply] using t0 a
    · rw [hatFrame_mulVec, (h1 k hk h2k).2 u z ?_]
      rw [tendsto_pi_nhds] at hz ⊢
      intro a
      have h4 := hz (Fin.natAdd _ a)
      simpa only [S.M_append, Fin.append_right, Pi.zero_apply] using h4
    · refine ⟨S.I.harmVec Z (S.Pk Fl k Z *ᵥ u) (S.I.G.relCocycle.lift Z (S.Pk Fl k Z) *ᵥ u),
        S.I.G.V.absP_vec _ _, ?_⟩
      have h4 := congrArg (fun X => X *ᵥ u) (h3 k hk h2k)
      simp only [← Matrix.mulVec_mulVec, hatFrame_mulVec, ambM_mulVec] at h4
      funext a
      have h5 := congrFun h4 (Fin.natAdd _ a)
      rw [Fin.append_right, Fin.append_right] at h5
      exact h5.symm
    · obtain ⟨c', hc'⟩ := (h2 k hk h2k).2 h2k1
      refine ⟨c', ?_⟩
      rw [h3 k hk h2k, h3 (k + 1) (Nat.succ_pos k) h2k1, hc', Matrix.mul_assoc]
  · have hUm : Measurable fun Z : unitAreaLocus S.P.A => SL2.uSL t • Z :=
      (continuous_const_smul _).measurable
    have hU : (S.lawAt ν s).map (fun Z => SL2.uSL t • Z) = S.lawAt ν s := hs.uInv t
    have h1 := hamb
    rw [← hU] at h1
    filter_upwards [hJU t, hamb, ae_of_ae_map hUm.aemeasurable h1, hs.ae_good]
      with Z h2 h3 h4 hZ k hk h2k
    obtain ⟨c', hc', e⟩ := h2 k hk h2k
    refine ⟨c', hc', ?_⟩
    rw [h4 k hk h2k, h3 k hk h2k, e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ambM_relM c _ hZ,
      Matrix.mul_assoc _ (ambM c Z)]

/-! ### The size of the lift -/

/-- the decaying lift outside the bad events: the shears are at most `e^{a + η l}` and the transport
of `E_k` contracts with `e^{a - τ l}`, `η < τ` -/
private theorem lift_full_le {Z : unitAreaLocus S.P.A} {k : ℕ}
    (P : Matrix (Fin (S.I.G.V.N - 2)) (Fin k) ℝ) {a η τ : ℝ} (hητ : η - τ < 0)
    (hsh : ∀ l : ℕ, Real.log (1 + entrySum ((relFull c).stepC Z l)) ≤ a + η * l)
    (hA : ∀ (l : ℕ) (u : Fin k → ℝ), eucl (S.I.G.relCocycle.A (SL2.aSL (-(l : ℝ))) Z *ᵥ
      (P *ᵥ u)) ≤ Real.exp (a - τ * l) * eucl (P *ᵥ u)) (u : Fin k → ℝ) :
    eucl ((relFull c).lift Z P *ᵥ u) ≤
      √R * (Real.exp (2 * a) / (1 - Real.exp (η - τ))) * eucl (P *ᵥ u) := by
  set q := Real.exp (η - τ) with hq
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 hητ
  have h := L57R.kerCoord_sq_le ((relFull c).stepA Z) ((relFull c).stepC Z) P 0
    (Q := Real.exp (2 * a)) (q := q) (Real.exp_pos _).le (Real.exp_pos _).le hq1
    (fun l v => ?_) u
  · have e0 : segProd ((relFull c).stepA Z) 0 0 = 1 := segProd_zero _ _
    rw [kerCoord, Finset.sum_range_zero, add_zero, e0, Matrix.one_mulVec] at h
    have h1 : 0 ≤ 1 - q := by linarith
    rw [eucl, eucl, ← Real.sqrt_sq (div_nonneg (Real.exp_pos (2 * a)).le h1),
      ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h
  -- one term of the series
  rw [Nat.zero_add, segProd_zero, Matrix.one_mulVec, RelCocycle.segProd_stepA']
  have h1 := RelPrefix58.eucl_mulVec_le ((relFull c).stepC Z l)
    ((relFull c).A (SL2.aSL (-(l : ℝ))) Z *ᵥ (P *ᵥ v))
  have h2 : entrySum ((relFull c).stepC Z l) ≤ Real.exp (a + η * l) := by
    have h3 := Real.exp_le_exp.2 (hsh l)
    rw [Real.exp_log (by linarith [entrySum_nonneg ((relFull c).stepC Z l)])] at h3
    linarith
  calc _ ≤ entrySum ((relFull c).stepC Z l) *
        eucl ((relFull c).A (SL2.aSL (-(l : ℝ))) Z *ᵥ (P *ᵥ v)) := h1
    _ ≤ Real.exp (a + η * l) * (Real.exp (a - τ * l) * eucl (P *ᵥ v)) :=
        mul_le_mul h2 (hA l v) (eucl_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * a) * q ^ l * eucl (P *ᵥ v) := by
        rw [hq, ← Real.exp_natCast_mul, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-- the mass of a countable union of sets with geometric bounds -/
private lemma measure_iUnion_geom {α : Type*} [MeasurableSpace α] (ρ : Measure α) (E : ℕ → Set α)
    {b r : ℝ} (hb : 0 ≤ b) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ l, ρ (E l) ≤ ENNReal.ofReal (b * r ^ l)) :
    ρ (⋃ l, E l) ≤ ENNReal.ofReal (b / (1 - r)) :=
  (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum h).trans_eq (Sat8Rel.tsum_geom hb hr0 hr1))

/-- **The size of the lift, in the ambient norm** (tex 1746–1755): "The entire lift has norm at most
`C_ξ e^{ξL}` outside mass `O_ξ(e^{-c_ξ L})`, for any `ξ > 0`", uniformly over the earlier laws, for
every `k ≤ n`.  `eucl (Pk u)` is the Hodge norm of `v = P_k u`, and the lift is its kernel
coordinate in `K_all`, in any Euclidean norm. -/
theorem Initial.prop_5_3_iii_tail_full (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k}
    (hFl : ∀ s : ℕ, S.I.IsCanonFlag S.FI (S.lawAt ν s) Fl) {k : ℕ} (hk : 2 * k ≤ S.dimB)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ L s : ℕ, S.lawAt ν s {Z | ∃ u : Fin k → ℝ,
      C * Real.exp (ξ * L) * eucl (S.Pk Fl k Z *ᵥ u) <
        eucl ((relFull c).lift Z (S.Pk Fl k Z) *ᵥ u)} ≤
          ENNReal.ofReal (C * Real.exp (-c' * L)) := by
  have := S.coverFacts
  have := h.prob
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨0, 1, one_pos, fun L s => ?_⟩
    refine (measure_mono_null ?_ measure_empty).trans_le zero_le
    rintro Z ⟨u, hu⟩
    have h0 : (relFull c).lift Z (S.Pk Fl 0 Z) *ᵥ u = 0 := by
      ext a; simp [Matrix.mulVec, dotProduct]
    rw [h0, zero_mul, zero_mul] at hu
    simp [eucl] at hu
  have hkd : k ≤ S.dimB := by omega
  have hlam : 0 < S.lam k := by
    have := (h.earlier 0).prob
    have hne : (ae (S.lawAt ν 0)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
    obtain ⟨Z, hZ⟩ := (hFl 0).2.2.2.2.2.exists
    exact sub_pos.2 (hZ.1 k hk0 hk).1
  set lam := S.lam k with hlamdef
  obtain ⟨C₂, c₂, hc₂, hT⟩ := (S.prop_5_3_ii h Fl hFl hk0 hkd).2 (lam / 4) (by positivity)
  obtain ⟨C₁, c₁, hc₁, hS⟩ := h.stepTails_full c
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ξ / 4 / (1 + lam) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  set r₁ := Real.exp (-(c₁ * (lam / 4))) with hr₁
  set r₂ := Real.exp (-c₂) with hr₂
  have hr₁1 : r₁ < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < c₁ * (lam / 4) := by positivity
    linarith)
  have hr₂1 : r₂ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set q := Real.exp (lam / 4 - lam * (3 / 4)) with hq
  have hητ : lam / 4 - lam * (3 / 4) < 0 := by linarith
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 hητ
  set Ca := √R * (1 / (1 - q)) with hCa
  have hCa0 : 0 ≤ Ca := mul_nonneg (Real.sqrt_nonneg _) (div_nonneg zero_le_one (by linarith))
  set D₁ := max C₁ 0 / (1 - r₁) with hD₁
  set D₂ := max C₂ 0 * Real.exp c₂ / (1 - r₂) with hD₂
  have hD₁0 : 0 ≤ D₁ := div_nonneg (le_max_right _ _) (by linarith)
  have hD₂0 : 0 ≤ D₂ :=
    div_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) (by linarith)
  refine ⟨Ca + (D₁ + D₂), min (c₁ * (ξ / 4)) (c₂ * δ),
    lt_min (by positivity) (by positivity), fun L s => ?_⟩
  set c' := min (c₁ * (ξ / 4)) (c₂ * δ) with hc'
  set ρ := S.lawAt ν s with hρ
  have hs := h.earlier s
  have := hs.prob
  have hcl : backwardClass ν ρ := ⟨s, Nat.cast_nonneg s, rfl⟩
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set M := ⌊δ * L⌋₊ with hM
  -- the bad events
  set Sh : ℕ → Set (unitAreaLocus S.P.A) := fun l =>
    {Z | ξ / 4 * L + lam / 4 * l < Real.log (1 + entrySum ((relFull c).stepC Z l))} with hSh
  set Ct : ℕ → Set (unitAreaLocus S.P.A) := fun l => τB S.FI ⁻¹' {Y | ∃ v : Fin k → ℝ,
    Real.exp ((M + l : ℕ) * (-lam + lam / 4)) * eucl (frS S.FI k (Fl k hkd Y).1 *ᵥ v) <
      eucl (Abw S.FI (M + l) Y *ᵥ (frS S.FI k (Fl k hkd Y).1 *ᵥ v))} with hCt
  have hsub : {Z | ∃ u : Fin k → ℝ, (Ca + (D₁ + D₂)) * Real.exp (ξ * L) *
      eucl (S.Pk Fl k Z *ᵥ u) < eucl ((relFull c).lift Z (S.Pk Fl k Z) *ᵥ u)} ⊆
      (S.I.G.good)ᶜ ∪ ((⋃ l, Sh l) ∪ ⋃ l, Ct l) := by
    rintro Z ⟨u, hu⟩
    by_contra hB
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff, not_or, not_not, not_exists]
      at hB
    obtain ⟨hZ, hB1, hB2⟩ := hB
    refine absurd hu (not_lt.2 ?_)
    have hnorm : ∀ (l : ℕ) (v : Fin k → ℝ),
        eucl (S.I.G.relCocycle.A (SL2.aSL (-(l : ℝ))) Z *ᵥ (S.Pk Fl k Z *ᵥ v)) =
          eucl (Abw S.FI l (τB S.FI Z) *ᵥ (frS S.FI k (Fl k hkd (τB S.FI Z)).1 *ᵥ v)) := by
      intro l v
      rw [eucl, eucl, Matrix.mulVec_mulVec v (Abw S.FI l (τB S.FI Z))]
      exact congrArg Real.sqrt (L57R.dot_balCocycle_canon S.I S.FI Fl hkd hZ l v)
    have hnorm0 : ∀ v : Fin k → ℝ,
        eucl (S.Pk Fl k Z *ᵥ v) = eucl (frS S.FI k (Fl k hkd (τB S.FI Z)).1 *ᵥ v) := by
      intro v
      have h1 := hnorm 0 v
      rwa [Nat.cast_zero, neg_zero, SL2.aSL_zero, RelCocycle.A_one, Matrix.one_mulVec, Abw_zero,
        Matrix.one_mulVec] at h1
    have h1 := lift_full_le c (Z := Z) (S.Pk Fl k Z) (a := ξ / 4 * L) (η := lam / 4)
      (τ := lam * (3 / 4)) hητ (fun l => not_lt.1 (hB1 l)) (fun l v => ?_) u
    · refine h1.trans (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))
      have e1 : √R * (Real.exp (2 * (ξ / 4 * L)) / (1 - q)) = Ca * Real.exp (2 * (ξ / 4 * L)) := by
        rw [hCa]; ring
      rw [e1]
      refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
      nlinarith [mul_nonneg hξ.le hL]
    rcases Nat.lt_or_ge l M with hl | hl
    · -- the Hodge bound for the first terms
      have h2 : eucl (S.I.G.relCocycle.A (SL2.aSL (-(l : ℝ))) Z *ᵥ (S.Pk Fl k Z *ᵥ v)) ≤
          Real.exp |-(l : ℝ)| * eucl (S.Pk Fl k Z *ᵥ v) := S.I.G.eucl_balCocycle_le _ Z _
      refine h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (eucl_nonneg _))
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      rw [abs_neg, abs_of_nonneg hl0]
      have h3 : (l : ℝ) ≤ δ * L :=
        (Nat.cast_le.2 hl.le).trans (Nat.floor_le (by positivity))
      have h4 : δ * (1 + lam) = ξ / 4 := by rw [hδ]; field_simp
      have h5 : (l : ℝ) * (1 + lam) ≤ ξ / 4 * L := by
        calc (l : ℝ) * (1 + lam) ≤ δ * L * (1 + lam) :=
              mul_le_mul_of_nonneg_right h3 (by linarith)
          _ = ξ / 4 * L := by rw [← h4]; ring
      nlinarith [mul_nonneg hlam.le hl0]
    · have h2 := hB2 (l - M)
      rw [hCt] at h2
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_lt, Nat.add_sub_cancel' hl]
        at h2
      rw [hnorm, hnorm0]
      refine (h2 v).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (eucl_nonneg _))
      nlinarith [mul_nonneg hξ.le hL]
  -- their masses
  have hg0 : ρ (S.I.G.good)ᶜ = 0 := ae_iff.1 hs.ae_good
  have hShl : ∀ l : ℕ, ρ (Sh l) ≤
      ENNReal.ofReal (max C₁ 0 * Real.exp (-(c₁ * (ξ / 4) * L)) * r₁ ^ l) := by
    intro l
    have hbc : backwardClass ν (ρ.map fun Z => SL2.aSL (-(l : ℝ)) • Z) :=
      backwardClass_map measurable_smul_unitArea hcl (Nat.cast_nonneg l)
    have hp := backwardClass_prob measurable_smul_unitArea ν hbc
    have h1 := hS _ hbc (ξ / 4 * L + lam / 4 * l) (by positivity)
    refine (Measure.le_map_apply (measurable_smul_unitArea (SL2.aSL (-(l : ℝ)))).aemeasurable
      {Y | ξ / 4 * L + lam / 4 * l <
        Real.log (1 + entrySum ((relFull c).C (SL2.aSL (-1)) Y))}).trans ?_
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    rw [hr₁, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    have e : -c₁ * (ξ / 4 * L + lam / 4 * l) =
        -(c₁ * (ξ / 4) * L) + l * -(c₁ * (lam / 4)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hCtl : ∀ l : ℕ, ρ (Ct l) ≤
      ENNReal.ofReal (max C₂ 0 * Real.exp (-(c₂ * M)) * r₂ ^ l) := by
    intro l
    have h1 := (hT s (M + l)).2
    have hp : IsProbabilityMeasure (ρ.map (τB S.FI)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_τB S.FI).aemeasurable).2 hs.prob
    refine (Measure.le_map_apply (measurable_τB S.FI).aemeasurable _).trans ?_
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    rw [hr₂, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    have e : -c₂ * ((M + l : ℕ) : ℝ) = -(c₂ * M) + l * -c₂ := by push_cast; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hS1 := measure_iUnion_geom ρ Sh (mul_nonneg (le_max_right C₁ 0) (Real.exp_pos _).le)
    (Real.exp_pos _).le hr₁1 hShl
  have hS2 := measure_iUnion_geom ρ Ct (mul_nonneg (le_max_right C₂ 0) (Real.exp_pos _).le)
    (Real.exp_pos _).le hr₂1 hCtl
  have hE1 : max C₁ 0 * Real.exp (-(c₁ * (ξ / 4) * L)) / (1 - r₁) ≤ D₁ * Real.exp (-c' * L) := by
    rw [hD₁, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (le_max_right _ _)) (by linarith)
    have := mul_le_mul_of_nonneg_right (min_le_left (c₁ * (ξ / 4)) (c₂ * δ)) hL
    linarith
  have hE2 : max C₂ 0 * Real.exp (-(c₂ * M)) / (1 - r₂) ≤ D₂ * Real.exp (-c' * L) := by
    rw [hD₂, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (le_max_right _ _)) (by linarith)
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (c₁ * (ξ / 4)) (c₂ * δ)) hL
    have h2 : δ * L < M + 1 := Nat.lt_floor_add_one _
    nlinarith
  calc _ ≤ ρ ((S.I.G.good)ᶜ ∪ ((⋃ l, Sh l) ∪ ⋃ l, Ct l)) := measure_mono hsub
    _ ≤ ρ (S.I.G.good)ᶜ + (ρ (⋃ l, Sh l) + ρ (⋃ l, Ct l)) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ 0 + (ENNReal.ofReal (D₁ * Real.exp (-c' * L)) +
          ENNReal.ofReal (D₂ * Real.exp (-c' * L))) :=
        add_le_add hg0.le (add_le_add (hS1.trans (ENNReal.ofReal_le_ofReal hE1))
          (hS2.trans (ENNReal.ofReal_le_ofReal hE2)))
    _ = ENNReal.ofReal (D₁ * Real.exp (-c' * L) + D₂ * Real.exp (-c' * L)) := by
        rw [zero_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_nonneg hCa0 (Real.exp_pos (-c' * L)).le
        nlinarith

end Setting

end Sat21
end RationalBilliards
