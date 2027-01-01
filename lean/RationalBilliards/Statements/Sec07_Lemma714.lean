/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec07_Lemmas78_713_714_716

/-!
# Lemma 7.14: passing to the sections enlarged by a line

`Setting.lemma_7_14_line` (tex 2585–2612): for every orbit closure of every stratum (`Setting`),
every measure `ν` with the hypotheses of Theorem 1.10 and every choice of the data of the stages,
for almost every label with section volume at a stage, and for every measurable line of `W⁺/W` along
which the quotient measure is genuinely invariant.  `Setting.lemma_7_14`
(`Sec07_Lemmas78_713_714_716.lean`) is the use for the scalar line.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

/-- genuine invariance along `v` puts the line `ℝ v` into the identity component of `J_x` -/
theorem mem_lineal_of_inv {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q] {θ : Measure Q} {v : Q}
    (h : ∀ t : ℝ, θ.map (· + t • v) = θ) : v ∈ lineal (LabelMeas.rayStab Q θ) :=
  mem_lineal.2 fun t => LabelMeas.mem_rayStab_self.2
    ⟨1, one_ne_zero, ENNReal.one_ne_top, by rw [one_smul]; exact h t⟩

/-- if `J ∩ Q` is discrete, a line in the identity component of `J` is a graph over the scalar line,
and it is the identity component -/
theorem lineal_eq_of_discrete {q : ℕ} {J : AddSubgroup (ℝ × (Fin q → ℝ))}
    (hJ : ∃ ε : ℝ, 0 < ε ∧ ∀ z : Fin q → ℝ, ((0 : ℝ), z) ∈ J → ‖z‖ < ε → z = 0)
    {v : ℝ × (Fin q → ℝ)} (hv0 : v ≠ 0) (hv : v ∈ lineal J) :
    v.1 ≠ 0 ∧ lineal J = Submodule.span ℝ {((1 : ℝ), v.1⁻¹ • v.2)} := by
  obtain ⟨ε, hε, hJ⟩ := hJ
  have key : ∀ z : Fin q → ℝ, ((0 : ℝ), z) ∈ lineal J → z = 0 := by
    intro z hz
    by_contra hne
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hne
    set t : ℝ := ε / (2 * ‖z‖) with ht
    have ht0 : 0 < t := by positivity
    have h1 := mem_lineal.1 hz t
    rw [Prod.smul_mk, smul_zero] at h1
    have h2 := hJ _ h1 (by
      rw [norm_smul, Real.norm_of_nonneg ht0.le, ht]
      have e : ε / (2 * ‖z‖) * ‖z‖ = ε / 2 := by field_simp
      rw [e]; linarith)
    exact hne ((smul_eq_zero.1 h2).resolve_left ht0.ne')
  have h1 : v.1 ≠ 0 := by
    intro h0
    refine hv0 (Prod.ext h0 (key v.2 ?_))
    rwa [← h0]
  have h2 : ((1 : ℝ), v.1⁻¹ • v.2) ∈ lineal J := by
    have h3 := (lineal J).smul_mem v.1⁻¹ hv
    have e : v.1⁻¹ • v = ((1 : ℝ), v.1⁻¹ • v.2) :=
      Prod.ext (by simp [inv_mul_cancel₀ h1]) rfl
    rwa [e] at h3
  refine ⟨h1, le_antisymm (fun u hu => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 h2)⟩
  have h3 := (lineal J).sub_mem hu ((lineal J).smul_mem u.1 h2)
  have e : u - u.1 • ((1 : ℝ), v.1⁻¹ • v.2) = ((0 : ℝ), u.2 - u.1 • v.1⁻¹ • v.2) :=
    Prod.ext (by simp) rfl
  rw [e] at h3
  have h4 := sub_eq_zero.1 (key _ h3)
  exact Submodule.mem_span_singleton.2 ⟨u.1, Prod.ext (by simp) h4.symm⟩

/-- **Lemma 7.14 (Passing to a new family of sections)** (tex 2585–2612): "Suppose that the
uncentered quotient measure on `W⁺/W` is genuinely invariant under translations along a line,
depending measurably on the base data. Then the leaf measures have flat volume along the sections
enlarged by that line."

For almost every label `η`, at every stage with section volume.

* Positive stage `0 ≤ ℓ < n`.  `W⁺/W = ℝ ⊕ Q` by (7.3), in the coordinates `Dp ℓ η`; the larger
  coset of the centre `p` is `qc p` (the component and the first row modulo `W⁺`).  `v` is a
  measurable function of the larger coset with values in `ℝ × Q`, not zero, and the measure on
  `W⁺/W` is invariant under the translations `t v`, `t ∈ ℝ`, at almost every centre.  It is written
  centered at `p`; the uncentered measure is a translate of it, so the invariance is the same.  Then
  the conditional measures on almost every larger coset have flat volume along `W + ℓ` (`SecAtQ`),
  where `ℓ` is the line of `W⁺/W` spanned by `v`: it is written as the line of `(1, lq)`,
  `v (qc p) = c (1, lq (qc p))` with `c ≠ 0`.  That the scalar coordinate of `v` is not zero is
  not assumed; it follows from Lemma 7.13.
* Negative stage `1 ≤ k ≤ n`: `W⁺/W = ℝ`, so the line is everything, and the enlarged section is the
  section of the stage `k - 1`.

The label is not assumed to be exceptional. -/
theorem lemma_7_14_line (h : S.Initial ν) (D : S.StageData ν) :
    ∀ᵐ z ∂ν, (∀ ℓ < D.n, D.SecPos ℓ (D.lab z) →
        ∀ v : S.I.G.Cmp × (Fin S.I.G.V.dV → ℝ) →
          ℝ × (Fin (S.I.G.V.r - D.dimStab (D.lab z)) → ℝ), Measurable v →
        (∀ᵐ p ∂(S.I.G.lift (D.lab z)), v ((D.Dp ℓ (D.lab z)).qc p) ≠ 0 ∧
          ∀ t : ℝ, ((D.Dp ℓ (D.lab z)).zetaU (D.lab z) p).map
            (· + t • v ((D.Dp ℓ (D.lab z)).qc p)) = (D.Dp ℓ (D.lab z)).zetaU (D.lab z) p) →
        ∃ D' : CDQ.CoordDataQ (D.Dp ℓ (D.lab z)) 0,
          (∀ᵐ p ∂(S.I.G.lift (D.lab z)), ∃ c : ℝ, c ≠ 0 ∧
            v ((D.Dp ℓ (D.lab z)).qc p) = c • ((1 : ℝ), D'.lq ((D.Dp ℓ (D.lab z)).qc p))) ∧
          CosetSec.SecAtQ (D.Dp ℓ (D.lab z)) (CosetSec.Wsup (S.I.gWpos S.FI D.Fl
            (S.I.Gd57 S.FI Kc (Γm S.I) (Γp S.I) D.Fl) ℓ (D.lab z)) (MixedCoset.emixOf D'))
            (D.lab z)) ∧
      ∀ k, 1 ≤ k → k ≤ D.n → D.SecNeg k (D.lab z) →
        ∀ v : S.I.G.Cmp × (Fin S.I.G.V.dV → ℝ) → ℝ × (Fin 0 → ℝ),
        (∀ᵐ p ∂(S.I.G.lift (D.lab z)), v ((D.Dn k (D.lab z)).qc p) ≠ 0 ∧
          ∀ t : ℝ, ((D.Dn k (D.lab z)).zetaU (D.lab z) p).map
            (· + t • v ((D.Dn k (D.lab z)).qc p)) = (D.Dn k (D.lab z)).zetaU (D.lab z) p) →
        D.SecNeg (k - 1) (D.lab z) := by
  filter_upwards [StageData.ae_goodLabel h D] with z H
  have := H.prob
  have := S.isProb
  refine ⟨fun ℓ hℓ hsec v hvm hv => ?_, fun k hk1 hk hsec v hv => ?_⟩
  · have hc := S.I.ae_lift_of_ae (D.lab z) H.compl
    let D' : CDQ.CoordDataQ (D.Dp ℓ (D.lab z)) 0 :=
      ⟨fun c => (v c).1⁻¹ • (v c).2, (measurable_fst.comp hvm).inv.smul (measurable_snd.comp hvm),
          0⟩
    have key : ∀ᵐ p ∂(S.I.G.lift (D.lab z)), (v ((D.Dp ℓ (D.lab z)).qc p)).1 ≠ 0 ∧
        lineal (LabelMeas.rayStab _ ((D.Dp ℓ (D.lab z)).zetaU (D.lab z) p)) =
          Submodule.span ℝ {((1 : ℝ), D'.lq ((D.Dp ℓ (D.lab z)).qc p))} := by
      filter_upwards [H.discrete_Q ℓ, hc, hv] with p h1 h2 h3
      exact lineal_eq_of_discrete (h1 h2) h3.1 (mem_lineal_of_inv h3.2)
    refine ⟨D', key.mono fun p hp => ⟨_, hp.1, Prod.ext (by simp) ?_⟩, ?_⟩
    · change _ = _ • (_ • _)
      rw [smul_smul, mul_inv_cancel₀ hp.1, one_smul]
    · have hl : S.I.CaseAt (Sat9Leaves.LineAt D' (D.lab z)) (D.lab z) :=
        key.mono fun p hp _ => hp.2
      obtain ⟨hK, hF, hfd, hgood⟩ := H.facts_pos hℓ hsec
      obtain ⟨φ, hφ, ht⟩ := H.tight
      refine Sat10Mix.secAtQ_of_lineAt S.i7 S.gd S.deckPerm _ _ _ hl hK hF hfd ?_ H.compl
        φ hφ ht H.yperp H.good hgood hsec
      exact Sat9Leaves.ae_inWp_posQ S.i7 S.FI D.Fl Kc (Γm S.I) (Γp S.I) D.hR57 (gap_Γ S.I) _ H.rd
        rfl hℓ (CaseQFree.posDataQ_of_posData S.FI D.Fl Kc (Γm S.I) (Γp S.I) rfl
          (S.I.Dpos_spec S.FI Kc (Γm S.I) (Γp S.I) (H.posData hℓ)))
  · refine H.step_neg hk1 hk hsec ?_
    refine hv.mono fun p hp _ => ?_
    have h1 := lineal_eq_of_discrete (J := LabelMeas.rayStab _ ((D.Dn k (D.lab z)).zetaU
      (D.lab z) p)) ⟨1, one_pos, fun z _ _ => Subsingleton.elim _ _⟩ hp.1 (mem_lineal_of_inv hp.2)
    refine h1.2.trans ?_
    rw [Subsingleton.elim (_ • _ : Fin 0 → ℝ) 0]

end Setting
end Sat21
end RationalBilliards

