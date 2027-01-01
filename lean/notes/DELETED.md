# What was deleted in round 20

Commit **129d636** is the last one with everything named here (`git show 129d636:lean/RationalBilliards/<file>.lean`;
`git grep <name> 129d636`). Up to round 19 the project kept every version of a builder and of a top theorem. In round 20
all declarations were deleted that none of the following uses: the main theorems, the names in `MAP.md`, the modules in
work at that time, and a few checks kept on purpose. "Uses" was read off the compiled proof terms and the references in
the sources, and the project was built again afterwards. Older notes (`notes/*.md`, `notes/design/`, `notes/sat/`) still
name deleted objects: they are history. The comments of the Lean files do not.

Before: 1212 modules, 609,044 lines. After: 1135 modules, about 444,000 lines. About 3,900 named declarations are gone.

## 1. Deleted modules (77), and what superseded each

| module | what it was; what superseded it |
|---|---|
| `Audit38Disc` | audit of the discrete builder of round 7; its two findings are repaired in `Disc38Repair` (section 3) |
| `Audit38Grid` | audit of the chart grid; the repaired near tests are `NearTwoMesh`, `Sat6Inc` |
| `Audit38Mix` | audit of a field of `StageMixV22G`; that builder is gone (section 3) |
| `Audit38Rel` | audit of `StageRelIn23F`; that builder is gone, `RelBuilder24` is asked now |
| `Audit9Checks` | the input package `Inputs23X` is empty; nothing asks it any more |
| `Disc38Model` | toy instance of `Disc38Repair.AltModelSE`; the instance for the paper's objects is `Sat8DiscLimit` |
| `Disc38Uniform` | conditions for uniform mesh ratios of an old grid hypothesis; `Sat12DiscGrid`, `Sat13DiscMain` supply the grid |
| `FlagsLastQuotient` | Corollary 5.9 from pointwise rates; `StratumCor59` proves it on the stratum |
| `GrowthRate` | rate of invariant measures with equivariance at every point; `RateConull` (equivariance almost everywhere) |
| `L57Earlier` | inputs of Lemma 5.7 at earlier times; `L57Rest`, `EarlierLaws` |
| `LengthContradiction` | end of Lemma 7.16 with a global multiplier; `Lemma716Local2`, `EquivStageClass` (section 3) |
| `MixedBuilder` | mixed builder `StageMixV18`; `Sat8MixStage` (`StageMixV25L`) |
| `MixedCentred717` | Lemma 7.17 for coordinates that depend on the centre; only old mixed builders asked it |
| `MixedFramesS` | frame hypotheses of a mixed builder that is gone; `Sat12MixData` has the coordinate data of today |
| `MixedLineBundle` | as `MixedCentred717` |
| `MixedLineCollect` | checks of the fields of `StageMixV22H`; that builder is gone |
| `MixedPairLabels` | labels at the two ends of a retained pair; `Sat17MixLab` |
| `MixedRepair` | mixed builder `StageMixV16`; `Sat8MixStage` |
| `MixedScale` | scale of the rays for `StageMixV22G`; `MixedTransport` |
| `MixedSlope` | the mixed line does not change under translation; `Sat9MixVscQ` |
| `MixedSlopeFactor` | the coefficient of the mixed line as a function of the coset; `Sat9MixVscQ` |
| `RelLim76` | limiting pairs of Lemma 7.6; `RelLists76S` |
| `RelLists76Z` | toy instance of the lists of Lemma 7.6; the lists on the stratum are `RelLists76S` |
| `RelRankOneZ` | toy instance of `RelGraphData0`; `Sat6RelRankOne`, `Sat6RelRankOneFc` |
| `RelRowTimeZ` | toy instance of `RelRowDataT`; `Sat7RelTies` |
| `RelStageFields` | fields of the relative builder in rank one; `Sat10RelProvider` |
| `Sat11ComGridAll` | the grid fields in one theorem; `Sat11ComGrid`, `Sat11ComGridCont`, used directly |
| `Sat11ComIncRel` | increments of the relative builder; `Sat10IncFit`, `Sat11RelInc` |
| `Sat11DiscToy` | toy instance of `Sat11Depth.DepthLow`; `Sat16ComPatch` constructs it for the paper's objects |
| `Sat11TopFloor` | `CocycleFloor` from the shear bound; no builder asks it any more (`Sat9Box.exists_growth`, `Sat11Com.exists_growth_neg`) |
| `Sat12ComLoss` | loss at every visit; the loss is asked on average (Convention 8.1) in the records of today (section 3) |
| `Sat13RelSat` | order of the constants of Lemma 8.5; `Sat14RelCut`, `Sat16RelClause` |
| `Sat14ComRow` | first-row records of the patches; `Sat14ComRowAt` |
| `Sat14ComStage` | the same at the stages; `Sat16ComPatch` |
| `Sat15ComOps` | the operators of the correction; `Sat15ComCorr`, `Sat15ComProj` |
| `Sat16ComKind` | constants for two kinds of a stage; `Sat17ComClPos`, `Sat17ComClNeg` |
| `Sat17ComRelIso` | isometric coordinates of the relative kernel; `Sat18ComRelIso` |
| `Sat6Coords` | the facts (7.7) from links on charged components; `Sat13DiscRay` |
| `Sat6Grid` | audit of grid, near tests and row frames; repaired in `Sat6Inc`, `Sat7RelNear`, `Sat7RelRow` (section 3) |
| `Sat6Hodge` | `HodgeFrames` up to the chart comparison; `Sat19ComHodge`, `Sat18ComHodge` |
| `Sat6RelGraphToy` | toy instance of the row data of Lemma 11.6; `Sat13RelGraph` |
| `Sat6RelInc` | one label measure for all visits is impossible; `Sat6Inc.IncPinnedJ` has one for each visit (section 3) |
| `Sat6RelTrans` | a remark on the definition of the graph test, used by nothing (section 3) |
| `Sat6Small` | small satisfiability facts; `Sat6Diag`, `RelLists76S` |
| `Sat6Top` | inputs of Theorem 1.8 that failed in round 6; they are corrected, the marked cover is constructed (section 3) |
| `Sat6Toy` | toy skeleton; the skeletons of the stages are constructed (`Sat16DiscTop`, `Sat16RelClause`, `Sat18MixCert`) |
| `Sat6ToyInst` | instances and contradictions on the toy skeleton (section 3) |
| `Sat7DiscCell` | patches and message of a discrete stage; `Sat8DiscCell` |
| `Sat7DiscRet` | compact retention for Lemma 8.8; `Sat8DiscLimit` (section 3) |
| `Sat7DiscToy` | toy instance of `IncLawJ`; `Sat11ComInc` |
| `Sat7Lem717F` | the inputs `In717F` of Lemma 7.17; `Sat6L717Bundle`, `Sat13DiscRay` |
| `Sat7MixInc` | the grid data of the mixed builders up to `StageMixV22L` cannot be met; `Sat7MixRate`, `Sat9MixInc` (section 3) |
| `Sat7MixLoc` | Lemma 7.17 at the terminal points of the mixed builder; no builder of the mixed case asks it any more |
| `Sat7MixRow` | row frames of the mixed partners; `Sat9MixRow` (section 3) |
| `Sat7RelAtlasDim` | an atlas needs `p ≤ dim V - 1`; the hypothesis that ignored this is gone (section 3) |
| `Sat7RelHna` | sections have no atoms; `Sat6AtomsStage` |
| `Sat7RelSat` | order of choices of the relative builder; `Sat16RelClause` |
| `Sat8DiscHHToy` | toy instance of `Sat8HH.VolTest`; `Sat9LenVol` |
| `Sat8MixDir` | one definition of the mixed direction; `Sat9MixObj` |
| `Sat8MixToy` | toy instances of Lemmas 10.1, 10.2; `Sat18MixCorr` constructs the data |
| `Sat9DiscCube` | the cubes lie in the domain of the section; `Sat9DiscBox`, `Sat12DiscPlane` |
| `Sat9DiscVol` | meaning of `VolTest`; `Sat9LenChord` |
| `Sat9MixLine` | the enlarged direction is the line of the translation group; `Sat9MixVolume`, `Sat10MixLine` |
| `Sat9MixSection` | a condition of the mixed builder on the Borel section that was hidden; repaired in round 12 (`LEDGER.md`; section 3) |
| `Sat9MixToy` | toy instance of the data of Lemmas 10.1, 10.2; `Sat18MixCorr` |
| `Sat9RelPencil` | Lemma 11.5 for degenerate pencils; `PencilApprox.two_interval_all` (`Theorem18Top26`), by approximation |
| `Sheets717Centre2` | as `MixedCentred717`; for one coordinate datum per label: `Sheets717Stage2` |
| `Sheets717ScalarP` | as `MixedCentred717`; for one coordinate datum per label: `Sheets717Scalar` |
| `Theorem18Geom` | assembly of Theorem 1.8 from stage-independent inputs; `Theorem18Top38`, `Sat19ComTop` |
| `Theorem18Top10P` | version of Theorem 1.8; `Theorem18Top38` |
| `Theorem18Top12` | version of Theorem 1.8; `Theorem18Top38` |
| `Theorem18Top19` | version of Theorem 1.8; `Theorem18Top38` |
| `Theorem18Top23` | version of Theorem 1.8; `Theorem18Top38` |
| `Top38StageMix` | mixed builder `StageMixV22G`; `Sat8MixStage` |
| `Top38StageMixL` | mixed builder `StageMixV22H`; `Sat8MixStage` |
| `Top38StageMixLine` | mixed builder `StageMixV22L`; `Sat8MixStage` |
| `Top38StageRel` | relative builder `StageRelIn23F`; `RelBuilder24` |

## 2. Superseded forms of statements of the paper

For every statement in this table another form is in the project, the one that the proof uses; its name is in the row of
that statement in `MAP.md`. That the two say the same was judged from the statements for the forms that `MAP.md` named
before round 20, and from the docstrings for the others. The deleted forms of Theorems 1.3 and 1.4 had no constant and took more inputs. The names are
given with their last two parts.

| statement | deleted forms |
|---|---|
| Theorem 1.1 | `AllInputs23X'.theorem11`, `theorem_1_1_X`, `theorem_1_1_X'`, `theorem_1_1_weak`, `theorem_1_1_weak'`, `theorem_1_1'`, `theorem_1_1_weak_X''`, `theorem_1_1_X''`, `AllInputs31X'.theorem11`, `theorem_1_1_weak_X33`, `theorem_1_1_X33`, `AllInputs33X'.theorem11`, `theorem_1_1_weak_X36`, `theorem_1_1_X36`, `AllInputs36X'.theorem11`, `theorem_1_1_weak_X37`, `theorem_1_1_X37`, `AllInputs37X'.theorem11` |
| Theorem 1.3 | `count_tendsto_of_stratumI`, `theorem_1_3_G''`, `theorem_1_3_G`, `count_tendsto_of_stratum`, `count_tendsto_of_torus`, `count_tendsto_of_inputs`, `count_tendsto_of_stratumG`, `count_tendsto_of_inputsG`, `theorem_1_3`, `PolySystem.count_tendstoStatement`, `PolySystem.cylinders_asymptotic`, `count_tendsto_of_stratumI31`, `theorem_1_3_X''`, `count_tendsto_of_stratumI33`, `theorem_1_3_X33`, `count_tendsto_of_stratumI36`, `theorem_1_3_X36`, `count_tendsto_of_stratumI37`, `theorem_1_3_X37`, `theorem_1_3_X38` |
| Theorem 1.4 | `theorem_1_4_G''`, `theorem_1_4_G`, `theorem_1_4`, `Table.billiards_asymptotic`, `theorem_1_4_X''`, `theorem_1_4_X33`, `theorem_1_4_X36`, `theorem_1_4_X37`, `theorem_1_4_X38` |
| Theorem 1.8 | `InputsX.conclusion`, `theorem_1_8_X`, `Inputs23X.conclusion`, `Thm18.backward_moment_criterion_top16`, `Thm18.backward_moment_criterion_top22`, `Thm18.backward_moment_criterion_top3`, `Thm18.backward_moment_criterion_top13`, `Thm18.backward_moment_criterion_top22M`, `Labels.backward_moment_criterion_of_sections'`, `Thm18.backward_moment_criterion_top4`, `Inputs.conclusion`, `Inputs23.conclusion`, `Thm18.backward_moment_criterion_top24`, `Thm18.backward_moment_criterion_top11R`, `Thm18.backward_moment_criterion_top27`, `theorem_1_8_X38_coverFacts`, `SectionToBox.backward_moment_criterion_of_leaf_sections`, `Thm18.backward_moment_criterion_top6Q`, `Thm18.backward_moment_criterion_top10Q`, `Thm18.backward_moment_criterion_top5`, `Thm18.backward_moment_criterion_top6`, `Thm18.backward_moment_criterion_top8`, `Thm18.backward_moment_criterion_top11`, `Thm18.backward_moment_criterion_top9`, `Thm18.backward_moment_criterion_top7`, `Thm18.backward_moment_criterion_of_generic_stages`, `Thm18.backward_moment_criterion_of_coordData`, `Thm18.backward_moment_criterion_of_canonFlag`, `Thm18.backward_moment_criterion_of_generic_stagesUnits`, `Thm18.backward_moment_criterion_of_coordDataUnits`, `Thm18.backward_moment_criterion_of_cosets2`, `Thm18.backward_moment_criterion_of_section7`, `Thm18.backward_moment_criterion_of_stages`, `Thm18.backward_moment_criterion_of_generic_stagesScal`, `Thm18.backward_moment_criterion_of_coordDataScal`, `Thm18.backward_moment_criterion_glued`, `Thm18.backward_moment_criterion_top10`, `Thm18.backward_moment_criterion_top10P`, `Thm18.backward_moment_criterion_top12`, `Thm18.backward_moment_criterion_top14`, `Thm18.backward_moment_criterion_top15`, `Thm18.backward_moment_criterion_top17`, `Thm18.backward_moment_criterion_top18`, `Thm18.backward_moment_criterion_top19`, `Thm18.backward_moment_criterion_top2`, `Thm18.backward_moment_criterion_top20`, `Thm18.backward_moment_criterion_top21`, `Thm18.backward_moment_criterion_top23`, `Thm18.backward_moment_criterion_top25`, `Thm18.backward_moment_criterion_top13W`, `Thm18.backward_moment_criterion_top14W`, `Thm18.backward_moment_criterion_top15W`, `Thm18.backward_moment_criterion_top16W`, `Thm18.backward_moment_criterion_top17W`, `Thm18.backward_moment_criterion_top18W`, `Thm18.backward_moment_criterion_top21W`, `Thm18.backward_moment_criterion_top22W`, `Thm18.backward_moment_criterion_top23W`, `Thm18.backward_moment_criterion_top24W`, `Thm18.backward_moment_criterion_top25W`, `Thm18.backward_moment_criterion_top26`, `Thm18.backward_moment_criterion_top28`, `Thm18.backward_moment_criterion_top29`, `Thm18.backward_moment_criterion_top30`, `Thm18.backward_moment_criterion_closingSK`, `Thm18.backward_moment_criterion_top31`, `Inputs31X.conclusion`, `theorem_1_8_X''`, `Thm18.backward_moment_criterion_closingSK33`, `Thm18.backward_moment_criterion_top33`, `Inputs33X.conclusion`, `theorem_1_8_X33`, `Thm18.backward_moment_criterion_top34`, `Inputs34X.conclusion`, `theorem_1_8_X34`, `Thm18.backward_moment_criterion_top35`, `Inputs35X.conclusion`, `theorem_1_8_X35`, `Thm18.backward_moment_criterion_top36`, `Inputs36X.conclusion`, `theorem_1_8_X36`, `Thm18.backward_moment_criterion_top37`, `Inputs37X.conclusion`, `theorem_1_8_X37` |
| Lemma 3.4 | `HullSetup.frameDense_orb`, `HullSetup.frameDense_orb_pair` |
| Lemma 4.1 | `HullSetup.no_bad_plane`, `HullSetup.no_bad_plane_pair`, `StratumInputs.no_bad_plane_ae`, `StratumInputs.no_bad_plane` |
| Lemma 4.2 | `FlatBundle.hrate_all_of_oseledetsA`, `Thm18.hrate_all_of_met`, `FlatBundle.growth_backward_stratum`, `FlatBundle.growth_walk_stratum` |
| Proposition 4.4 | `FlatBundle.backward_averages_stratum`, `FlatBundle.ae_tendsto_backward_averages_stratum` |
| Corollary 4.5 | `FlatBundle.ae_label_backward_generic` |
| Lemma 5.2 | `Thm18.shearTailU_stratum` |
| Proposition 5.3 | `exists_unique_decaying_lift`, `RelCocycle.ae_decaying_lift`, `RelCocycle.lift_tail_bound`, `RelCocycle.lift_norm_bound`, `PlaneBundle.ae_eq_transport`, `FlatBundle.canonical_flag_of_oseledets`, `FlatBundle.ae_eq_transport_stratum`, `FlatBundle.ae_relLift_equivariant` |
| Lemma 5.7 | `Cover.ae_relPlanes_const`, `Cover.secondRow_planes_eq`, `FlatBundle.secondRow_planes_eq_canonical` |
| Corollary 5.9 | `LastQuotient.qj_tight`, `StageChartsV2.hηq_of_tight`, `FlatBundle.qj_tight_bounded_stratum`, `FlatBundle.lastQuotient_G_of_oseledets` |
| Proposition 6.1 | `Sat8OrigTwoInt.two_interval_Tq` |
| Definition 7.12 | `CoordData.map_Rwc_eq_smul` |
| Lemma 7.13 | `discrete_inter_of_subset_stabilizer`, `StratumInputs.hJQ_of_ergodicLabel` |
| Lemma 7.14 | `CosetSec.secAtQ_stage`, `MixedLine714.secAt_mixLine`, `MixedLine714.secAt_mixLine_stage` |
| Corollary 7.15 | `StratumInputs.hsel_label`, `StratumInputs.trichotomy_label` |
| Lemma 7.16 | `BoxQ.ae_MQmes_eq_zero`, `BoxQ.lemma716Q_of_boxes`, `PerUnit716Q.lemma716Q`, `BoxQ.ae_MQmes_eq_zeroG`, `BoxQ.lemma716Q_of_boxesG`, `Box716.ae_eq_zero_of_box_bounds`, `BoxInputs.ae_L0_eq_zero`, `StratumInputs.ae_cosetData_of_boxes`, `StratumInputs.ae_cosetData_of_boxesM`, `MixedCoset.lemma716Q_emix`, `ShortDirBoxes.ae_Mmes_eq_zero_of_shortDir`, `ShortDirBoxes.lemma716Q_of_boxesG_shortDirQ`, `Cosets.ae_eq_zero_of_length_subseq`, `Cosets.ae_eq_zero_of_transport`, `TransportData.cosetData`, `StratumInputs.ae_cosetData_of_transport`, `Thm18.false_of_length_growth`, `Thm18.ae_eq_zero_of_length`, `StratumInputs.cosetData_of_lengthData`, `Thm18.ae_cosetData_perUnit` |
| Lemma 7.17 | `StageRestV5TJ.hlocS_of_alt`, `StageMixV18J.h717S`, `StageMixV21.h717S`, `StageMixV21.hlocS`, `StageRelIn21.hlocS`, `CDQ.ae_locSym_lcOfZ`, `StageMixV17.h717S`, `StageRestV5T.hlocS_of_alt`, `StageRestGB21.hlocS`, `StageRestGB23.hlocS`, `In717B.lemma717Given`, `local_symmetries_of_discrete`, `Meas77.ae_locSym_bind`, `StratumInputs.ae_local_symmetries_77`, `StageMixV18.h717S`, `MixLoc.h717S`, `MixLoc.hlocS`, `Sheets717D.ae_xi0_eq_zero_DC`, `StageChartsV2.ae_locSym_ThetaM_sec`, `StageForecastV3.stage_hlocT_of_alt`, `StageRestV4.hlocS_of_alt`, `StageRestV5.hlocS_of_alt`, `StageMixV6.hlocS_of_alt`, `StageRaysV3.ae_locSym_ThetaM_sec_S`, `StageRestV3.hlocS_of_alt`, `StageRelIn.hlocS`, `StratumCharts.ae_locSym_ThetaM`, `StratumInputs.ae_eq_projAlg_family`, `StratumInputs.ae_h1pos`, `StratumInputs.ae_h1neg`, `StratumInputs.ae_local_symmetries`, `Cover.ae_eq_projAlg_lift`, `StratumInputs.ae_zeta0_eq_zero`, `StratumSym2.ae_xi0_eq_zero`, `StratumSym2.false_of_field_one_nonneg_of_returns`, `StratumSym2.false_of_field_one_neg_of_returns`, `StratumSym2.ae_chi_eq_zero`, `StratumInputs.false_of_field_one_nonneg_stratum`, `StratumInputs.ae_local_symmetries_of_inputs`, `StratumInputs.ae_h1pos_of_inputs`, `In717.lemma717Given`, `In717A.lemma717Given` |
| Lemma 8.2 | `PatchCharts.exists_eTV_box`, `ChartData.exists_eTV` |
| Lemma 8.3 | `norm_proj_transport_le`, `rel_PYT_rate` |
| Lemma 8.4 | `ChartsR.hdepth` |
| Lemma 8.5 | `StageMixV21.hdomP`, `StageRelIn21.hdomP`, `StageRestGB22.hdomP`, `StageRestGB23.hdomP`, `StageMixV24L.hdomP`, `ChartsR.hdom`, `ChartData.hdom` |
| Lemma 8.7 | `ChartData.exists_rel` |
| Lemma 8.8 | `DiscreteBuilder23.exists_shareP`, `StageRestGB23.FGp`, `displacement_list`, `forecast_failure_mass_le`, `Forecast.hstrip`, `TestsIn.graphAlt_of_not_DOK`, `TestsIn.graphAlt_of_not_HOK`, `TestsIn.rowAlt_of_not_ROK`, `ForecastInputs.hstrip`, `ForecastData.hstrip` |
| Lemma 9.2 | `Sat10Inc.hinc_skel24` |
| Lemma 9.3 | `weighted_count'` |
| Lemma 9.6 | `StageRestGB20.nearPinned`, `StageRestGB13.nearPinned`, `StageRestV7.nearPinned`, `StageGraphObjs.relNearPinned` |
| Lemma 9.7 | `averaged_counting_of_rates` |
| Proposition 9.8 | `DiscreteAssembly.discrete_case_excluded`, `DiscreteAssembly.discrete_case_excluded'`, `DiscreteBuilder.disc_excluded_stage_of_GB13`, `DiscreteBuilder21.disc_excluded_stage_of_GB21`, `DiscreteBuilder21.disc_excluded_negstage_of_GB21`, `DiscreteBuilder22.disc_excluded_stage_of_GB22`, `DiscreteBuilder22.disc_excluded_negstage_of_GB22`, `DiscreteBuilder23.disc_excluded_stage_of_GB23`, `DiscreteBuilder23.disc_excluded_negstage_of_GB23`, `DiscreteBuilder24.disc_excluded_stage_of_GB24`, `DiscreteBuilder24.disc_excluded_negstage_of_GB24`, `PatchCharts.no_discrete_patch_experiments`, `StageChartsV2.disc_excluded_of_stageGeomV2`, `StageDiscV7.hdiscNeg_of_stageRestV7F_SK`, `StageDiscV6.disc_excluded_stage_of_stageRestV6`, `StageDiscV7.disc_excluded_stage_of_stageRestV7`, `StageIncV3.disc_excluded_of_stageRestV4`, `StageIncV3.disc_excluded_of_stageRestV4_rates`, `StageLossV4.disc_excluded_of_stageRestV5`, `StageLossV4.disc_excluded_of_stageRestV5_rates`, `StageRaysV3.disc_excluded_of_stageGeomV3`, `StageRaysV3.disc_excluded_of_stageRestV3`, `StratumDisc.disc_excluded_of_charts`, `StratumDisc.disc_excluded_of_charts'`, `DiscreteBuilder.disc_excluded_negstage_of_GB13` |
| Lemma 10.1 | `PytData.hPYT`, `GraphLabelP.hPYT` |
| Lemma 10.2 | `MixRel21.FlatFc`, `MixFcChoiceP.toFlatFc`, `MixFcChoicePe.toFlatFc`, `MixedForecast.mixed_graph_label_le`, `MixFcChoiceG.toFlatFcG`, `GraphLabel.volume_le` |
| Proposition 10.3 | `MixedBuilder.mix_excluded_stage_of_V20`, `MixRel21.mix_excluded_stage_of_V21`, `MixRel22.mix_excluded_stage_of_V22`, `MixedAssembly.mixed_case_excluded_of_labels`, `MixedAssembly.mixed_case_excluded_of_experiments`, `MixedBuilder.mix_excluded_stage_of_V18`, `MixedCase.mixed_case_excluded`, `PatchCharts.no_mixed_patch_experiments`, `MixRel22.mix_excluded_stage_of_V24L`, `StageMixedV6.mix_excluded_stage_of_stageMixV6`, `StratumMixed.mix_excluded_of_charts`, `MixRel22.mix_excluded_stage_of_V22_37` |
| Proposition 11.1 | `StageRelIn20.experiment`, `PatchCharts.no_rel_patch_experiments`, `RelAssembly.relative_directions_of_labels`, `StageRelIn17.experiment`, `CocyclePinS.rel_excluded_of_stageRelIn17`, `RelDirections.relative_directions`, `StageRelV6.rel_excluded_of_stageRelIn`, `StratumRel.rel_excluded_of_charts` |
| Lemma 11.5 | `Exc115InPen.two_interval`, `Exc115InPenA.two_interval`, `Sat8Rel.exc115_exists`, `Sat9Rel.two_interval_all` |
| Lemma 11.6 | `RelForecastTests.rel_fail_mass_le_of_label`, `RelGraphData.volume_le` |
| Proposition 13.4 | `tendsto_circleProb_map`, `IsLebesgueOn.map`, `MarkedPoints.muX_locally_affine`, `MarkedPoints.muX_eq_of_covers`, `MarkedPoints.muX_eq_of_circle_limit` |
| Proposition 14.1 | `count_tendsto_of_circle_limit`, `count_tendsto_of_circle_limit'` |
| Proposition 14.3 | `Table.unfolding_identity` |
| Theorem 15.1 | `Table.LShape_noPowerSaving_core_of_inputs` |
| Theorem 15.11 | `Table.LShape_noPrescribedRate_of_inputs` |

## 3. Refutations that notes cite, kept as text

Each of these was a theorem of the project at commit 129d636: Lean derived a contradiction, or a failure, from an input that
an earlier round had asked (a few are general facts behind such a contradiction). The proofs depended on deleted material, so the theorems
went with it. Refutations that still compile without it were kept in Lean (list at the end).

**`Audit38Disc.altModelSP_false_of_unbounded`** (`Audit38Disc.lean`; cited in `Disc38Repair.md`)

```lean
theorem altModelSP_false_of_unbounded (Md : AltModelSP Θe Bad O T srcC H v Φ φ lc Ψ)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hl : StageForecastV3.ChartsR.RetainedLists D Θe Bad)
    (hunb : ∀ M₀ : ℕ, ∃ N j, ∃ (w : (ℤ × 𝒜p) × D.𝒜) (F : Finset (ℝ × ℝ × (Fin O.n → ℝ))),
      M₀ < F.card ∧ ∀ c ∈ F, ∃ q, failQ O T H Φ Bad N j q ∧ wq v N j q = w ∧
        xiOf O srcC Md.ξ₂ N j q = c) : False
```

**`Audit38Disc.rowFrames_false_of_ne`** (`Audit38Disc.lean`; cited in `Disc38Repair.md`)

```lean
theorem rowFrames_false_of_ne (Sf : Matrix (Fin d) (Fin s) ℝ)
    (K₁ K₂ : Submodule ℝ (Fin d → ℝ)) (h₁ : ∀ u ∈ K₁, ∃ c', u = Sf *ᵥ c')
    (h₂ : ∀ u ∈ K₂, ∃ c', u = Sf *ᵥ c') (hd₁ : Module.finrank ℝ K₁ = s)
    (hd₂ : Module.finrank ℝ K₂ = s) (hne : K₁ ≠ K₂) : False
```

**`Audit38Mix.toy_raw_scale_fails`** (`Audit38Mix.lean`; cited in `Mix38Repair.md`)

```lean
theorem toy_raw_scale_fails {τ σ : ℝ} {j : ℕ} {m : ℤ} (hτ : τ ≠ 0)
    (hlt : Real.exp m < σ * |τ|) :
    ¬ ∃ (c : ℝ≥0∞) (γ : ℝ), c ≠ 0 ∧ c ≠ ⊤ ∧ σ ≤ |γ| ∧
      thetaJM (fun _ : Unit => (toyRay (Q := Q)).map (dScale τ⁻¹ (Real.exp j)⁻¹)) j m () =
        c • (toyRay (Q := Q)).map (dScale γ 1)
```

**`BridgeData717.In717StageIn.not_fieldOneNeg`** (`Sec07_Leaves/StageMeasureWalk.lean`; cited in `BridgeData717.md`)

```lean
theorem In717StageIn.not_fieldOneNeg {hP : ProperModDeck I.G}
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    {D : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {η : Measure (unitAreaLocus A)}
    {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞} (H : In717StageIn hP Pf D lab η φ)
    [IsProbabilityMeasure η] [IsFiniteMeasure μ] [PolishSpace I.G.Mt]
    [SigmaFinite (I.G.lift η)] (hm0 : I.G.lift η ≠ 0) (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ)))
    (α : ℝ) (hα : α < 0) (Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)) (hFv : Measurable Fv) :
    ¬ FieldOneAE η (fun p => theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))) α Fv
```

**`DiscreteBuilder.stageGeomV3_hdom_false`** (`Sec09_Counting/EarlierPointsTight.lean`; cited in `DiscreteBuilder.md`)

```lean
theorem stageGeomV3_hdom_false {ν : Measure Z} [IsFiniteMeasure ν] {lab : Z → Measure Z}
    {hL : LabelData ν lab} {S : Set (Measure Z)} {hS : MeasurableSet S}
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {E : Set Z} {W : ℕ → Z → ℝ} {K : DiscreteConstants}
    {I lamJ γ bud : ℝ} {h : ℕ} (Gm : StageGeomV3 ν lab hL S hS E W K I lamJ γ bud h) : False
```

**`DiscreteRepair.discFcInputsLS_false`** (`Sec08_Matching/TightnessInMean.lean`; cited in `DiscreteBuilder.md`, `Theorem18Top31.md`, `DiscreteRepair.md`, `MixedBuilder.md`)

```lean
theorem discFcInputsLS_false {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q]
    {Θe : (ℕ × P.𝒜) × (Fin p → ℝ) → Measure (ℝ × ℝ × Q)} {T : TestPar}
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {hBad : MeasurableSet Bad}
    {hl : StageForecastV3.ChartsR.RetainedLists (chartsROfAtlas P ρ hρM hρC R) Θe Bad}
    {Mc Mt : Type} [MeasurableSpace Mt] {w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞} {lc : Mc → Measure Mt}
    {Ψ : Mc → (ℝ × ℝ × Q) × (Fin w → ℝ) → Mt} {hφ : Measurable φ} {hφ1 : ∫⁻ u, φ u = 1}
    (h : DiscFcInputsLS G P hρM hρC R Rf Cg hCg Θe T hBad hl φ lc Ψ hφ hφ1) : False
```

**`DiscreteRepair.pkPinnedS_false`** (`Sec08_Matching/TightnessInMean.lean`; cited in `DiscreteRepair.md`)

```lean
theorem pkPinnedS_false
    (T : StageRestGB12 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl UseFr εb εI C₁
      lamB Wst) (H : T.PkPinnedS)
    (hlocT : ∀ᵐ x ∂(stageMeas ν lab S), ∃ U ∈ 𝓝 (gOne : ℝ × ℝ × ℝ × (Fin dq → ℝ)), ∀ p ∈ U,
      p.2.1 ≠ 0 → PreservesRay (ThetaM I.G T.φ T.Ψ T.qc (lcOf I T.qc) lab (I.G.sec x))
        (gAct p) → gAct p 0 = 0) : False
```

**`DiscreteRepair.pkPinnedS_not_retainedLists`** (`Sec08_Matching/TightnessInMean.lean`; cited in `DiscreteRepair.md`)

```lean
theorem pkPinnedS_not_retainedLists
    (T : StageRestGB12 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl UseFr εb εI C₁
      lamB Wst) (H : T.PkPinnedS) (Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
    (hBad : MeasurableSet Bad)
    (hBadj : ∀ j, (stageMeas ν lab S).map ((stageCR P ν hνM hνC lab S T.R).ι j) Bad ≤
      T.εR + (T.R.ηq + T.R.εG)) :
    ¬ StageForecastV3.ChartsR.RetainedLists (stageCR P ν hνM hνC lab S T.R)
      (fun y => ThetaM I.G T.φ T.Ψ T.qc (lcOf I T.qc) lab
        (P.plaqueEv (PlaqueAtlasT.untime P y))) Bad
```

**`DiscreteRepair.stageMixV15E_hdom_false`** (`Sec08_Matching/TightnessInMean.lean`; cited in `DiscreteRepair.md`, `MixedBuilder.md`)

```lean
theorem stageMixV15E_hdom_false {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : MixedConstants} {Irt lamI lamJ γ bud : ℝ} {h : ℕ}
    {dw dq : ℕ} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {vsc : Measure (unitAreaLocus A) → I.G.Cmp → ℝ} {hvscm : ∀ η, Measurable (vsc η)}
    {Bq : Measure (unitAreaLocus A) → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {UseFr : Prop}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (T : StageMixV15E I P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h Dl vsc hvscm Bq UseFr
      εb εI Cret lamB Cm Wst) : False
```

**`DiscreteRepair.stageRelIn15WQ_hdom_false`** (`Sec08_Matching/TightnessInMean.lean`; cited in `DiscreteRepair.md`, `RelBuilder.md`)

```lean
theorem stageRelIn15WQ_hdom_false {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
    {dw dq : ℕ} {Dr : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
    {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
    {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (T : StageRelIn15WQ I P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s Dr εb εI Cret lamB
      Cm RW ΛR HL BL HA HU PS χ HS Wst) : False
```

**`DiscreteRepair.stageRestGB12_hdom_false`** (`Sec08_Matching/TightnessInMean.lean`; cited in `DiscreteRepair.md`)

```lean
theorem stageRestGB12_hdom_false
    (T : StageRestGB12 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl UseFr εb εI C₁
      lamB Wst) : False
```

**`Thm18.StratumInputs.In717B.lift_not_finite`** (`Sec07_Leaves/L717_PositiveMultiplier.lean`; cited in `Rel38Repair.md`, `SheetsScales.md`, `In717Repair.md`)

```lean
theorem In717B.lift_not_finite (I : StratumInputs 𝔐 μ) {η : Measure (unitAreaLocus A)}
    (hU : ∀ s : ℝ, η.map (fun y => SL2.uSL s • y) = η)
    {B : Type} [MeasurableSpace B] {qc : I.G.Mt → B} {n w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞}
    {Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt}
    (D : In717B I η qc φ Ψ) : ¬ IsFiniteMeasure (I.G.lift η)
```

**`false_of_multiplier_growth`** (`LengthContradiction.lean`; cited in `StratumSection7.md`, `Theorem18Top.md`, `StratumSection7b.md`, `design/Theorem18Bridge.md`)

```lean
theorem false_of_multiplier_growth {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (ρ : ℕ → Measure Ω) (hρ : ∀ j, ρ j Set.univ ≤ 1)
    (L : ℕ → Ω → ℝ) (inner outer : ι → Set Ω) {δ : ℝ} (hδ : 0 < δ)
    (hbox : ∀ j i (B : ℝ), ρ j (inner i ∩ {x | B ≤ L j x}) ≤
      ENNReal.ofReal (Real.exp (-δ * B)) * ρ j (outer i))
    (E : ℕ → Set Ω) {m₀ ε : ℝ≥0∞} (hε : ε < m₀)
    (hE : ∀ᶠ j in atTop, m₀ ≤ ρ j (E j))
    (hcover : ∀ᶠ j in atTop, ρ j (E j \ ⋃ i, inner i) ≤ ε)
    (hgrow : ∀ B : ℝ, Tendsto (fun j => ρ j (E j ∩ {x | L j x < B})) atTop (𝓝 0)) : False
```

**`MixedBuilder.StageMixV18.retained_not_compact`** (`MixedBuilder.lean`; cited in `MixedBuilder.md`)

```lean
theorem StageMixV18.retained_not_compact
    (_T : StageMixV18 I P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h Dl vscQ hvscQm Bq UseFr
      εb εI Cret lamB Cm hP)
    {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKc : RetCpt P Kc) (hne : Kc.Nonempty) :
    ¬ IsCompact Kc ∧ ∀ (νch : Measure ((ℕ × P.𝒜) × (Fin p → ℝ))) [IsFiniteMeasure νch]
      (Cd : ℝ≥0∞), Cd ≠ ⊤ → ¬ ∀ j, ν.map (PlaqueAtlasT.earlyPt P j) ≤ Cd • νch
```

**`MixedBuilder.in717C_lift_not_finite`** (`MixedBuilder.lean`; cited in `MixedBuilder.md`)

```lean
theorem in717C_lift_not_finite (I : StratumInputs 𝔐 μ) {hP : Sheets717.ProperModDeck I.G}
    {η : Measure (unitAreaLocus A)} (hU : ∀ s : ℝ, η.map (fun y => SL2.uSL s • y) = η)
    {B : Type} [MeasurableSpace B] {qc : I.G.Mt → B} {n w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞}
    {Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt}
    (D : In717C I hP η qc φ Ψ) : ¬ IsFiniteMeasure (I.G.lift η)
```

**`StageMixRelV9.StageMixV15E.false_of_oldPin`** (`MixedRepair.lean`; cited in `Theorem18Top31.md`, `MixedBuilder.md`, `MixedRepair.md`, `design/Audit9.md`)

```lean
theorem StageMixV15E.false_of_oldPin
    (T : StageMixV15E I P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h Dl vsc hvscm Bq UseFr εb
      εI Cret lamB Cm Wpos)
    (hRP : RaysPinned ν lab S (DmOf Dl (I.lvB Dl vsc) (I.measurable_lvB Dl hvscm) Bq) T.qc T.Ψ)
    (hdq : 1 ≤ dq)
    (hdim : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), I.G.comp p ∈ I.G.completeC →
      Module.finrank ℝ (Wpos (lab z) (I.G.comp p)) ≤ 1 + dw)
    (hfull : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), I.G.comp p ∈ I.G.completeC →
      ∀ t : ℝ, (Dl (lab z)).Full (SL2.aSL t • p))
    (hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC)
    (hprob : ∀ᵐ z ∂ν, lab z ∈ S → IsProbabilityMeasure (lab z))
    (hsupp : ∀ᵐ z ∂ν, lab z ∈ S → lab z (μ.support)ᶜ = 0) : False
```

**`PatchCharts.no_discrete_patch_experiments`** (`Sec08_Matching/PatchCharts.lean`; cited in `PatchCharts.md`)

```lean
theorem no_discrete_patch_experiments {I lamJ : ℝ} {m : ℕ} (hgap : (m : ℝ) - lamJ < I) {p₀ : ℝ}
    (hp₀ : 0 < p₀)
    (hexp : ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0, ∃ K : DiscreteConstants,
      K.m = m ∧ K.B = B ∧ K.q = q ∧ ∀ᶠ h : ℕ in Filter.atTop, ∃ (bud' : ℝ)
        (Z : DiscreteExperiment K I lamJ γ p₀ bud' h), ∃ _ : IsFiniteMeasure Z.ρ,
        Z.ρ univ ≤ 1 ∧ Nonempty (PatchLoss Z.ρ Z.E Z.s bud)) :
    False
```

**`PatchCharts.no_mixed_patch_experiments`** (`Sec08_Matching/PatchCharts.lean`; cited in `PatchCharts.md`)

```lean
theorem no_mixed_patch_experiments {I lamJ : ℝ} {m : ℕ} (hgap : (m : ℝ) - lamJ < I) {p₀ : ℝ}
    (hp₀ : 0 < p₀)
    (hexp : ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0, ∃ K : MixedConstants,
      K.m = m ∧ K.B = B ∧ K.q = q ∧ ∀ᶠ h : ℕ in Filter.atTop, ∃ (bud' : ℝ)
        (Z : MixedExperiment K I lamJ γ p₀ bud' h), ∃ _ : IsFiniteMeasure Z.ρ,
        Z.ρ univ ≤ 1 ∧ Nonempty (PatchFlatLoss Z.ρ Z.E Z.s bud)) :
    False
```

**`PatchCharts.no_rel_patch_experiments`** (`Sec08_Matching/PatchCharts.lean`; cited in `PatchCharts.md`)

```lean
theorem no_rel_patch_experiments {I lamJ : ℝ} {m : ℕ} (hgap : (m : ℝ) - lamJ < I) {p₀ : ℝ}
    (hp₀ : 0 < p₀)
    (hexp : ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0, ∃ K : DiscreteConstants,
      K.m = m ∧ K.B = B ∧ K.q = q ∧ ∀ᶠ h : ℕ in Filter.atTop, ∃ (bud' : ℝ)
        (Z : RelExperiment K I lamJ γ p₀ bud' h), ∃ _ : IsFiniteMeasure Z.ρ,
        Z.ρ univ ≤ 1 ∧ Nonempty (PatchFlatLoss Z.ρ Z.E Z.s bud)) :
    False
```

**`PlaqueLabel.not_fac_of_relStab_ne`** (`Sec07_Leaves/PlaqueLabel.lean`; cited in `PlaqueLabel.md`)

```lean
theorem not_fac_of_relStab_ne (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Gd : unitAreaLocus A → Prop) {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {p : ℕ}
    (LA : LabelAtlas I.G lab (I.gWpos FI Fl Gd 0) p)
    {q q' : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) (hq' : I.G.comp q' ∈ I.G.completeC)
    (hc : I.G.comp q = I.G.comp q')
    (hd : Module.finrank ℝ (I.gWpos FI Fl Gd 0 (lab (I.G.pr q)) (I.G.comp q)) = p)
    (hd' : Module.finrank ℝ (I.gWpos FI Fl Gd 0 (lab (I.G.pr q')) (I.G.comp q')) = p)
    (hne : I.relStab (lab (I.G.pr q)) ≠ I.relStab (lab (I.G.pr q'))) :
    ¬ ∃ Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ),
      ∀ a, LA.plane a = Wf (LA.cmp a)
```

**`CocyclePinS.StageRelIn17.not_K_stage`** (`Sec11_Relative/WalkBasePoint.lean`; cited in `Builders20.md`, `RelBuilder.md`)

```lean
theorem StageRelIn17.not_K_stage
    (T : StageRelIn17 I P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s Dr εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS Wst hSK hP hnP hPSm hPSi)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s) :
    (∀ z, lab z ∈ S → ¬ I.relStab (lab z) = I.G.V.K) ∧ 1 ≤ I.G.V.r ∧
      0 < (relObjS I P ν hνM hνC lab S T.R T.hd s T.Rf T.c T.Cz).Qd
```

**`CocyclePinS.in717C_lift_infinite`** (`Sec11_Relative/WalkBasePoint.lean`; cited in `RelBuilder.md`)

```lean
theorem in717C_lift_infinite {B : Type} [MeasurableSpace B] {qc : I.G.Mt → B} {n w : ℕ}
    {φ : (Fin w → ℝ) → ℝ≥0∞} {Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt}
    {η : Measure (unitAreaLocus A)} (hU : ∀ s : ℝ, η.map (fun y => SL2.uSL s • y) = η)
    (D : Thm18.StratumInputs.In717C I hP η qc φ Ψ) : ¬ IsFiniteMeasure (I.G.lift η)
```

**`Sat6Grid.NearTestsGrp.false_of_far`** (`Sat6Grid.lean`; cited in `sat/grid.md`, `sat/rel.md`)

```lean
theorem NearTestsGrp.false_of_far
    (T : NearTestsGrp S G Rn Am Epl Ppl zc emb ms Sc Fr Gi cx J yv ρs) {δ₀ : ℝ} (hδ : 0 < δ₀)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ N j ω, ω ∈ S.Ret N j ∧ ω ∈ S.Ret N (j + h) ∧ 0 ≤ ρs N j ω ∧
      ρs N j ω < ε ∧ ∃ a ∈ Sc N j ω, δ₀ ≤ eucl (Gi N j ω a *ᵥ cx N j ω)) : False
```

**`Sat6Grid.RowFramesIn.false_of_small_row`** (`Sat6Grid.lean`; cited in `sat/grid.md`)

```lean
theorem RowFramesIn.false_of_small_row {h : ℕ} {lamJ γ : ℝ} {yP : S.Pt → Fin K.d → ℝ}
    {Good : ℕ → ℕ → S.X → Prop} (Fr : RowFramesIn S h lamJ γ yP Good)
    (hsm : ∀ ε : ℝ, 0 < ε → ∃ N j ω, Good N j ω ∧ ∃ a ∈ S.Suc N j ω, ∃ t < ε, yP a = t • S.y N j ω) :
    False
```

**`Sat6Inc.IncPinnedR.false_of_stage`** (`Sec09_Counting/IncidencePerVisit.lean`; cited in `sat/grid.md`, `sat/rel.md`)

```lean
theorem IncPinnedR.false_of_stage {Irt γ lam : ℝ} (rd : S.X → unitAreaLocus A)
    {F : (ℕ × P.𝒜) → S.𝒯 → (Ep p →ₗ[ℝ] Vd d)} {ε C₁ : ℝ} (hC₁ : 0 < C₁)
    (D : ∀ N, Nonempty (IncPinnedR S N Irt γ lam
      (fun j ω => PlaqueAtlasT.earlyPt P j (rd ω)) F ε C₁))
    {K₀ : Set (P.𝒜 × (Fin p → ℝ))} (hK₀ : IsCompact K₀)
    (hret : ∀ N j, ∀ ω ∈ S.Ret N j, PlaqueAtlasT.earlyPt P j (rd ω) ∈
      PlaqueAtlasT.untime P ⁻¹' K₀)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hrow : ∀ N j, ∀ ω ∈ S.Ret N j,
      r₀ ≤ ‖(Real.exp (-(j : ℝ)))⁻¹ • F (PlaqueAtlasT.earlyPt P j (rd ω)).1 (S.retMat j ω)
        (cone1 (PlaqueAtlasT.earlyPt P j (rd ω)).2)‖)
    (hmass : ∀ M : ℝ≥0∞, M ≠ ⊤ → ∃ N n, M < ∑ j ∈ Finset.range n, S.ρ (S.Ret N j)) : False
```

**`Sat6RelInc.incPinnedR_false`** (`Sat6RelInc.lean`; cited in `sat/rel.md`)

```lean
theorem incPinnedR_false
    (T : StageRelIn24 I Fm P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s εb εI Cret lamB Cm
      RW ΛR HL BL HA HU PS χ HS hSK hSs hnP hPSm hPSi VP hna hp)
    (hG : Sat7.ProperMod I.G) (hC : 0 < Cret) (jl : ℕ) (hjl : T.jl₀ ≤ jl)
    (hGb : ∀ j, stageMeas ν lab S
      (Gb7 I.G P T.hd (K.KJ * Real.exp (-Cm)) lamB γ lamI εI Cret h jl j)ᶜ ≤ εb)
    (hbE : bud < (stageMeas ν lab S E).toReal)
    {K₀ : Set (P.𝒜 × (Fin p → ℝ))} (hK₀ : IsCompact K₀)
    (hKr : T.Kr ⊆ PlaqueAtlasT.untime P ⁻¹' K₀)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hrow : ∀ N j, ∀ ω ∈ (T.Sk jl T.hBadm).Ret N j,
      r₀ ≤ ‖(Real.exp (-(j : ℝ)))⁻¹ • Fstr I.G P (PlaqueAtlasT.earlyPt P j ω).1
        ((T.Sk jl T.hBadm).retMat j ω) (cone1 (PlaqueAtlasT.earlyPt P j ω).2)‖)
    (D : ∀ N, Nonempty (IncPinnedR (T.Sk jl T.hBadm) N Irt γ lamI (PlaqueAtlasT.earlyPt P)
      (Fstr I.G P) εI Cret)) : False
```

**`Sat6RelStage.GraphToy.toyObj_not_GOK`** (`Sec11_Relative/WedgeOnto.lean`; cited in `sat/rel.md`)

```lean
theorem toyObj_not_GOK {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ]
    {W : ℕ → Z → ℝ} {Bst : ℝ} (D : ChartsR ρ W Bst) {η κ c Cz : ℝ} {h : ℕ}
    (hη : tauRel h * c < η) (j : ℕ) (w : (ℤ × D.𝒜) × D.𝒜) :
    ¬ (toyObj D η κ c Cz).GOK h j w
```

**`Sat6Toy.toyIncR_false`** (`Sat6ToyInst.lean`; cited in `sat/grid.md`)

```lean
theorem toyIncR_false (m : ℝ) (J₀ : ℕ) {Irt γ lam ε C₁ : ℝ} (hC₁ : 0 < C₁) :
    ¬ ∀ N, Nonempty (IncPinnedR (toySkel m J₀) N Irt γ lam plT FT ε C₁)
```

**`Sat6Toy.toyNear_false_of_suc`** (`Sat6ToyInst.lean`; cited in `sat/grid.md`)

```lean
theorem toyNear_false_of_suc {m : ℝ} (hm : |m| ≤ 1) (hm1 : m < 1) {J₀ h : ℕ} {Rn : ℝ} {n' : ℕ}
    {zc : Submodule ℝ (Fin 5 → ℝ) → Fin n' → ℝ} {emb : Fin n' → Fin (toyGrid hm J₀ h).n}
    {ms : ℕ → (toyGrid hm J₀ h).α → ℝ}
    (T : NearTestsGrp (toySkel m J₀) (toyGrid hm J₀ h) Rn (fun B => B)
      (fun _ j x => Et m 1 j x) (fun a => Et m 1 a.1 a.2) zc emb ms (toySkel m J₀).Suc
      (fun _ j x => Ft m 1 j x) (fun _ j x a => Gt m 1 j x a) (fun _ _ _ _ => 1) Jt
      (fun _ _ _ => yv) (ρt m 1)) : False
```

**`Sat7DiscRet.AltModelSE.false_of_far`** (`Sat7DiscRet.lean`; cited in `sat/grid.md`, `sat/rel.md`)

```lean
theorem AltModelSE.false_of_far (Md : AltModelSE rT Bad O T srcC H v Φ φ lc Ψ Ret hv κ)
    {δ : ℝ} (hδ : 0 < δ) (far : ℝ → ℕ → ℕ → Set (Z × D.𝒜))
    (hfar : ∀ R N j, ∀ q ∈ far R N j, failQ O T H Φ Bad N j q ∧
      R < |Real.log (O.Ω (O.F (D.ι j q.1).1 *ᵥ srcC j q.1) (O.yr q.2))|)
    (hmass : ∀ R : ℝ, ∃ᶠ N : ℕ in atTop, ENNReal.ofReal (δ * N) <
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => D.j₀ ≤ j),
        hitE ρ (fun N j => H j ∩ Ret N j) v hv κ N j (far R N j)) : False
```

**`Sat7DiscRet.not_discFcInputs_of_far`** (`Sat7DiscRet.lean`; cited in `sat/grid.md`)

```lean
theorem not_discFcInputs_of_far {dP : ℕ} {cell : (N : ℕ) → ℕ → Z → Fin (dP + 1) → Fin (N + 1)}
    [Nontrivial (D.𝒜 × D.Xs)] {hφ : Measurable φ} {hφ1 : ∫⁻ u, φ u = 1}
    {hr : 0 < rT} {gl : 𝒜p → D.𝒜}
    {δ : ℝ} (hδ : 0 < δ) (far : ℝ → ℕ → ℕ → Set (Z × D.𝒜))
    (hfar : ∀ R N j, ∀ q ∈ far R N j, failQ O T H Φ Bad N j q ∧
      R < |Real.log (O.Ω (O.F (D.ι j q.1).1 *ᵥ srcC j q.1) (O.yr q.2))|)
    (hmass : ∀ R : ℝ, ∃ᶠ N : ℕ in atTop, ENNReal.ofReal (δ * N) <
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => D.j₀ ≤ j),
        hitE ρ (fun N j => H j ∩ Ret N j) v hv κ N j (far R N j)) :
    ¬ DiscFcInputsLSzE H v dP cell Φ Bad rT O T srcC φ lc Ψ hφ hφ1 hr Ret hv κ gl
```

**`Sat7Mix.mixFcChoicePe_false_of_far`** (`Sec10_Mixed/DensityLoss.lean`; cited in `sat/mix.md`)

```lean
theorem mixFcChoicePe_false_of_far {d₀ : ℕ} {O : MixTestObj D d₀}
    {Dp : ℕ → (ℤ × D.𝒜) × D.𝒜 → Submodule ℝ (En O.n)} {T : MixPar} {pc j₀ : ℕ}
    {H : ℕ → Set Z} {labp : ℕ → ℕ → Z → ℤ × 𝒜p} {hlab : ∀ N j, Measurable (labp N j)}
    {κ : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜} {cube : ℕ → Z → Fin (pc + 1) → ℝ} {gl : 𝒜p → D.𝒜}
    {Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs}
    {Md : DispModelSPe Θe Bad pc 𝒜p φ lc Ψ} {hφ : Measurable φ} {hφ1 : ∫⁻ u, φ u = 1}
    {hl : ChartsR.RetainedLists D Θe Bad}
    (C : MixFcChoicePe O Dp T pc j₀ H labp hlab κ cube gl Φ Md hφ hφ1 hl)
    {j : ℕ} (hj : j₀ ≤ j) (l : (ℤ × 𝒜p) × D.𝒜) (hfail : ¬ O.GOK T j (lwP gl l))
    (hDp : ∃ v ∈ Dp j (lwP gl l), v ≠ 0) (u : En O.n) (hu : O.Δ₀ j (lwP gl l) u ≠ 0)
    (hfar : ‖O.Δ₀ j (lwP gl l) u‖ ≤ dj j * ‖O.Δ₀ j (lwP gl l)‖ *
      infDist (O.Δ₀ j (lwP gl l) u) (Dp j (lwP gl l) : Set (En O.n))) : False
```

**`MixRel22.mixV22L_false_of_mixedIncRate`** (`Sec10_Mixed/IncidenceStatement.lean`; cited in `sat/mix.md`)

```lean
theorem mixV22L_false_of_mixedIncRate {h s ℓ : ℕ} {Λ : ℕ → ℝ} (hp : p = 1 + s + ℓ)
    (T : StageMixV22L I GD hdeck P ν hνM hνC lab hL S hS E K (MixedCase.mixedIncRate s Λ ℓ) (Λ ℓ)
      lamJ γ bud h Dl vscQ hvscQm Bq UseFr εb εI Cret lamB Cm Wpos emix) : False
```

**`MixRel22.mixRowFrames_false`** (`Sat7MixRow.lean`; cited in `sat/mix.md`)

```lean
theorem mixRowFrames_false
    (T : StageMixV22 I P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h Dl vscQ hvscQm Bq UseFr
      εb εI Cret lamB Cm Wpos emix) (hU : ¬ UseFr) (jl : ℕ) (hjl : T.jl₀ ≤ jl)
    (hCu : 0 ≤ T.Tp.Cu) (hCw : 0 ≤ T.Tp.Cw) (hcp : 0 ≤ T.Tp.c)
    (hcr : 0 ≤ T.Tp.cr)
    {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKc : MeasurableSet Kc) (hKcR : RetCpt P Kc) (J : ℕ)
    (N j : ℕ) (ω : unitAreaLocus A)
    (hω : ω ∈ (T.toV21.Sk jl hKc J (MeasurableSet.empty)).Ret N j)
    (i : Fin T.M.Kp) (hi : ω ∈ T.M.A j i) (a : ℕ × P.𝒜)
    (Q : Matrix (Fin (p + 1 + 1)) (Fin (p + 1 + 1)) ℝ) (hQ : IsUnit Q.det)
    (hF : IsUnit ((mixFt I.G P T.hd (CDQ.mvOfQ I P lab Dl (CDQ.DmQ I Dl vscQ hvscQm Bq) T.hd)
        ((stageCR P ν hνM hνC lab S T.R).ι j ω).1).transpose *
      mixFt I.G P T.hd (CDQ.mvOfQ I P lab Dl (CDQ.DmQ I Dl vscQ hvscQm Bq) T.hd)
        ((stageCR P ν hνM hνC lab S T.R).ι j ω).1).det)
    (hpl : mixFt I.G P T.hd (CDQ.mvOfQ I P lab Dl (CDQ.DmQ I Dl vscQ hvscQm Bq) T.hd) a =
      mixFt I.G P T.hd (CDQ.mvOfQ I P lab Dl (CDQ.DmQ I Dl vscQ hvscQm Bq) T.hd)
        ((stageCR P ν hνM hνC lab S T.R).ι j ω).1 * Q)
    (c : Fin T.sz → ℝ)
    (hrow : rowCast I.G T.hd (labRow I.G P a) =
      rowCast I.G T.hd (labRow I.G P ((stageCR P ν hνM hνC lab S T.R).ι j ω).1) +
        T.SZ ((stageCR P ν hνM hνC lab S T.R).ι j ω).1 *ᵥ c)
    (hbig : K.C₀ ^ 2 < nsq (T.SZ ((stageCR P ν hνM hνC lab S T.R).ι j ω).1 *ᵥ c)) : False
```

**`MixRel22.StageMixV25L.false_of_irregular_section`** (`Sat9MixSection.lean`; cited in `sat/mix.md`)

```lean
theorem StageMixV25L.false_of_irregular_section
    (T : StageMixV25L I Fm GD FI Fl hl D Wf ν hνM hνC hL S hS E K Irt lamI lamJ γ bud h Pc lq hlq
      Bq hBq UseFr εb εI Cret lamB Cm Is7 hdw Gd HS Gr) (hbud1 : bud ≤ 1)
    {Fd : Set (En K.dc.d × (Fin K.dc.d → ℝ))} (hFd : MeasurableSet Fd)
    (hsec : ∀ x, (WithLp.toLp 2 (rowCast I.G T.hd (I.G.dev (I.G.sec x)).1),
      rowCast I.G T.hd (I.G.dev (I.G.sec x)).2) ∈ Fd)
    (hbad : ∀ (x₀ : En K.dc.d) (w : Fin (p + 1) → En K.dc.d) (y : Fin K.dc.d → ℝ),
      volume (Icc (0 : Fin (p + 1) → ℝ) 1 ∩ {z | (cubeRow x₀ w z, y) ∉ Fd}) ≠ 0) : False
```

**`SheetsScales.in717A_false`** (`Basic/CompactGoodSets.lean`; cited in `SheetsScales.md`, `Theorem18Top31.md`, `MixedBuilder.md`, `RelBuilder.md`, `In717Repair.md`)

```lean
theorem in717A_false {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    {η : Measure (unitAreaLocus A)} (hU : ∀ s : ℝ, η.map (fun y => SL2.uSL s • y) = η)
    {B : Type} [MeasurableSpace B] {qc : I.G.Mt → B} {n w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞}
    {Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt}
    (D : StratumInputs.In717A I η qc φ Ψ) : False
```

**`SheetsScales.in717_false`** (`Basic/CompactGoodSets.lean`; cited in `SheetsScales.md`)

```lean
theorem in717_false {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    {η : Measure (unitAreaLocus A)} (hU : ∀ s : ℝ, η.map (fun y => SL2.uSL s • y) = η)
    {B : Type} [MeasurableSpace B] {qc : I.G.Mt → B} {n w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞}
    {Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt}
    (D : StratumInputs.In717 I η qc φ Ψ) : False
```

**`SheetsScales.lift_not_finite`** (`Basic/CompactGoodSets.lean`; cited in `Rel38Repair.md`, `SheetsScales.md`, `In717Repair.md`)

```lean
theorem lift_not_finite {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    {η : Measure (unitAreaLocus A)} (hU : ∀ s : ℝ, η.map (fun y => SL2.uSL s • y) = η)
    (h0 : I.G.lift η ≠ 0) : ¬ IsFiniteMeasure (I.G.lift η)
```

**`SheetsScales.stageMixV15D_false`** (`Basic/CompactGoodSets.lean`; cited in `SheetsScales.md`, `Theorem18Top31.md`, `MixedBuilder.md`)

```lean
theorem stageMixV15D_false {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : MixedConstants} {Irt lamI lamJ γ bud : ℝ} {h : ℕ}
    {dw dq : ℕ} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {lv : Measure (unitAreaLocus A) → I.G.Cmp → Fin dq → ℝ} {hlv : ∀ η, Measurable (lv η)}
    {Bq : Measure (unitAreaLocus A) → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {UseFr : Prop}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (T : StageMixV15D I P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h Dl lv hlv Bq UseFr εb
      εI Cret lamB Cm Wst)
    (hUS : ∀ᵐ z ∂ν, ∀ s : ℝ, (lab z).map (fun y => SL2.uSL s • y) = lab z) : False
```

**`SheetsScales.stageRelIn15WQ_false`** (`Basic/CompactGoodSets.lean`; cited in `SheetsScales.md`, `Theorem18Top31.md`, `RelBuilder.md`)

```lean
theorem stageRelIn15WQ_false {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
    {dw dq : ℕ} {Dr : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ} {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
    {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
    {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (T : StageRelIn15WQ I P ν hνM hνC lab hL S hS E K Irt lamI lamJ γ bud h s Dr εb εI Cret lamB
      Cm RW ΛR HL BL HA HU PS χ HS Wst)
    (hUS : ∀ᵐ z ∂ν, ∀ s : ℝ, (lab z).map (fun y => SL2.uSL s • y) = lab z) : False
```

**`SheetsScales.stageRestGB12_false`** (`Basic/CompactGoodSets.lean`; cited in `LEDGER-round8.md`, `SheetsScales.md`, `Theorem18Top31.md`, `In717Repair.md`, `design/Audit9.md`, `README.md`)

```lean
theorem stageRestGB12_false {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
    {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {E : Set (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ} {K : DiscreteConstants}
    {Irt lamI lamJ γ bud : ℝ} {h : ℕ} {dw dq : ℕ}
    {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq} {UseFr : Prop}
    {εb : ℝ≥0∞} {εI C₁ lamB : ℝ}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (T : StageRestGB12 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl UseFr εb εI C₁
      lamB Wst)
    (hUS : ∀ᵐ z ∂ν, ∀ s : ℝ, (lab z).map (fun y => SL2.uSL s • y) = lab z) : False
```

**`not_stabilizer_of_exceptional`** (`Sec07_Leaves/Stabilizer.lean`; cited in `StratumSection7.md`, `StratumExperiment.md`, `design/AuditTheorem18.md`)

```lean
theorem not_stabilizer_of_exceptional [HasOuterApproxClosed X]
    (π : Z → X) (hπ : Continuous π) (hπe : ∀ (g : SL(2, ℝ)) (z : Z), π (g • z) = g • π z)
    (R : K → Z → Z) (hR : Continuous fun p : K × Z => R p.1 p.2) (hR0 : ∀ z, R 0 z = z)
    (hRadd : ∀ (v w : K) (z : Z), R (v + w) z = R v (R w z))
    (hRa : ∀ (t : ℝ) (w : K) (z : Z),
      SL2.aSL t • R w z = R (Real.exp t • w) (SL2.aSL t • z))
    (hRu : ∀ (s : ℝ) (w : K) (z : Z), SL2.uSL s • R w z = R w (SL2.uSL s • z))
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hext : ∀ ν : Measure X, IsProbabilityMeasure ν →
      (∀ s, ν.map (fun x => SL2.uSL s • x) = ν) → ν ≪ μ → ν = μ)
    (μt : Measure Z) (hμt : μt.map π ≪ μ) (hμtR : ∀ v, μt.map (R v) = μt)
    (hdom : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ ν : Measure Z, IsProbabilityMeasure ν → ν.map π = μ → ν ≤ C • μt)
    (η : Measure Z) [IsProbabilityMeasure η]
    (hηU : ∀ s, η.map (fun z => SL2.uSL s • z) = η)
    (hgen : ∀ f : BoundedContinuousFunction X ℝ,
      Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, ∫ z, f (π (SL2.aSL (-t) • z)) ∂η) / T) atTop
        (𝓝 (∫ x, f x ∂μ)))
    (hexc : η.map π ≠ μ) {q : ℝ} (hq : q ≠ 0) (w : K)
    (hstab : η.map (fun z => SL2.aSL q • R w z) = η) : False
```

**`StageIncV3.StageRestV4.Sk_not_const`** (`Sec09_Counting/IncidenceSectionMap.lean`; cited in `StageIncV3.md`)

```lean
theorem StageRestV4.Sk_not_const
    (T : StageRestV4 I P ν hνM hνC lab hL S hS E W K Irt lamI lamJ γ bud h Dl)
    {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKc : MeasurableSet Kc) (J : ℕ)
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hBad : MeasurableSet Bad) (lamJ' γ' : ℝ)
    (hγ : γ' < lamJ') (ω : unitAreaLocus A) :
    ∃ h₀ : ℕ, ∀ h' : ℕ, h₀ ≤ h' →
      ¬ ∃ (A₀ : Matrix (Fin K.d) (Fin K.d) ℝ) (Qf : Matrix (Fin K.d) (Fin K.m) ℝ),
        (∀ o, (T.Sk hKc J hBad).A o = A₀) ∧ Qf.transpose * Qf = 1 ∧
        Real.sqrt (gramDet (A₀ * Qf)) ≤ K.KJ * Real.exp ((-lamJ' + γ') * h')
```

**`Cosets.false_of_length_growth_ae`** (`Sec05_Flags/ComponentsAndTightness.lean`; cited in `StratumCosets.md`)

```lean
theorem false_of_length_growth_ae {ι : Type*} [Fintype ι] (ρ : ℕ → Measure Y)
    (hρ : ∀ j, ρ j univ ≤ 1)
    (Bc : ℕ → ι → Type*) [∀ j i, MeasurableSpace (Bc j i)] (π : ∀ j i, Y → Bc j i)
    (β : ∀ j i, Measure (Bc j i)) (κl : ∀ j i, Bc j i → Measure Y)
    (hdis : ∀ j i, IsFiberDisintegration (ρ j) (π j i) (β j i) (κl j i))
    (Lb : ∀ j i, Bc j i → ℝ) (hLb : ∀ j i, Measurable (Lb j i)) (L : ℕ → Y → ℝ)
    (hL : ∀ j i x, L j x = Lb j i (π j i x))
    {δ : ℝ} (hδ : 0 < δ) (τ : ∀ j i, Bc j i → Y → Y) (hτ : ∀ j i b, Measurable (τ j i b))
    (hmult : ∀ j i, ∀ᵐ b ∂(β j i), (κl j i b).map (τ j i b) =
      ENNReal.ofReal (Real.exp (-(δ * Lb j i b))) • κl j i b)
    (inner outer : ι → Set Y) (hin : ∀ i, MeasurableSet (inner i))
    (hout : ∀ i, MeasurableSet (outer i))
    (hmargin : ∀ j i b, ∀ x ∈ inner i, τ j i b x ∈ outer i)
    (E : ℕ → Set Y) {m₀ ε : ℝ≥0∞} (hε : ε < m₀) (hE : ∀ᶠ j in atTop, m₀ ≤ ρ j (E j))
    (hcover : ∀ᶠ j in atTop, ρ j (E j \ ⋃ i, inner i) ≤ ε)
    (len : ℕ → Y → ℝ) {c : ℝ} (hc : 0 < c) (hlen0 : ∀ j x, x ∈ E j → 0 ≤ len j x)
    (hmul : ∀ j x, x ∈ E j → c ≤ L j x * len j x)
    (hsmall : ∀ r : ℝ, 0 < r → Tendsto (fun j => ρ j (E j ∩ {x | r ≤ len j x})) atTop (𝓝 0)) :
    False
```

**`Thm18.false_of_length_growth`** (`Sec07_Leaves/SeveralBranches.lean`; cited in `StratumStages2.md`, `StratumSection7b.md`, `design/AuditTheorem18.md`)

```lean
theorem false_of_length_growth {ι : Type*} [Fintype ι] (ρ : ℕ → Measure Y)
    (hρ : ∀ j, ρ j univ ≤ 1)
    -- the coset disintegrations and the multipliers (constant on cosets)
    (Bc : ℕ → ι → Type*) [∀ j i, MeasurableSpace (Bc j i)] (π : ∀ j i, Y → Bc j i)
    (β : ∀ j i, Measure (Bc j i)) (κl : ∀ j i, Bc j i → Measure Y)
    (hdis : ∀ j i, IsFiberDisintegration (ρ j) (π j i) (β j i) (κl j i))
    (Lb : ∀ j i, Bc j i → ℝ) (hLb : ∀ j i, Measurable (Lb j i)) (L : ℕ → Y → ℝ)
    (hL : ∀ j i x, L j x = Lb j i (π j i x))
    {δ : ℝ} (hδ : 0 < δ) (τ : ∀ j i, Bc j i → Y → Y) (hτ : ∀ j i b, Measurable (τ j i b))
    (hmult : ∀ j i b, (κl j i b).map (τ j i b) =
      ENNReal.ofReal (Real.exp (-(δ * Lb j i b))) • κl j i b)
    (inner outer : ι → Set Y) (hin : ∀ i, MeasurableSet (inner i))
    (hout : ∀ i, MeasurableSet (outer i))
    (hmargin : ∀ j i b, ∀ x ∈ inner i, τ j i b x ∈ outer i)
    -- the transported set where `L_0 ≥ c`, its mass and tightness
    (E : ℕ → Set Y) {m₀ ε : ℝ≥0∞} (hε : ε < m₀) (hE : ∀ᶠ j in atTop, m₀ ≤ ρ j (E j))
    (hcover : ∀ᶠ j in atTop, ρ j (E j \ ⋃ i, inner i) ≤ ε)
    -- lengths of the pulled-back unit representative
    (len : ℕ → Y → ℝ) {c : ℝ} (hc : 0 < c) (hlen0 : ∀ j x, x ∈ E j → 0 ≤ len j x)
    (hmul : ∀ j x, x ∈ E j → c ≤ L j x * len j x)
    (hsmall : ∀ r : ℝ, 0 < r → Tendsto (fun j => ρ j (E j ∩ {x | r ≤ len j x})) atTop (𝓝 0)) :
    False
```

**Refutations still in Lean:** `Sat6Depth.PatchFirstRow.false_of_floor_osc`, `PaperLibFalse.not_paperLib_isAbelianStratum`.

# What was deleted in round 21

Commit **aead8b6** is the last one with everything named here. The rule was the same as in round 20, with
the roots `Main`, `Cited`, `Sat20*`, `Sec13*`, the names in `MAP.md` and the modules in work. 16 modules went and about 400
declarations in 91 further files: 1218 modules and 474,045 lines before, 1202 and 463,460 after (before the comments were
shortened).

| module | what it was; what does its work now |
|---|---|
| `MainResults` | the main results from lists of inputs; `Main` has them without inputs |
| `StageDiscV6`, `StageMixedV8` | old builders of the discrete and the mixed stages; `Top38StageDisc`, `Sat8MixStage` |
| `Sat13TopAreaPin` | check that the clause on the area determines the area functional |
| `Sat18ComOneZero` | Theorem 1.8 without relative periods, a special case |
| `Sat18CntMain` | Theorem 1.4 for domains with slits from a hypothesis; `Main`, `Sat18CntFull` |
| `Sat18GeoAct`, `Sat18GeoBridge`, `Sat18GeoBridgeB`, `Sat18GeoUse` | the first bridge from strata to cylinders; `Sat18Cnt*`, `Sat19ComCnt` |
| `Sat18GeoCharge`, `Sat18GeoEdge`, `Sat18GeoLift`, `Sat18GeoStrip` | cylinders and saddle connections for that bridge; `Sat18CntSad`, `Sat18CntBdry`, `Sat18CntLift`, `Sat18CntStrip` |
| `Sat18GeoFam`, `Sat18GeoTraj` | periodic families of a polygonal surface are its cylinders; `Sat18CntLaidFam`, `Sat18CntLaidGeo` |

Among the declarations are the refutations of old hypotheses that round 20 had kept: `BackwardMoments.exceptional_labels_pos`, `DiscreteBuilder.lsz_quantifier_not_at_two`, `DiscreteBuilder.not_isCompact_retCpt`, `DiscreteBuilder.stageRestV5_hdom_false`, `DiscreteRepair.plaque_hdom_false`, `DiscreteRepair.timed_dom_false`, `Thm18.StratumInputs.false_of_field_one_nonneg_B`, `RelPins.RelGraphDataUPQ.false_of_K_le_D`, `RelPins.RelGraphDataUPR.false_of_K_le_D`, `Sat12Rel.no_cut`, `Sat13Disc.not_cr_pos`, `Sat6Charts.plaqueAtlas_false_of_completeC_eq_univ`, `Sat6RelStage.GraphToy.rowToy_fail`, `Sat7Rel.NearTestsG.false_of_bot`, `Sat7Rel.RelRowFramesR.false_of_far`, `StageCodingV3.pinnedSkel_not_const`, `StageCodingV3.pinnedSkel_not_const_eventually`, `StageDiscV6.StageRestV6.not_mem_suc_of_far`, `StageDiscV7.AltModel.not_failP_of_empty`, `StageForecastV3.not_locSymBall_scalarRay`, `StageGraphObjs.mixObj_not_GOK_of_far`, `StageGraphObjs.relObj_not_GOK_of_far`, `StageIncV3.IncPinned.H_eq_empty`, `StageIncV3.IncPinned.false_of_recurrent`, `StageLossV4.StageRestV5.SkG_not_const`, `StageMixedV6.StageMixV6.not_mem_suc_of_graphFail`, `StageMixedV6.StageMixV6.not_mem_suc_of_rowFail`, `StageMixedV7.StageMixV7.not_GOK_of_far`, `StageMixedV8.StageMixV8.not_ROK_of_far`, `RaysV3.not_hker_scalarRay`, `StageRelV6.StageRelIn.not_mem_suc_of_graphFail`, `StageTestsV4.forecastT_not_degenerate`, `StageTestsV4.not_rowOK_of_far`, `Top28Sanity.toy_old_hbasis_false`.
