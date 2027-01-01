# December 30 manuscript

[Edition and notation](edition.md) · [Named results](edition-index.md) · [Labeled equations](edition-equations.md) · [Unnumbered displays](edition-displays.md)

Each inventory counts occurrences. A display can also be part of a named theorem. A verified entry applies under the hypotheses of its cited formalization.

**Named environments** · 199 verified · 3 assumptions · 1 definition

**Labeled equations** · 570 verified · 129 definitions or hypotheses · 30 unmapped · 29 partial

**Unnumbered displays** · 754 verified · 270 definitions or hypotheses · 87 partial · 52 unreviewed · 2 external dependencies

The edition review cites 139 distinct root theorems, including previously proved results. The earlier proof catalogs remain required.

## Named environments

199 verified · 3 assumptions · 1 definition

Printed numbers and pages refer to the supplied PDF. The label links to the revised TeX. Scope links retain the earlier review. Additional links identify proofs for the revised conventions.

| No. | Page | Source | Status | Evidence |
| --- | ---: | --- | --- | --- |
| 2.1 | 6 | [ass:uvpe-source](../paper/UV-25815937.tex#L912-L932) | assumption | [Scope](claims-expanded.md?plain=1#L15) |
| 3.1 | 13 | [prop:visit-cycle-uv](../paper/UV-25815937.tex#L1742-L1757) | verified | [Revised hypotheses](corrections.md) · [`UV.VisitCycle.finite_arrow_determinant`](../UV/VisitDeterminant.lean) |
| 3.2 | 15 | [prop:uvpeP-Dirac-Hardy](../paper/UV-25815937.tex#L2136-L2142) | verified | [Scope](claims-expanded.md?plain=1#L17) · [First root proof](../UV/RevisionBoundaryDensity.lean) |
| 3.3 | 16 | [prop:g5I-mixed](../paper/UV-25815937.tex#L2207-L2216) | verified | [Scope](claims-expanded.md?plain=1#L18) · [First root proof](../UV/RevisionBoundaryDensity.lean) |
| 3.4 | 16 | [prop:g5I-isospectral](../paper/UV-25815937.tex#L2229-L2237) | verified | [Scope](claims-expanded.md?plain=1#L19) · [First root proof](../UV/RevisionBoundaryBands.lean) |
| 3.5 | 17 | [prop:phys-uv-boundary-overlap](../paper/UV-25815937.tex#L2362-L2380) | verified | [Scope](claims-expanded.md?plain=1#L20) · [First root proof](../UV/ContinuationBoundaryPairing.lean) |
| 3.6 | 19 | [prop:final-collar-uv](../paper/UV-25815937.tex#L2687-L2702) | verified | [Scope](claims-expanded.md?plain=1#L21) · [First root proof](../UV/ResumeCollarSpectral.lean) |
| 3.7 | 20 | [cor:final-collar-joint-uv](../paper/UV-25815937.tex#L2817-L2831) | verified | [Scope](claims-expanded.md?plain=1#L22) · [First root proof](../UV/ResumeCollarHeat.lean) |
| 3.8 | 21 | [prop:normal-spin-gap-uv](../paper/UV-25815937.tex#L2895-L2912) | verified | [Scope](claims-expanded.md?plain=1#L23) · [First root proof](../UV/FurtherBoundaryCollar.lean) |
| 3.9 | 22 | [prop:normal-spin-average-uv](../paper/UV-25815937.tex#L3022-L3034) | verified | [Scope](claims-expanded.md?plain=1#L24) · [First root proof](../UV/FurtherBoundaryCollar.lean) |
| 4.1 | 25 | [thm:uvpeN-directional-power](../paper/UV-25815937.tex#L3561-L3578) | verified | [Scope](claims-expanded.md?plain=1#L25) · [First root proof](../UV/ContinueNetworkDirectional.lean) |
| 4.2 | 27 | [prop:physical-uv-retained-minors](../paper/UV-25815937.tex#L3790-L3818) | verified | [Scope](claims-expanded.md?plain=1#L26) · [First root proof](../UV/ContinueRetainedGaussianSchur.lean) |
| 4.3 | 28 | [prop:uv-network-phase](../paper/UV-25815937.tex#L3958-L3974) | verified | [Scope](claims-expanded.md?plain=1#L27) · [First root proof](../UV/ResumeConvergenceNetwork.lean) |
| 5.1 | 30 | [thm:uvpeC-curvature](../paper/UV-25815937.tex#L4224-L4235) | verified | [Scope](claims-expanded.md?plain=1#L28) · [First root proof](../UV/FurtherCurvatureShell.lean) |
| 5.2 | 31 | [cor:uvpeC-coupling](../paper/UV-25815937.tex#L4353-L4361) | verified | [Scope](claims-expanded.md?plain=1#L29) · [First root proof](../UV/RevisionCurvaturePartition.lean) |
| 5.3 | 32 | [prop:uvpeC-root](../paper/UV-25815937.tex#L4443-L4456) | verified | [Scope](claims-expanded.md?plain=1#L30) · [First root proof](../UV/RootMagneticResponse.lean) |
| 5.4 | 33 | [prop:geometry-marked-root-sewing](../paper/UV-25815937.tex#L4713-L4725) | verified | [Scope](claims-expanded.md?plain=1#L31) · [First root proof](../UV/MarkedRootVacuum.lean) |
| 6.1 | 35 | [thm:uvpeW-sewing](../paper/UV-25815937.tex#L4880-L4893) | verified | [Scope](claims-expanded.md?plain=1#L32) · [First root proof](../UV/ContinueWilsonVisitContact.lean) |
| 6.2 | 36 | [cor:uvpeW-sharp-depth](../paper/UV-25815937.tex#L5005-L5015) | verified | [Scope](claims-expanded.md?plain=1#L33) · [First root proof](../UV/ContinueWilsonVisitTorus.lean) |
| 6.3 | 37 | [prop:uvpeW-finite-coupling](../paper/UV-25815937.tex#L5175-L5181) | verified | [Scope](claims-expanded.md?plain=1#L34) · [First root proof](../UV/ContinueWilsonVisitSource.lean) |
| 6.4 | 37 | [thm:g5W-electromagnetic-orders](../paper/UV-25815937.tex#L5265-L5278) | verified | [Scope](claims-expanded.md?plain=1#L35) · [First root proof](../UV/ContinueWilsonFreeSymbol.lean) |
| 6.5 | 39 | [cor:g5W-smooth](../paper/UV-25815937.tex#L5438-L5446) | verified | [Scope](claims-expanded.md?plain=1#L36) · [First root proof](../UV/WilsonChargePhase.lean) |
| 6.6 | 39 | [prop:s6Wilson-soft](../paper/UV-25815937.tex#L5503-L5520) | verified | [Scope](claims-expanded.md?plain=1#L37) · [First root proof](../UV/WilsonSoftClosure.lean) |
| 7.1 | 41 | [thm:g5-curv-induced](../paper/UV-25815937.tex#L5761-L5776) | verified | [Scope](claims-expanded.md?plain=1#L38) · [First root proof](../UV/WilsonSmoothMeasure.lean) |
| 7.2 | 42 | [thm:g5M-Dirac](../paper/UV-25815937.tex#L5900-L5910) | verified | [Scope](claims-expanded.md?plain=1#L39) · [First root proof](../UV/ChargedDirichletElimination.lean) |
| 7.3 | 44 | [cor:g5R-induced-Dirac](../paper/UV-25815937.tex#L6203-L6214) | verified | [Scope](claims-expanded.md?plain=1#L40) · [First root proof](../UV/CompletionDiracArrowParentSymmetry.lean) |
| 7.4 | 47 | [prop:g5N-fibre](../paper/UV-25815937.tex#L6556-L6570) | verified | [Scope](claims-expanded.md?plain=1#L41) · [First root proof](../UV/ChargedBridgeEigenmode.lean) |
| 7.5 | 51 | [thm:uv-normal-word](../paper/UV-25815937.tex#L7159-L7188) | verified | [Scope](claims-expanded.md?plain=1#L42) · [First root proof](../UV/NormalWordDyadic.lean) |
| 7.6 | 52 | [cor:rough-curvature-uv](../paper/UV-25815937.tex#L7297-L7323) | verified | [Revised hypotheses](corrections.md) · [`UV.RoughCurvatureAE.bare_curvature_actual_diverges`](../UV/RoughCurvatureCorrected.lean), [`UV.RoughCurvatureAE.rough_curvature_corrected`](../UV/RoughCurvatureCorrected.lean), [`UV.RoughCurvatureAE.zero_mean_one_insertion`](../UV/RoughCurvatureCorrected.lean) |
| 7.7 | 54 | [prop:quartic-holonomy-uv](../paper/UV-25815937.tex#L7616-L7628) | verified | [Scope](claims-expanded.md?plain=1#L44) · [First root proof](../UV/ContinueNormalHolonomyTheta.lean) |
| 7.8 | 55 | [prop:horizontal-magnetic-word-uv](../paper/UV-25815937.tex#L7748-L7763) | verified | [Scope](claims-expanded.md?plain=1#L45) · [First root proof](../UV/ContinueNormalHolonomyMagnetic.lean) |
| 7.9 | 57 | [cor:g5R-fluctuating-induced](../paper/UV-25815937.tex#L8021-L8033) | verified | [Scope](claims-expanded.md?plain=1#L46) · [First root proof](../UV/CompletionWeightedRadialCurvatureAC.lean) |
| 7.10 | 59 | [prop:g5F-contacts](../paper/UV-25815937.tex#L8341-L8350) | verified | [Scope](claims-expanded.md?plain=1#L47) · [First root proof](../UV/ContinueOmegaResultContact.lean) |
| 7.11 | 61 | [thm:s6-heatlink-uv](../paper/UV-25815937.tex#L8641-L8650) | verified | [Scope](claims-expanded.md?plain=1#L48) · [First root proof](../UV/HeatLinkSpinTransform.lean) |
| 7.12 | 62 | [prop:s6-heatlink-soft](../paper/UV-25815937.tex#L8809-L8826) | verified | [Scope](claims-expanded.md?plain=1#L49) · [First root proof](../UV/HeatLinkSoftNovAnchor.lean) |
| 7.13 | 63 | [cor:geom-uv-commonsink](../paper/UV-25815937.tex#L8916-L8931) | verified | [Scope](claims-expanded.md?plain=1#L50) · [First root proof](../UV/HeatLinkSoftNovOpen.lean) |
| 7.14 | 64 | [prop:softward-torus-uv](../paper/UV-25815937.tex#L9016-L9036) | verified | [Scope](claims-expanded.md?plain=1#L51) · [First root proof](../UV/SoftTorusCellCount.lean) |
| 7.15 | 64 | [thm:softward-real-charge-uv](../paper/UV-25815937.tex#L9123-L9143) | verified | [Scope](claims-expanded.md?plain=1#L52) · [First root proof](../UV/ZeroMeanSusceptibility.lean) |
| 7.16 | 65 | [thm:softward-allmass-uv](../paper/UV-25815937.tex#L9223-L9230) | verified | [Scope](claims-expanded.md?plain=1#L53) · [First root proof](../UV/ZeroMeanSusceptibility.lean) |
| 7.17 | 67 | [prop:closure-heat-maxwell-sign-uv](../paper/UV-25815937.tex#L9498-L9504) | verified | [Scope](claims-expanded.md?plain=1#L54) · [First root proof](../UV/ContinueHeatMaxwellSignJet.lean) |
| 7.18 | 68 | [cor:geo-free-slope-uv](../paper/UV-25815937.tex#L9670-L9684) | verified | [Scope](claims-expanded.md?plain=1#L55) · [First root proof](../UV/ManuscriptReviewNovFreeSlope.lean) |
| 7.19 | 69 | [cor:s6-depth](../paper/UV-25815937.tex#L9815-L9826) | verified | [Scope](claims-expanded.md?plain=1#L56) · [First root proof](../UV/HeatLinkVacuumProduct.lean) |
| 7.20 | 70 | [prop:dualrev-uvheat-depth](../paper/UV-25815937.tex#L9932-L9954) | verified | [Scope](claims-expanded.md?plain=1#L57) · [First root proof](../UV/HeatLinkDeterminantProfile.lean) |
| 7.21 | 71 | [thm:dualrev-uvheat-real](../paper/UV-25815937.tex#L10035-L10058) | verified | [Scope](claims-expanded.md?plain=1#L58) · [First root proof](../UV/HeatLinkLiftPair.lean) |
| 7.22 | 71 | [prop:uvheat-critical-charge](../paper/UV-25815937.tex#L10167-L10179) | verified | [Scope](claims-expanded.md?plain=1#L59) · [First root proof](../UV/HeatLinkPeriodizedLift.lean) |
| 7.23 | 73 | [cor:uv-geom-charge-origin](../paper/UV-25815937.tex#L10354-L10370) | verified | [Scope](claims-expanded.md?plain=1#L60) · [First root proof](../UV/ChordFinishDisplays.lean) |
| 7.24 | 75 | [prop:phys-uv-relative-chord](../paper/UV-25815937.tex#L10693-L10702) | verified | [Scope](claims-expanded.md?plain=1#L61) · [First root proof](../UV/RelativeChordEndpoint.lean) |
| 7.25 | 78 | [prop:spec-uv-soft-variance](../paper/UV-25815937.tex#L11040-L11056) | verified | [Scope](claims-expanded.md?plain=1#L62) · [First root proof](../UV/ContinueRelativeVarianceMarked.lean) |
| 7.26 | 79 | [prop:uv-relative-spectrum](../paper/UV-25815937.tex#L11241-L11255) | verified | [Scope](claims-expanded.md?plain=1#L63) · [First root proof](../UV/ContinueRelativeSpectralMoment.lean) |
| 7.27 | 80 | [prop:closing-uv-positive-boundary](../paper/UV-25815937.tex#L11388-L11415) | verified | [Scope](claims-expanded.md?plain=1#L64) · [First root proof](../UV/ContinueClosingPositiveSpectral.lean) |
| 7.28 | 82 | [prop:final-uv-charge-rigidity](../paper/UV-25815937.tex#L11650-L11666) | verified | [Scope](claims-expanded.md?plain=1#L65) · [First root proof](../UV/ContinuationChargeRigidity.lean) |
| 7.29 | 82 | [prop:final-uv-gauss-frequency](../paper/UV-25815937.tex#L11742-L11755) | verified | [Scope](claims-expanded.md?plain=1#L66) · [First root proof](../UV/RevisionGaussExchange.lean) |
| 7.30 | 83 | [prop:ct-uv-temporal-residue](../paper/UV-25815937.tex#L11859-L11880) | verified | [Scope](claims-expanded.md?plain=1#L67) · [First root proof](../UV/ContinuationChargeResidue.lean) |
| 7.31 | 84 | [prop:final-uv-frequency-trees](../paper/UV-25815937.tex#L12010-L12023) | verified | [Scope](claims-expanded.md?plain=1#L68) · [First root proof](../UV/ExtendTemporalFrequency.lean) |
| 7.32 | 86 | [prop:phys-uv-pole-pencil](../paper/UV-25815937.tex#L12233-L12250) | verified | [Scope](claims-expanded.md?plain=1#L69) · [First root proof](../UV/RevisionSourcePole.lean) |
| 8.1 | 92 | [prop:free-source-normalization](../paper/UV-25815937.tex#L13135-L13180) | verified | [Scope](claims-expanded.md?plain=1#L70) · [First root proof](../UV/SourceCovariance.lean) |
| 8.2 | 92 | [prop:pure-redefinition-cancellation](../paper/UV-25815937.tex#L13213-L13226) | verified | [Scope](claims-expanded.md?plain=1#L71) · [First root proof](../UV/FieldRedefinition.lean) |
| 8.3 | 94 | [prop:update-commuting-transfer](../paper/UV-25815937.tex#L13457-L13469) | verified | [Scope](claims-expanded.md?plain=1#L72) · [First root proof](../UV/RevisionSourceTransfer.lean) |
| 8.4 | 94 | [prop:update-depth-source-law](../paper/UV-25815937.tex#L13490-L13511) | verified | [Scope](claims-expanded.md?plain=1#L73) · [First root proof](../UV/RevisionSourceMixture.lean) |
| 8.5 | 95 | [prop:carrier-reality-adjoint](../paper/UV-25815937.tex#L13631-L13645) | verified | [Scope](claims-expanded.md?plain=1#L74) · [First root proof](../UV/CarrierStructure.lean) |
| 8.6 | 96 | [prop:source-exchange](../paper/UV-25815937.tex#L13896-L13913) | verified | [Scope](claims-expanded.md?plain=1#L75) · [First root proof](../UV/BRST.lean) |
| 8.7 | 97 | [prop:character-majorants](../paper/UV-25815937.tex#L14020-L14044) | verified | [Scope](claims-expanded.md?plain=1#L76) · [First root proof](../UV/CarrierStructure.lean) |
| 9.1 | 98 | [thm:global-uv](../paper/UV-25815937.tex#L14211-L14229) | verified | [Scope](claims-expanded.md?plain=1#L77) · [First root proof](../UV/GlobalAssembly.lean) |
| 9.4 | 100 | [cor:damped-basis](../paper/UV-25815937.tex#L14419-L14434) | verified | [Scope](claims-expanded.md?plain=1#L78) · [First root proof](../UV/GlobalAssembly.lean) |
| 9.5 | 100 | [thm:optimized-selected-lines](../paper/UV-25815937.tex#L14507-L14557) | verified | [Scope](claims-expanded.md?plain=1#L79) · [First root proof](../UV/GlobalConvergence.lean) |
| 9.6 | 101 | [cor:optimized-selected-tail](../paper/UV-25815937.tex#L14607-L14627) | verified | [Scope](claims-expanded.md?plain=1#L80) · [First root proof](../UV/SelectedTail.lean) |
| 9.7 | 101 | [prop:two-loop-complex-certificate](../paper/UV-25815937.tex#L14704-L14753) | verified | [Scope](claims-expanded.md?plain=1#L81) · [First root proof](../UV/TwoLoopCertificate.lean) |
| 9.8 | 102 | [thm:update-joint-heat](../paper/UV-25815937.tex#L14821-L14874) | verified | [Scope](claims-expanded.md?plain=1#L82) · [First root proof](../UV/RevisionJointHeat.lean) |
| 9.9 | 103 | [prop:update-joint-inverse-lapse](../paper/UV-25815937.tex#L14939-L14963) | verified | [Scope](claims-expanded.md?plain=1#L83) · [First root proof](../UV/RevisionJointHeatMoments.lean) |
| 9.10 | 103 | [prop:update-selector-moments](../paper/UV-25815937.tex#L15042-L15061) | verified | [Scope](claims-expanded.md?plain=1#L84) · [First root proof](../UV/RevisionJointHeatSelector.lean) |
| 9.11 | 104 | [prop:update-selector-tail](../paper/UV-25815937.tex#L15085-L15111) | verified | [Scope](claims-expanded.md?plain=1#L85) · [First root proof](../UV/RevisionJointHeatRigidity.lean) |
| 9.12 | 104 | [prop:residual-coercivity](../paper/UV-25815937.tex#L15162-L15205) | verified | [Scope](claims-expanded.md?plain=1#L86) · [First root proof](../UV/ResidualCoercivity.lean) |
| 9.13 | 105 | [def:sector-envelope](../paper/UV-25815937.tex#L15331-L15355) | definition | [Scope](claims-expanded.md?plain=1#L87) |
| 9.14 | 106 | [thm:forest](../paper/UV-25815937.tex#L15409-L15426) | verified | [Scope](claims-expanded.md?plain=1#L88) · [First root proof](../UV/FiniteOrders.lean) |
| 9.15 | 106 | [cor:all-orders](../paper/UV-25815937.tex#L15487-L15509) | verified | [Scope](claims-expanded.md?plain=1#L89) · [First root proof](../UV/ContinuationGraph.lean) |
| 10.1 | 111 | [thm:ST](../paper/UV-25815937.tex#L16227-L16248) | verified | [Scope](claims-expanded.md?plain=1#L90) · [First root proof](../UV/BRST.lean) |
| 11.1 | 112 | [prop:meromorphic-counterexample](../paper/UV-25815937.tex#L16529-L16539) | verified | [Scope](claims-expanded.md?plain=1#L91) · [First root proof](../UV/KernelCounterexample.lean) |
| 11.2 | 113 | [thm:holomorphy](../paper/UV-25815937.tex#L16586-L16602) | verified | [Scope](claims-expanded.md?plain=1#L92) · [First root proof](../UV/Holomorphy.lean) |
| 11.3 | 113 | [cor:complex-derivative-budget](../paper/UV-25815937.tex#L16615-L16631) | verified | [Scope](claims-expanded.md?plain=1#L93) · [First root proof](../UV/PolydiscBudget.lean) |
| 11.4 | 113 | [lem:massive-neighbourhood](../paper/UV-25815937.tex#L16640-L16661) | verified | [Scope](claims-expanded.md?plain=1#L94) · [First root proof](../UV/MassiveNeighbourhood.lean) |
| 11.5 | 114 | [prop:OS-counterexample](../paper/UV-25815937.tex#L16793-L16802) | verified | [Scope](claims-expanded.md?plain=1#L95) · [First root proof](../UV/SmoothReflection.lean) |
| 11.6 | 115 | [ass:OS-completion](../paper/UV-25815937.tex#L16900-L16925) | assumption | [Scope](claims-expanded.md?plain=1#L96) |
| 11.7 | 115 | [prop:update-joint-OS](../paper/UV-25815937.tex#L16980-L16987) | verified | [Scope](claims-expanded.md?plain=1#L97) · [First root proof](../UV/StablePoisson.lean) |
| 11.8 | 115 | [prop:update-boundary-quartic-OS](../paper/UV-25815937.tex#L17012-L17026) | verified | [Scope](claims-expanded.md?plain=1#L98) · [First root proof](../UV/RevisionOSGibbs.lean) |
| 11.9 | 116 | [prop:polish-wick-OS](../paper/UV-25815937.tex#L17071-L17086) | verified | [Scope](claims-expanded.md?plain=1#L99) · [First root proof](../UV/RevisionOSWick.lean) |
| 11.10 | 116 | [prop:update-spectral-budget](../paper/UV-25815937.tex#L17161-L17175) | verified | [Scope](claims-expanded.md?plain=1#L100) · [First root proof](../UV/RevisionSpectrumBudget.lean) |
| 11.11 | 117 | [prop:update-cross-classification](../paper/UV-25815937.tex#L17203-L17233) | verified | [Scope](claims-expanded.md?plain=1#L101) · [First root proof](../UV/RevisionSpectrumCross.lean) |
| 11.12 | 117 | [cor:update-completed-bubble](../paper/UV-25815937.tex#L17286-L17296) | verified | [Scope](claims-expanded.md?plain=1#L102) · [First root proof](../UV/RevisionSpectrumBudget.lean) |
| 11.13 | 118 | [prop:update-positive-bulk-spectrum](../paper/UV-25815937.tex#L17361-L17389) | verified | [Scope](claims-expanded.md?plain=1#L103) · [First root proof](../UV/RevisionSpectrumBulk.lean) |
| 11.14 | 120 | [prop:positive-residue-matrix](../paper/UV-25815937.tex#L17721-L17741) | verified | [Scope](claims-expanded.md?plain=1#L104) · [First root proof](../UV/PhysicalResidue.lean) |
| 11.15 | 120 | [prop:update-GT-ordering-transfer](../paper/UV-25815937.tex#L17854-L17871) | verified | [Scope](claims-expanded.md?plain=1#L105) · [First root proof](../UV/RevisionSourceOrdering.lean) |
| 11.16 | 123 | [ass:cut-matching](../paper/UV-25815937.tex#L18303-L18311) | assumption | [Scope](claims-expanded.md?plain=1#L106) |
| 11.17 | 124 | [prop:physical-inclusive-opening-uv](../paper/UV-25815937.tex#L18482-L18496) | verified | [Scope](claims-expanded.md?plain=1#L107) · [First root proof](../UV/RevisionOpeningSpectrum.lean) |
| 11.18 | 126 | [prop:closure-native-uv](../paper/UV-25815937.tex#L18742-L18757) | verified | [Scope](claims-expanded.md?plain=1#L108) · [First root proof](../UV/ContinueTemporalPolarization.lean) |
| 11.19 | 127 | [prop:closure-native-perimeter-uv](../paper/UV-25815937.tex#L18840-L18855) | verified | [Scope](claims-expanded.md?plain=1#L109) · [First root proof](../UV/ContinueThinCurrent.lean) |
| 11.20 | 128 | [prop:spex-photon-uv](../paper/UV-25815937.tex#L18951-L18965) | verified | [Scope](claims-expanded.md?plain=1#L110) · [First root proof](../UV/RevisionSpectrumRigidity.lean) · revised notation · [`UV.RevisionSpectrum.sampled_photon_spectral_rigidity`](../UV/RevisionSpectrumRigidity.lean), [`UV.SectorPlane.Plane.transfer_gap_calibration`](../UV/EditionCarrier.lean) |
| 11.21 | 128 | [cor:spex-magnetic-uv](../paper/UV-25815937.tex#L19041-L19048) | verified | [Scope](claims-expanded.md?plain=1#L111) · [First root proof](../UV/RevisionMagneticReadoutTest.lean) |
| 11.22 | 129 | [thm:bulk-magnetic-uv](../paper/UV-25815937.tex#L19102-L19119) | verified | [Scope](claims-expanded.md?plain=1#L112) · [First root proof](../UV/ZeroMagneticObstruction.lean) · revised notation · [`UV.MagneticObstruction.three_frequencies`](../UV/ZeroMagneticObstruction.lean), [`UV.SectorPlane.Plane.transfer_gap_calibration`](../UV/EditionCarrier.lean) |
| 11.23 | 131 | [prop:spex-polarization-uv](../paper/UV-25815937.tex#L19375-L19381) | verified | [Scope](claims-expanded.md?plain=1#L113) · [First root proof](../UV/ResumeCarrierPolarization.lean) |
| 11.24 | 132 | [prop:sp-uv-mobile-transfer](../paper/UV-25815937.tex#L19489-L19510) | verified | [Scope](claims-expanded.md?plain=1#L114) · [First root proof](../UV/ZeroPhotonTransfer.lean) |
| 11.25 | 133 | [prop:closure-uv-radial-light](../paper/UV-25815937.tex#L19626-L19650) | verified | [Scope](claims-expanded.md?plain=1#L115) · [First root proof](../UV/ContinueRadialPhotonConcentration.lean) · revised notation · [`UV.RadialLight.unit_speed_radial_light`](../UV/OpticalEndpointLightResult.lean) |
| 11.26 | 134 | [prop:pairferm-uv](../paper/UV-25815937.tex#L19784-L19808) | verified | [Scope](claims-expanded.md?plain=1#L116) · [First root proof](../UV/ThermalPairPhotonWeight.lean) |
| 11.27 | 135 | [cor:pairferm-cusp-uv](../paper/UV-25815937.tex#L19940-L19952) | verified | [Scope](claims-expanded.md?plain=1#L117) · [First root proof](../UV/ThermalFockTrace.lean) |
| 11.28 | 136 | [prop:cl-gauss-charge-uv](../paper/UV-25815937.tex#L20116-L20127) | verified | [Scope](claims-expanded.md?plain=1#L118) · [First root proof](../UV/NeutralTipHopMass.lean) |
| 11.29 | 137 | [prop:physical-neutral-tip-uv](../paper/UV-25815937.tex#L20228-L20239) | verified | [Scope](claims-expanded.md?plain=1#L119) · [First root proof](../UV/NeutralTipCoulombModes.lean) |
| 11.30 | 139 | [prop:seam-uv-tip-log](../paper/UV-25815937.tex#L20441-L20462) | verified | [Scope](claims-expanded.md?plain=1#L120) · [First root proof](../UV/NeutralTipChargeTail.lean) |
| 11.31 | 139 | [prop:seam-closed-uv](../paper/UV-25815937.tex#L20533-L20541) | verified | [Scope](claims-expanded.md?plain=1#L121) · [First root proof](../UV/ClosedReturnRadialObstruction.lean) |
| 11.32 | 141 | [prop:seam-selection-uv](../paper/UV-25815937.tex#L20845-L20856) | verified | [Scope](claims-expanded.md?plain=1#L122) · [First root proof](../UV/ContinueSeamAngularMetric.lean) |
| 11.33 | 143 | [prop:seam-uv-resummed](../paper/UV-25815937.tex#L21015-L21028) | verified | [Scope](claims-expanded.md?plain=1#L123) · [First root proof](../UV/SeamResummedCurrent.lean) |
| 11.34 | 143 | [prop:physical-moving-ordered-uv](../paper/UV-25815937.tex#L21112-L21122) | verified | [Scope](claims-expanded.md?plain=1#L124) · [First root proof](../UV/MovingDepthCost.lean) |
| 11.35 | 144 | [prop:seam-moving-frequencies-uv](../paper/UV-25815937.tex#L21232-L21248) | verified | [Scope](claims-expanded.md?plain=1#L125) · [First root proof](../UV/MovingSeamTrace.lean) |
| 11.36 | 145 | [thm:seam-moving-allg-uv](../paper/UV-25815937.tex#L21376-L21387) | verified | [Scope](claims-expanded.md?plain=1#L126) · [First root proof](../UV/OpticalEndpointArbitraryBoundary.lean) |
| 11.37 | 146 | [cor:seam-moving-bfv-uv](../paper/UV-25815937.tex#L21523-L21536) | verified | [Scope](claims-expanded.md?plain=1#L127) · [First root proof](../UV/MovingAngularNovEndpoints.lean) |
| 11.38 | 147 | [prop:seam-moving-shifts-uv](../paper/UV-25815937.tex#L21628-L21638) | verified | [Scope](claims-expanded.md?plain=1#L128) · [First root proof](../UV/MovingAngularNovWord.lean) |
| 11.39 | 148 | [prop:seam-switched-pair-uv](../paper/UV-25815937.tex#L21728-L21737) | verified | [Scope](claims-expanded.md?plain=1#L129) · [First root proof](../UV/SwitchedReturnCovariance.lean) |
| 11.40 | 149 | [prop:seam-uv-two-pair](../paper/UV-25815937.tex#L21892-L21901) | verified | [Scope](claims-expanded.md?plain=1#L130) · [First root proof](../UV/SwitchedExchangeWindow.lean) |
| 11.41 | 151 | [prop:optical-neutral-uv](../paper/UV-25815937.tex#L22163-L22177) | verified | [Scope](claims-expanded.md?plain=1#L131) · [First root proof](../UV/OpticalEndpointInteriorContinuation.lean) |
| 11.42 | 152 | [thm:optical-moving-dressed-uv](../paper/UV-25815937.tex#L22334-L22351) | verified | [Scope](claims-expanded.md?plain=1#L132) · [First root proof](../UV/OpticalEndpointFormHardy.lean) |
| 11.43 | 154 | [thm:seam-calibrated-joint-uv](../paper/UV-25815937.tex#L22497-L22519) | verified | [Scope](claims-expanded.md?plain=1#L133) · [First root proof](../UV/OpticalEndpointEnergy.lean) |
| 11.44 | 155 | [cor:seam-optical-shifts-uv](../paper/UV-25815937.tex#L22647-L22661) | verified | [Scope](claims-expanded.md?plain=1#L134) · [First root proof](../UV/OpticalEndpointCircleNoise.lean) |
| 11.45 | 156 | [prop:constitutive-source-uv](../paper/UV-25815937.tex#L22856-L22872) | verified | [Scope](claims-expanded.md?plain=1#L135) · [First root proof](../UV/ContinueConstitutiveVolume.lean) |
| 11.46 | 157 | [prop:constitutive-gauss-uv](../paper/UV-25815937.tex#L22948-L22962) | verified | [Scope](claims-expanded.md?plain=1#L136) · [First root proof](../UV/MovingGaussPhysicalGauge.lean) |
| 11.47 | 158 | [prop:omega-chiral-uv](../paper/UV-25815937.tex#L23096-L23112) | verified | [Scope](claims-expanded.md?plain=1#L137) · [First root proof](../UV/ContinueOmegaResultChiral.lean) |
| 11.48 | 159 | [thm:omega-quotient-uv](../paper/UV-25815937.tex#L23191-L23207) | verified | [Scope](claims-expanded.md?plain=1#L138) · [First root proof](../UV/ContinueOmegaResultConnected.lean) |
| 11.49 | 159 | [cor:constitutive-holonomy-uv](../paper/UV-25815937.tex#L23289-L23299) | verified | [Scope](claims-expanded.md?plain=1#L139) · [First root proof](../UV/ContinueOmegaResultHolonomy.lean) |
| 11.50 | 160 | [prop:constitutive-magnetic-uv](../paper/UV-25815937.tex#L23377-L23394) | verified | [Scope](claims-expanded.md?plain=1#L140) · [First root proof](../UV/OpticalEndpointBundleResidual.lean) |
| 11.51 | 161 | [thm:omega-singlet-uv](../paper/UV-25815937.tex#L23537-L23547) | verified | [Scope](claims-expanded.md?plain=1#L141) · [First root proof](../UV/OpticalEndpointSingletAction.lean) |
| 11.52 | 162 | [cor:constitutive-bulk-uv](../paper/UV-25815937.tex#L23663-L23672) | verified | [Scope](claims-expanded.md?plain=1#L142) · [First root proof](../UV/OpticalBulkSine.lean) |
| 11.53 | 163 | [prop:omega-continuum-uv](../paper/UV-25815937.tex#L23742-L23756) | verified | [Scope](claims-expanded.md?plain=1#L143) · [First root proof](../UV/OpticalEndpointInfiniteConservation.lean) |
| 11.54 | 164 | [prop:upgrade-common-volume-uv](../paper/UV-25815937.tex#L23883-L23898) | verified | [Scope](claims-expanded.md?plain=1#L144) · [First root proof](../UV/OpticalPairVolume.lean) |
| 11.55 | 166 | [prop:omega-current-cone-uv](../paper/UV-25815937.tex#L24222-L24240) | verified | [Scope](claims-expanded.md?plain=1#L145) · [First root proof](../UV/OpticalCurrentCone.lean) |
| 11.56 | 168 | [prop:omega-locality-uv](../paper/UV-25815937.tex#L24395-L24405) | verified | [Scope](claims-expanded.md?plain=1#L146) · [First root proof](../UV/ContinueSourceReviewLocality.lean) |
| 11.57 | 168 | [prop:carrier-flight-uv](../paper/UV-25815937.tex#L24511-L24524) | verified | [Scope](claims-expanded.md?plain=1#L147) · [First root proof](../UV/RelativisticFlightHeat.lean) |
| 11.58 | 169 | [prop:carrier-blocked-uv](../paper/UV-25815937.tex#L24631-L24644) | verified | [Scope](claims-expanded.md?plain=1#L148) · [First root proof](../UV/RevisionPairThreshold.lean) |
| 11.59 | 170 | [thm:carrier-flight-dressed-uv](../paper/UV-25815937.tex#L24700-L24709) | verified | [Scope](claims-expanded.md?plain=1#L149) · [First root proof](../UV/RelativisticFlightCurrent.lean) |
| 11.60 | 172 | [prop:carrier-mass-visits-uv](../paper/UV-25815937.tex#L25008-L25021) | verified | [Scope](claims-expanded.md?plain=1#L150) · [First root proof](../UV/MassTowerGap.lean) |
| 11.61 | 174 | [prop:repair-dirac-uv](../paper/UV-25815937.tex#L25323-L25335) | verified | [Scope](claims-expanded.md?plain=1#L151) · [First root proof](../UV/ContinueRepairResultKinetic.lean) |
| 11.62 | 175 | [prop:repair-projector-uv](../paper/UV-25815937.tex#L25435-L25445) | verified | [Scope](claims-expanded.md?plain=1#L152) · [First root proof](../UV/ContinuationBoostSpectrum.lean) |
| 11.63 | 176 | [prop:repair-boost-tail-uv](../paper/UV-25815937.tex#L25508-L25518) | verified | [Scope](claims-expanded.md?plain=1#L153) · [First root proof](../UV/NextOpticalRadial.lean) |
| 11.64 | 177 | [prop:carrier-invariant-current-uv](../paper/UV-25815937.tex#L25637-L25655) | verified | [Scope](claims-expanded.md?plain=1#L154) · [First root proof](../UV/ContinueSourceReviewInvariantPair.lean) |
| 11.65 | 178 | [prop:carrier-sewn-uv](../paper/UV-25815937.tex#L25782-L25795) | verified | [Scope](claims-expanded.md?plain=1#L155) · [First root proof](../UV/ContinuationSewingDifference.lean) |
| 11.66 | 180 | [prop:carrier-portal-uv](../paper/UV-25815937.tex#L26024-L26031) | verified | [Scope](claims-expanded.md?plain=1#L156) · [First root proof](../UV/ContinueFiveBallPortal.lean) |
| 11.67 | 181 | [prop:repair-pair-curvature-uv](../paper/UV-25815937.tex#L26169-L26178) | verified | [Scope](claims-expanded.md?plain=1#L157) · [First root proof](../UV/ContinueCompressedModesPairCurrent.lean) |
| 11.68 | 181 | [prop:repair-pair-sewing-uv](../paper/UV-25815937.tex#L26252-L26267) | verified | [Scope](claims-expanded.md?plain=1#L158) · [First root proof](../UV/ContinueCompressedModesPairSewing.lean) |
| 11.69 | 182 | [prop:replacement-local-normal-uv](../paper/UV-25815937.tex#L26411-L26424) | verified | [Scope](claims-expanded.md?plain=1#L159) · [First root proof](../UV/LocalNormalSchur.lean) |
| 11.70 | 185 | [prop:replacement-conversion-cone-uv](../paper/UV-25815937.tex#L26743-L26755) | verified | [Scope](claims-expanded.md?plain=1#L160) · [First root proof](../UV/MagneticConversionGaussian.lean) |
| 11.71 | 186 | [prop:monomial-magnetic-speed-uv](../paper/UV-25815937.tex#L26895-L26906) | verified | [Scope](claims-expanded.md?plain=1#L161) · [First root proof](../UV/ContinueFiveBallMagneticSpeed.lean) |
| 11.72 | 187 | [prop:carrier-mass-uv](../paper/UV-25815937.tex#L27080-L27089) | verified | [Scope](claims-expanded.md?plain=1#L162) · [First root proof](../UV/InvariantMassPreparation.lean) |
| 11.73 | 188 | [prop:carrier-reflect-uv](../paper/UV-25815937.tex#L27186-L27193) | verified | [Scope](claims-expanded.md?plain=1#L163) · [First root proof](../UV/ContinueOSReflectionHistories.lean) |
| 11.74 | 189 | [prop:carrier-bridge-uv](../paper/UV-25815937.tex#L27291-L27301) | verified | [Scope](claims-expanded.md?plain=1#L164) · [First root proof](../UV/NextNativeBridgeFourier.lean) |
| 11.75 | 190 | [prop:carrier-holonomy-uv](../paper/UV-25815937.tex#L27413-L27420) | verified | [Scope](claims-expanded.md?plain=1#L165) · [First root proof](../UV/ExtendNativeHolonomyHeat.lean) |
| 11.76 | 192 | [prop:nativefull-shell-mark-uv](../paper/UV-25815937.tex#L27708-L27724) | verified | [Scope](claims-expanded.md?plain=1#L166) · [First root proof](../UV/ContinueShellReturnMarks.lean) |
| 11.77 | 193 | [prop:monomial-charged-winding-uv](../paper/UV-25815937.tex#L27950-L27958) | verified | [Scope](claims-expanded.md?plain=1#L167) · [First root proof](../UV/ExtendNativeHolonomyHeat.lean) |
| 11.78 | 195 | [prop:nativefull-compressed-all-uv](../paper/UV-25815937.tex#L28180-L28197) | verified | [Scope](claims-expanded.md?plain=1#L168) · [First root proof](../UV/ContinueNormalCoverPath.lean) |
| 11.79 | 196 | [cor:nativefull-open-uv](../paper/UV-25815937.tex#L28294-L28301) | verified | [Scope](claims-expanded.md?plain=1#L169) · [First root proof](../UV/ContinueNormalOpenDirac.lean) |
| 11.80 | 196 | [prop:nativefull-alllegs-uv](../paper/UV-25815937.tex#L28386-L28396) | verified | [Scope](claims-expanded.md?plain=1#L170) · [First root proof](../UV/ContinueNormalAllLegsSpin.lean) |
| 11.81 | 198 | [prop:covhop-photon-uv](../paper/UV-25815937.tex#L28560-L28573) | verified | [Scope](claims-expanded.md?plain=1#L171) · [First root proof](../UV/ContinueWilsonLinkMarks.lean) |
| 11.82 | 198 | [prop:upgrade-charged-poles-uv](../paper/UV-25815937.tex#L28672-L28678) | verified | [Scope](claims-expanded.md?plain=1#L172) · [First root proof](../UV/ContinueWilsonShellLaw.lean) · revised notation · [`UV.SectorPlane.Plane.charged_rest_vectorial_weights`](../UV/ContinueWilsonChargedRim.lean) |
| 11.83 | 200 | [prop:ward-normal-graphs-uv](../paper/UV-25815937.tex#L28940-L28948) | verified | [Scope](claims-expanded.md?plain=1#L173) · [First root proof](../UV/PairPlaneGaussian.lean) |
| 11.84 | 206 | [prop:parity-optical-log-uv](../paper/UV-25815937.tex#L29737-L29750) | verified | [Scope](claims-expanded.md?plain=1#L174) · [First root proof](../UV/ContinueFiveBallOpticalHeat.lean) |
| 11.85 | 309 | [prop:nativefull-sewn-flags-uv](../paper/UV-25815937.tex#L43702-L43711) | verified | [Scope](claims-expanded.md?plain=1#L175) · [First root proof](../UV/ContinueSewnFlagEndpoint.lean) |
| 11.86 | 310 | [prop:monomial-prefix-uv](../paper/UV-25815937.tex#L43872-L43883) | verified | [Scope](claims-expanded.md?plain=1#L176) · [First root proof](../UV/RevisionPrefixTrace.lean) |
| 11.87 | 311 | [prop:monomial-ergodic-sewing-uv](../paper/UV-25815937.tex#L44012-L44024) | verified | [Scope](claims-expanded.md?plain=1#L177) · [First root proof](../UV/ErgodicPhotonSewing.lean) |
| 11.88 | 311 | [prop:monomial-marked-sewing-uv](../paper/UV-25815937.tex#L44106-L44119) | verified | [Scope](claims-expanded.md?plain=1#L178) · [First root proof](../UV/MarkedPhotonMonomial.lean) |
| 11.89 | 313 | [prop:closing-uv-ordered-Maxwell](../paper/UV-25815937.tex#L44241-L44253) | verified | [Scope](claims-expanded.md?plain=1#L179) · [First root proof](../UV/ContinueOrderedCurrentOnsite.lean) |
| 11.90 | 314 | [prop:native-relative-density-uv](../paper/UV-25815937.tex#L44404-L44413) | verified | [Scope](claims-expanded.md?plain=1#L180) · [First root proof](../UV/ContinueTwoBandResolvent.lean) · revised notation · [`UV.SectorPlane.RelativeOrbit.native_relative`](../UV/RelativeOrbitConclusion.lean) |
| 11.91 | 315 | [prop:physical-joint-hopping-uv](../paper/UV-25815937.tex#L44612-L44624) | verified | [Scope](claims-expanded.md?plain=1#L181) · [First root proof](../UV/ContinueTwoBandSpectralDifferences.lean) |
| 11.92 | 316 | [cor:physical-joint-open-uv](../paper/UV-25815937.tex#L44745-L44755) | verified | [Scope](claims-expanded.md?plain=1#L182) · [First root proof](../UV/ContinueTwoBandSpectralPulse.lean) |
| 11.93 | 317 | [cor:physical-electric-common-depth-uv](../paper/UV-25815937.tex#L44844-L44851) | verified | [Scope](claims-expanded.md?plain=1#L183) · [First root proof](../UV/ContinueOrderedTorusSwitch.lean) |
| 11.94 | 317 | [thm:ct-uv-gauged-graphs](../paper/UV-25815937.tex#L44922-L44944) | verified | [Scope](claims-expanded.md?plain=1#L184) · [First root proof](../UV/ContinueTwoBandGradedWilson.lean) |
| 11.95 | 319 | [prop:ct-uv-rooted-soft](../paper/UV-25815937.tex#L45081-L45092) | verified | [Scope](claims-expanded.md?plain=1#L185) · [First root proof](../UV/ContinueOrderedCurrentRootCurvature.lean) |
| 11.96 | 320 | [thm:seam-uv-open](../paper/UV-25815937.tex#L45252-L45262) | verified | [Scope](claims-expanded.md?plain=1#L186) · [First root proof](../UV/CTPhotonMixed.lean) |
| 11.97 | 321 | [cor:seam-uv-open-boxlimit](../paper/UV-25815937.tex#L45393-L45406) | verified | [Scope](claims-expanded.md?plain=1#L187) · [First root proof](../UV/ZeroBoxWinding.lean) |
| 11.98 | 322 | [prop:reference-test-uv](../paper/UV-25815937.tex#L45493-L45506) | verified | [Scope](claims-expanded.md?plain=1#L188) · [First root proof](../UV/ContinueSourceReviewReference.lean) |
| 11.99 | 323 | [cor:reference-spin-uv](../paper/UV-25815937.tex#L45618-L45629) | verified | [Scope](claims-expanded.md?plain=1#L189) · [First root proof](../UV/CTReferenceSpin.lean) |
| 11.100 | 323 | [thm:closing-uv-positive-susceptibility](../paper/UV-25815937.tex#L45692-L45704) | verified | [Scope](claims-expanded.md?plain=1#L190) · [First root proof](../UV/ZeroMeanSusceptibility.lean) |
| 11.101 | 324 | [cor:closing-uv-pair-bulk](../paper/UV-25815937.tex#L45837-L45848) | verified | [Scope](claims-expanded.md?plain=1#L191) · [First root proof](../UV/PhotonBand.lean) |
| 11.102 | 326 | [prop:uv-rigid-spectral-atom](../paper/UV-25815937.tex#L46048-L46075) | verified | [Scope](claims-expanded.md?plain=1#L192) · [First root proof](../UV/ContinueRigidThreshold.lean) |
| 12.1 | 330 | [prop:entire-bubble-remainder](../paper/UV-25815937.tex#L46709-L46733) | verified | [Scope](claims-expanded.md?plain=1#L193) · [First root proof](../UV/GaussianRemainder.lean) |
| 12.2 | 330 | [cor:Gaussian-growth-obstruction](../paper/UV-25815937.tex#L46797-L46810) | verified | [Scope](claims-expanded.md?plain=1#L194) · [First root proof](../UV/GaussianGrowthCorollary.lean) |
| 12.3 | 331 | [prop:stable-bubble-nonanalytic](../paper/UV-25815937.tex#L46884-L46906) | verified | [Scope](claims-expanded.md?plain=1#L195) · [First root proof](../UV/StableNonanalytic.lean) |
| 12.5 | 333 | [prop:QED-general-obstruction](../paper/UV-25815937.tex#L47289-L47317) | verified | [Scope](claims-expanded.md?plain=1#L196) · [First root proof](../UV/GeneralQED.lean) |
| 12.6 | 334 | [prop:Ward-vertex-growth](../paper/UV-25815937.tex#L47515-L47537) | verified | [Scope](claims-expanded.md?plain=1#L197) · [First root proof](../UV/WardGrowth.lean) |
| 13.1 | 337 | [prop:OQED-moment-certificate](../paper/UV-25815937.tex#L48032-L48070) | verified | [Scope](claims-expanded.md?plain=1#L198) · [First root proof](../UV/Kernel.lean) |
| 13.2 | 338 | [prop:OQED-depth-stability](../paper/UV-25815937.tex#L48133-L48181) | verified | [Scope](claims-expanded.md?plain=1#L199) · [First root proof](../UV/AnalyticScalar.lean) |
| 13.3 | 338 | [cor:OQED-exponential-line-tail](../paper/UV-25815937.tex#L48215-L48238) | verified | [Scope](claims-expanded.md?plain=1#L200) · [First root proof](../UV/ExponentialTail.lean) |
| 13.4 | 339 | [prop:OQED-bubble-depth-monotone](../paper/UV-25815937.tex#L48259-L48288) | verified | [Scope](claims-expanded.md?plain=1#L201) · [First root proof](../UV/DepthMonotonicity.lean) |
| 13.5 | 339 | [thm:OQED-strong-depth-crossover](../paper/UV-25815937.tex#L48307-L48336) | verified | [Scope](claims-expanded.md?plain=1#L202) · [First root proof](../UV/DepthAsymptotics.lean) |
| 13.6 | 339 | [thm:OQED-fixed-graph](../paper/UV-25815937.tex#L48403-L48441) | verified | [Scope](claims-expanded.md?plain=1#L203) · [First root proof](../UV/Application.lean) |
| 13.7 | 341 | [prop:OQED-Ward-bubble-obstruction](../paper/UV-25815937.tex#L48584-L48611) | verified | [Scope](claims-expanded.md?plain=1#L204) · [First root proof](../UV/CliffordWard.lean) |
| 13.8 | 341 | [cor:OQED-fixed-transfer-obstruction](../paper/UV-25815937.tex#L48646-L48675) | verified | [Scope](claims-expanded.md?plain=1#L205) · [First root proof](../UV/FixedTransfer.lean) |
| 13.9 | 342 | [lem:OQED-grouped-convergence](../paper/UV-25815937.tex#L48810-L48829) | verified | [Scope](claims-expanded.md?plain=1#L206) · [First root proof](../UV/GroupedHolomorphy.lean) |
| 13.10 | 343 | [prop:OQED-constant-contact](../paper/UV-25815937.tex#L48884-L48926) | verified | [Scope](claims-expanded.md?plain=1#L207) · [First root proof](../UV/CliffordContact.lean) |
| 13.11 | 343 | [cor:OQED-general-contact-obstruction](../paper/UV-25815937.tex#L49011-L49023) | verified | [Scope](claims-expanded.md?plain=1#L208) · [First root proof](../UV/GeneralContact.lean) |
| 13.12 | 344 | [prop:OQED-bubble-tube](../paper/UV-25815937.tex#L49106-L49141) | verified | [Scope](claims-expanded.md?plain=1#L209) · [First root proof](../UV/ScalarTube.lean) |
| 13.13 | 345 | [prop:OQED-scalar-CM-enclosure](../paper/UV-25815937.tex#L49231-L49257) | verified | [Scope](claims-expanded.md?plain=1#L210) · [First root proof](../UV/ScalarLaplace.lean) |
| 13.14 | 346 | [thm:OQED-subtracted-zero-depth](../paper/UV-25815937.tex#L49351-L49395) | verified | [Scope](claims-expanded.md?plain=1#L211) · [First root proof](../UV/ScalarSubtraction.lean) |
| 13.15 | 346 | [prop:OQED-zero-depth-finite-part](../paper/UV-25815937.tex#L49461-L49485) | verified | [Scope](claims-expanded.md?plain=1#L212) · [First root proof](../UV/ScalarFinitePart.lean) |
| 13.16 | 349 | [cor:OQED-aposteriori-Schur](../paper/UV-25815937.tex#L49861-L49886) | verified | [Scope](claims-expanded.md?plain=1#L213) · [First root proof](../UV/GraphDomainResponse.lean) |
| 13.17 | 349 | [prop:OQED-finite-pole-enclosure](../paper/UV-25815937.tex#L49908-L49936) | verified | [Scope](claims-expanded.md?plain=1#L214) · [First root proof](../UV/FinitePole.lean) |
| 13.18 | 350 | [cor:OQED-pole-Taylor-remainder](../paper/UV-25815937.tex#L50007-L50041) | verified | [Scope](claims-expanded.md?plain=1#L215) · [First root proof](../UV/PoleFamily.lean) |
| 13.19 | 350 | [prop:OQED-observable-residue-error](../paper/UV-25815937.tex#L50127-L50161) | verified | [Scope](claims-expanded.md?plain=1#L216) · [First root proof](../UV/PoleCertificates.lean) |
| B.1 | 360 | [lem:Ward-common-cutoff](../paper/UV-25815937.tex#L51463-L51488) | verified | [Scope](claims-expanded.md?plain=1#L217) · [First root proof](../UV/WardCommonCutoff.lean) |
