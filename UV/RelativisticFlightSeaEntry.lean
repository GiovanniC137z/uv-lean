import UV.RelativisticFlightSeaSymbol

/-! Measurable spin kernels at fixed lifted momentum, with path-dependent bounds on the compact slab. Entries away from the admissible event are zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
variable (D:PairSpecies d)

variable {Y:Type} [MeasurableSpace Y] {a:Y→M.History} {k:Y→Site} {t:Y→ℝ} {p:Y→Fin d × Fin d}

theorem spin_m (h:Measurable a) (j:Measurable k) (c:Measurable t) (b:Measurable p):
    Measurable (fun z=>M.spinAmplitude D (a z) (k z) (t z) (p z).1 (p z).2):=by
  have e:Measurable (fun z:(M.History × ℝ) × Fin d × Fin d=>
      M.shift (D.shift z.2.1 z.2.2) z.1.1 z.1.2):=
    measurable_from_prod_countable_left fun ij=>M.shift_m (D.shift ij.1 ij.2)
  exact Measurable.ite ((MeasurableSet.const _).inter (M.inside_m.preimage h.fst))
    ((e.comp ((h.prodMk c).prodMk b)).mul (D.m.comp
      ((M.eval_m h.fst (M.clip_m.comp c)).prodMk (((measurable_of_countable M.charged).comp j).prodMk b))))
    measurable_const

theorem spin_bounded (q:M.History) (k:Site):
    ∃ L:ℝ,0≤L ∧ ∀ t i j,‖M.spinAmplitude D q k t i j‖≤L:=by
  obtain ⟨L,l⟩:=isCompact_Icc.bddAbove_image (M.E.rate_c q.1)
  refine ⟨D.C*|L|,mul_nonneg D.nn (abs_nonneg _),fun t i j=>?_⟩
  by_cases h:M.admitsPair D ∧ M.inside q.1
  · apply (M.spin_cap D q k t i j).trans
    refine mul_le_mul_of_nonneg_left ((M.local_bound ..).trans ((M.loss_le ?_).trans ?_)) D.nn
    · exact ⟨q.1.property _ (M.clip_in t),h.2 _ (M.clip_in t)⟩
    exact (l (mem_image_of_mem _ (M.clip_in t))).trans (le_abs_self _)
  simp [spinAmplitude,h];exact mul_nonneg D.nn (abs_nonneg _)

def pairEntry (q:M.History) (k:Site):Entry (Fin d) where
  hop:=M.spinAmplitude D q k
  m:=M.spin_m D (a:=fun _=>q) (k:=fun _=>k) measurable_const measurable_const measurable_fst measurable_snd
  C:=(M.spin_bounded D q k).choose
  nn:=(M.spin_bounded D q k).choose_spec.1
  b:=(M.spin_bounded D q k).choose_spec.2

theorem pair_family (h:Measurable a) (j:Measurable k):Family (fun z=>M.pairEntry D (a z) (k z)):=
  M.spin_m D (h.comp measurable_fst) (j.comp measurable_fst) measurable_snd.fst measurable_snd.snd

def bandTerms (q:M.History) (k:Site):=
  (M.particle k).offTerms (M.pairEntry D q k) (spinCount d) (M.filmBasis d)
def bandDet (q:M.History) (k:Site):=(M.bandTerms D q k).det
theorem bandDet_m (k:Site):Measurable (fun q=>M.bandDet D q k):=
  (M.particle k).family_det (spinCount d) (M.filmBasis d)
    (M.pair_family D (k:=fun _=>k) measurable_id measurable_const)

end Model

end UV.OpticalMoment
