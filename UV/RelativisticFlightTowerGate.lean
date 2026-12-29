import UV.RelativisticFlightTowerRoof
import UV.RelativisticFlightCurrent

/-! Each jump sees its own collar sample. The pointwise absolute-value extension outside the support keeps the integrand globally bounded. -/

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
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}

def signal (s u:ℝ) (z:Photon) (y:Visit):ℂ:=
  (Ioc s u).indicator (fun t=>(exp (-|y.2| *‖M.momentum z.1‖):ℂ)*UV.openingFourierWave z.2 t) y.1

theorem signal_m {Y:Type} [MeasurableSpace Y] {z:Y→Photon} {s u:Y→ℝ} {y:Y→Visit}
    (d:Measurable z) (b:Measurable s) (c:Measurable u) (r:Measurable y):
    Measurable (fun a=>signal M (s a) (u a) (z a) (y a)):=by
  refine Measurable.ite ((measurableSet_lt b r.fst).inter (measurableSet_le r.fst c)) ?_
    measurable_const
  exact (Complex.continuous_ofReal.measurable.comp
    ((r.snd.abs.neg.mul (M.waveNumber d)).exp)).mul (wave_m d.snd r.fst)

theorem signal_fixed (s u:ℝ) (z:Photon):Measurable (signal M s u z):=
  signal_m M (s:=fun _=>s) (u:=fun _=>u) (z:=fun _=>z)
    measurable_const measurable_const measurable_const measurable_id

theorem small (s u:ℝ) (z:Photon) (y:Visit):
    ‖signal M s u z y‖≤exp (-|y.2| *‖M.momentum z.1‖):=by
  unfold signal
  by_cases h:y.1∈Ioc s u
  · rw [indicator_of_mem h,norm_mul,UV.opening_fourier_wave_norm,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (exp_nonneg _)]
  rw [indicator_of_notMem h,norm_zero];exact exp_nonneg _

theorem one_signal (s u:ℝ) (z:Photon) (y:Visit):‖signal M s u z y‖≤1:=
  (small M s u z y).trans (exp_unit _ (abs_nonneg _))

theorem reception (s u:ℝ) (z:Photon):
    (∫ y,‖signal M s u z y‖^2 ∂(Flight.slab M.T).prod visits)≤M.T*profile (M.momentum z.1):=by
  have h:=visit_i M.T (signal_fixed M s u z) (one_signal M s u z)
  have g:Integrable (fun y:Visit=>exp (-y.2*‖M.momentum z.1‖)) ((Flight.slab M.T).prod visits):=
    (active _).comp_snd _
  refine (integral_mono_ae h g ?_).trans_eq ?_
  · filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=Flight.slab M.T)).ae visit_full] with y p
    have a:=small M s u z y
    rw [abs_of_pos p.1] at a
    exact (pow_le_of_le_one (norm_nonneg _) (one_signal ..) (by norm_num : (2:ℕ)≠0)).trans a
  rw [integral_prod _ g,expected]
  dsimp only
  rw [integral_const,smul_eq_mul,Measure.real,Flight.slab,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr M.ht.le),sub_zero]

end Visits
end Tower
end Model
end UV.OpticalMoment
