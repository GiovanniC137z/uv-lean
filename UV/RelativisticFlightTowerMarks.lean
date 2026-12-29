import UV.RelativisticFlightTowerTemporal
import UV.RelativisticFlightTowerTransverseMoment

/-! Fields evaluated along the same path. Direction reversal changes the sign of a spatial line integral and takes its origin at the other endpoint. -/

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

variable (rev:Bool)
def endValue (d:M.FlightEnd n) (s u:ℝ) (z:Modes Photon n) (w:Flight.Track):=
  if d.magnetic then spatial M s u (z d.i) (d.pol z) w else timeMark M s u (z d.i) w
def attached (d:M.FlightEnd n) (s u:ℝ) (z:Modes Photon n) (w:Flight.Track):=
  (if rev && d.magnetic then (-1:ℂ) else 1)*
    d.signed (cis (-⟪Flight.path w (if rev then u else s),d.phase z⟫)*endValue M d s u z w)
theorem end_norm (d:M.FlightEnd n) (s u:ℝ) (z:Modes Photon n) (w:Flight.Track):
    ‖attached M rev d s u z w‖ₑ=‖endValue M d s u z w‖ₑ:=by
  rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm,attached,norm_mul,d.signed_norm,
    norm_mul,cis_norm,one_mul]
  split <;> simp

variable {Y:Type} [MeasurableSpace Y] {s u:Y→ℝ} {f:Y→Flight.Track}
theorem temporal_m {z:Y→Photon} (b:Measurable s) (c:Measurable u) (d:Measurable z) (e:Measurable f):
    Measurable (fun y=>timeMark M (s y) (u y) (z y) (f y)):=by
  have k:Measurable (fun y=>M.momentum (z y).1):=(measurable_of_countable _).comp d.fst
  refine (StronglyMeasurable.integral_prod_right' (ν:=M.slab)
    (f:=fun x:Y × ℝ=>occupation M (s x.1) (u x.1) (z x.1) x.2*
      Z (M.momentum (z x.1).1) x.2 (f x.1)) ?_).measurable
  exact ((sample_m M (d.comp measurable_fst) (b.comp measurable_fst) (c.comp measurable_fst)
    measurable_snd).mul (cis_ct.measurable.comp (dot_m (Flight.path_m (e.comp measurable_fst)
      measurable_snd) (k.comp measurable_fst)))).stronglyMeasurable

theorem attached_m {z:Y→Modes Photon n} (d:M.FlightEnd n) (b:Measurable s) (c:Measurable u)
    (r:Measurable z) (e:Measurable f):
    Measurable (fun y=>attached M rev d (s y) (u y) (z y) (f y)):=by
  have k:Measurable (fun y=>if rev then u y else s y):=by split <;> assumption
  refine measurable_const.mul (d.signed_m ((cis_ct.measurable.comp (dot_m
    (Flight.path_m e k) (d.phase_m r)).neg).mul ?_))
  have v:Measurable (fun y=>z y d.i):=(measurable_pi_apply d.i).comp r
  unfold endValue
  split
  · exact (Complex.continuous_ofReal.measurable.comp (M.lineT_m v).sqrt).mul
      (current_joint (W:=fun y x=>signal M (s y) (u y) (z y d.i) x) (d.phase_m r)
        ((measurable_of_countable d.e).comp v.fst)
        (signal_m M (v.comp measurable_fst) (b.comp measurable_fst) (c.comp measurable_fst)
          measurable_snd) e)
  exact temporal_m M b c v e

end Visits
end Tower
end Model
end UV.OpticalMoment
