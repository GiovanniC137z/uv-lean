import UV.RelativisticFlightCharge
import UV.RelativisticFlightHorizontal
import UV.OpticalEndpointBundleJoint

/-! Each photon end has a left or right incidence. The opposite incidence conjugates its readout, including the frequency phase. A transverse polarization is a contraction orthogonal to the actual spatial momentum. -/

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

structure FlightEnd (n:ℕ) where
  i:Fin n
  right:Bool
  magnetic:Bool
  e:Site→S
  small:∀ k,‖e k‖≤1
  ortho:∀ k,⟪M.momentum k,e k⟫=0

namespace FlightEnd
variable {M} (d:M.FlightEnd n)
def pol (z:Modes Photon n):=d.e (z d.i).1
def phase (z:Modes Photon n):=M.momentum (z d.i).1
def shift (z:Modes Photon n):=if d.right then -d.phase z else d.phase z
def signed (x:ℂ):=if d.right then conj x else x
def currentAt (P:M.Path) (s u:ℝ) (z:Modes Photon n) (f:Flight.Track):=
  if d.magnetic then M.flightTrans P s u (z d.i) (d.pol z) f
  else M.flightCharge P s u (z d.i) f
def field (rev:Bool) (P:M.Path) (s u:ℝ) (z:Modes Photon n) (f:Flight.Track):=
  (if rev && d.magnetic then (-1:ℂ) else 1)*
    d.signed (cis (-⟪Flight.path f (if rev then u else s),d.phase z⟫)*d.currentAt P s u z f)
theorem signed_norm (x:ℂ):‖d.signed x‖=‖x‖:=by simp [signed];split <;> simp
theorem field_cost (rev:Bool) (P:M.Path) (s u:ℝ) (z:Modes Photon n) (f:Flight.Track):
    ‖d.field rev P s u z f‖ₑ=‖d.currentAt P s u z f‖ₑ:=by
  rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm,field,norm_mul,d.signed_norm,
    norm_mul,cis_norm,one_mul]
  split <;> simp

variable {Y:Type} [MeasurableSpace Y] {z:Y→Modes Photon n}
theorem phase_m (a:Measurable z):Measurable (fun y=>d.phase (z y)):=
  (measurable_of_countable M.momentum).comp (((measurable_pi_apply d.i).comp a).fst)
theorem shift_m (a:Measurable z):Measurable (fun y=>d.shift (z y)):=by
  unfold shift;split
  · exact (d.phase_m a).neg
  exact d.phase_m a
theorem signed_m {x:Y→ℂ} (a:Measurable x):Measurable (fun y=>d.signed (x y)):=by
  unfold signed;split
  · exact Complex.continuous_conj.measurable.comp a
  exact a

end FlightEnd

theorem flightCharge_m {Y:Type} [MeasurableSpace Y] {p:Y→M.Path} {s u:Y→ℝ}
    {z:Y→Photon} {f:Y→Flight.Track}
    (a:Measurable p) (b:Measurable s) (c:Measurable u) (d:Measurable z) (e:Measurable f):
    Measurable (fun y=>M.flightCharge (p y) (s y) (u y) (z y) (f y)):=by
  have k:Measurable (fun y=>M.momentum (z y).1):=(measurable_of_countable _).comp d.fst
  refine (StronglyMeasurable.integral_prod_right' (ν:=M.slab)
    (f:=fun x:Y × ℝ=>M.chargeAt (p x.1) (s x.1) (u x.1) (z x.1) x.2*
      Z (M.momentum (z x.1).1) x.2 (f x.1)) ?_).measurable
  exact ((M.charge_meas (a.comp measurable_fst) (b.comp measurable_fst) (c.comp measurable_fst)
    (d.comp measurable_fst) measurable_snd).mul (cis_ct.measurable.comp
      (dot_m (Flight.path_m (e.comp measurable_fst) measurable_snd)
        (k.comp measurable_fst)))).stronglyMeasurable

end Model

end UV.OpticalMoment
