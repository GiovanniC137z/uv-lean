import UV.RelativisticFlightIntervalWeight

/-! One oriented charged flight. The Fourier momentum x multiplies the displacement in the direction of travel, while k and r specify propagation before and after the measured slab. -/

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

def phaseTrip (rev:Bool) (s u:ℝ) (x:S) (f:Flight.Track):=
  cis ⟪travel (Ioc (M.early s u) (M.late s u)) f,momentumAt rev x⟫

def markedTrip (l:List (M.FlightEnd n)) (rev:Bool) (m s u:ℝ) (k x r:S)
    (P:M.Path) (z:Modes Photon n) (f:Flight.Track):=
    (M.intervalFactor m s u k r:ℂ)*M.phaseTrip rev s u x f*
      M.onTrack l rev P (M.early s u) (M.late s u) z f

theorem trip_m (l:List (M.FlightEnd n)) (rev:Bool)
    {Y:Type} [MeasurableSpace Y] {m s u:Y→ℝ} {k x r:Y→S} {P:Y→M.Path} {z:Y→Modes Photon n}
    {f:Y→Flight.Track} (dm:Measurable m) (b:Measurable s) (c:Measurable u)
    (a:Measurable k) (g:Measurable x) (h:Measurable r)
    (d:Measurable P) (j:Measurable z) (e:Measurable f):
    Measurable (fun y=>M.markedTrip l rev (m y) (s y) (u y) (k y) (x y) (r y) (P y) (z y) (f y)):=
  ((Complex.continuous_ofReal.measurable.comp (M.interval_m dm b c a h)).mul
    (cis_ct.measurable.comp (dot_m
      (travel_joint e (M.clip_m.comp (b.min c)) (M.clip_m.comp (b.max c))) (momentumAt_m rev g)))).mul
    (M.onTrack_m l rev d (M.clip_m.comp (b.min c)) (M.clip_m.comp (b.max c)) j e)

theorem no_insertion (rev:Bool) {m:ℝ} (hm:0<m) (s u:ℝ) (x:S) (P:M.Path) (z:Modes Photon n):
    (∫ f,M.markedTrip [] rev m s u x x x P z f ∂Flight.law m M.T)=
      (exp (-|u-s| *Flight.energy m ‖x‖):ℂ):=by
  have c:=free_transfer (s:=M.early s u) (t:=M.late s u) hm (M.clip_in (min s u)).1 (M.times_le s u)
    (M.clip_in (max s u)).2 (momentumAt rev x)
  rw [momentum_norm] at c
  have a:M.intervalFactor m s u x x=exp (-((leading s u+trailing M.T s u)*Flight.energy m ‖x‖))*
      exp (-m*(M.late s u-M.early s u)):=by
    unfold intervalFactor;rw [←Real.exp_add];congr 1;ring
  simp only [markedTrip,onTrack,List.map_nil,List.prod_nil,mul_one,phaseTrip,integral_const_mul]
  rw [a,Complex.ofReal_mul,mul_assoc,c,←Complex.ofReal_mul,←Real.exp_add,←M.time_add s u]
  congr 2;ring

end Model

end UV.OpticalMoment
