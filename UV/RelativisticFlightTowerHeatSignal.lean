import UV.RelativisticFlightTowerHeatPower
import UV.RelativisticFlightTowerEndCost

/-! The Wilson marks at a hop share both time and visit height. Every sign and Fourier label is retained until after the estimate. -/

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

def atHeat (d:M.FlightEnd n) (t r:ℝ) (z:Modes Photon n):=
  d.signed ((√(M.lineT (z d.i)):ℂ)*((exp (-r*‖d.phase z‖):ℂ)*UV.openingFourierWave (z d.i).2 t))
def hits (l:List (M.FlightEnd n)) (t r:ℝ) (z:Modes Photon n):=
  (l.map fun d=>atHeat M d t r z).prod

theorem hits_m (l:List (M.FlightEnd n)) {Y:Type} [MeasurableSpace Y] {t r:Y→ℝ}
    {z:Y→Modes Photon n} (b:Measurable t) (c:Measurable r) (e:Measurable z):
    Measurable (fun y=>hits M l (t y) (r y) (z y)):=by
  induction l with
  | nil=>exact measurable_const
  | cons d l ih=>
    have j:Measurable (fun y=>z y d.i):=(measurable_pi_apply d.i).comp e
    exact (d.signed_m ((Complex.continuous_ofReal.measurable.comp (M.lineT_m j).sqrt).mul
      ((Complex.continuous_ofReal.measurable.comp ((c.neg.mul (d.phase_m e).norm).exp)).mul
        (wave_m j.snd b)))).mul ih

def stamp (d:M.FlightEnd n):Fee n:=Fee.count M d 4 1 (by norm_num) one_pos
def visitsBill (M:Model) {n:ℕ}:List (M.FlightEnd n)→Fee n
  | []=>.empty
  | d::l=>(stamp M d).join (visitsBill M l)

theorem single (d:M.FlightEnd n) (t:ℝ) (z:Modes Photon n) {r a:ℝ}
    (h:r∈Ioc (0:ℝ) 1) (u:0<a) (v:a≤1):
    ‖(r:ℂ)*atHeat M d t r z‖≤r^(-a)*(stamp M d).due M a z:=by
  have p:=h.1
  rw [norm_mul,atHeat,d.signed_norm,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg p.le,Real.norm_of_nonneg (sqrt_nonneg _),
    Real.norm_of_nonneg (exp_nonneg _),UV.opening_fourier_wave_norm,mul_one,mul_comm (√_),
    ←mul_assoc,stamp,Fee.single]
  apply (mul_le_mul_of_nonneg_right (extract u v h _) (sqrt_nonneg _)).trans
  rw [mul_assoc,mul_comm 4 (r^(-a)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sky_le ..) (by norm_num)) (by positivity)

theorem batch (l:List (M.FlightEnd n)) (t:ℝ) (z:Modes Photon n) {r a:ℝ}
    (h:r∈Ioc (0:ℝ) 1) (u:0<a) (v:a≤1):
    ‖(r:ℂ)^l.length*hits M l t r z‖≤(r^(-a))^l.length*(visitsBill M l).due M a z:=by
  induction l with
  | nil=>simp [hits,visitsBill,Fee.zero_ends]
  | cons d l ih=>
    have e:hits M (d::l) t r z=atHeat M d t r z*hits M l t r z:=rfl
    rw [e,List.length_cons,pow_succ',pow_succ',visitsBill,Fee.combine,mul_mul_mul_comm,
      norm_mul,mul_mul_mul_comm (r^(-a))]
    exact mul_le_mul (single M d t z h u v) ih (norm_nonneg _)
      ((norm_nonneg _).trans (single M d t z h u v))

end Visits
end Tower
end Model
end UV.OpticalMoment
