import UV.OpticalEndpointFrame
import UV.OpticalEndpointLegs

/-! The Clifford frame is a pair of identical rank-two channels. Matrix units give the full jump and onsite boundary projections and retain the phase in each off-diagonal block. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open UV.FixedShell UV.FurtherOptical
open scoped Matrix Matrix.Norms.L2Operator

namespace Clifford

def band (i : Bool) : Spin := if i then hole else particle

theorem band_sum : band false+band true=1 := spin_pair

theorem band_beta (i : Bool) : beta*band i=if i then -band i else band i := by
  cases i <;> simp only [band,Bool.false_eq_true,if_false,if_true,hole_expr,particle_expr,
    mul_smul_comm,mul_add,mul_sub,mul_one,beta_sq] <;> module

theorem band_flip (x : Spatial) (i : Bool) : U x*band i=band (!i)*U x := by
  have k : beta*U x= -(U x*beta) := eq_neg_of_add_eq_zero_left (flip _)
  cases i <;> simp [band,hole_expr,particle_expr,
    add_mul,mul_add,k,sub_eq_add_neg,add_comm]

theorem band_action (i j : Bool) : band i*band j=if i=j then band j else 0 := by
  cases i <;> cases j <;> simp [band,hole_sq,particle_sq,hole_particle,particle_hole]

theorem band_trace (i : Bool) : (band i).trace=2 := by
  cases i <;> norm_num [band,hole_expr,particle_expr,beta,slash_trace_zero,Matrix.trace_one]

def tile (x : Spatial) (i j : Bool) : Spin := band i*(if i=j then 1 else U x)
theorem diagonal (x : Spatial) (i : Bool) : tile x i i=band i := by simp [tile]

theorem tile_unit (x : Spatial) (i j : Bool) : ‖tile x i j‖≤1 := by
  refine (norm_mul_le _ _).trans ?_
  have h : ‖band i‖≤1 := by cases i;exact particle_norm;exact hole_norm
  split <;> simp [h,U_unit]

theorem toggle (x : Spatial) (i j : Bool) : U x*tile x i j=tile x (!i) j := by
  cases i <;> cases j <;> simp [tile,←mul_assoc,band_flip] <;> rw [mul_assoc,U_sq,mul_one]

theorem row (x : Spatial) (i j k : Bool) :
    band i*tile x j k=if i=j then tile x j k else 0 := by
  unfold tile
  rw [←mul_assoc,band_action]
  split <;> simp

def generator (x : Spatial) (m : ℝ) (z : ℂ) :=
  (-(m:ℂ)) • beta + z • (band false*U x) + (conj z) • (band true*U x)

theorem column (x : Spatial) (m : ℝ) (V : ℝ→ℂ) (t : ℝ) (i j : Bool) :
    generator x m (V t)*tile x i j=(Flow.rate m i:ℂ) • tile x i j +
      Flow.link V (!i) t • tile x (!i) j := by
  have b : beta*tile x i j=if i then -tile x i j else tile x i j := by
    unfold tile
    rw [←mul_assoc,band_beta]
    split <;> simp only [neg_mul]
  rw [generator,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,b,
    mul_assoc,mul_assoc,toggle,row,row]
  cases i <;> simp [Flow.rate,Flow.link]

end Clifford

end UV.OpticalMoment
