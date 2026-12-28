import UV.OpticalEndpointSlots

/-! Dirac evolution, vacuum boundary projections and the full unit jump. The sign of the hopping in the differential operator is fixed by the two oriented slot phases. -/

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

abbrev Kernel := Bool→Bool→ℝ→ℝ→ℂ
def pair (x : Spatial) (R : Kernel) (j : Bool) (t s : ℝ) :=
  R false j t s • tile x false j + R true j t s • tile x true j
def lift (x : Spatial) (R : Kernel) (t s : ℝ) := pair x R false t s + pair x R true t s

variable {m T : ℝ} {V : ℝ→ℂ}

def solves (m : ℝ) (V : ℝ→ℂ) (R : Kernel) :=
  ∀ i j s t, HasDerivAt (fun u=>R i j u s)
    ((Flow.rate m i:ℂ)*R i j t s+Flow.link V i t*R (!i) j t s) t

theorem pair_d (x : Spatial) {R : Kernel} (d : solves m V R) (j : Bool) (s t : ℝ) :
    HasDerivAt (fun u=>pair x R j u s) (generator x m (V t)*pair x R j t s) t := by
  convert ((d false j s t).smul_const (tile x false j)).add
    ((d true j s t).smul_const (tile x true j)) using 1
  rw [pair,mul_add,mul_smul_comm,mul_smul_comm,column,column]
  simp only [Bool.not_false,Bool.not_true]
  module

theorem lift_d (x : Spatial) {R : Kernel} (d : solves m V R) (s t : ℝ) :
    HasDerivAt (fun u=>lift x R u s) (generator x m (V t)*lift x R t s) t := by
  unfold lift
  rw [mul_add]
  exact (pair_d x d false s t).add (pair_d x d true s t)

theorem seam (x : Spatial) (hm : 0<m) (v : Continuous V) (hT : 0≤T) (t : ℝ) :
    lift x (Flow.future m T V) t t-lift x (Flow.past m T V) t t=1 := by
  have h (j : Bool) : pair x (Flow.future m T V) j t t-pair x (Flow.past m T V) j t t=
      band j := by
    unfold pair
    rw [add_sub_add_comm,←sub_smul,←sub_smul,Flow.jump hm v hT,Flow.jump hm v hT]
    cases j <;> simp [diagonal]
  rw [lift,lift,add_sub_add_comm,h,h,band_sum]

theorem vacua (x : Spatial) (m T : ℝ) (v : Continuous V) (s : ℝ) :
    band false*lift x (Flow.past m T V) 0 s=0 ∧
    band true*lift x (Flow.future m T V) T s=0 := by
  simp only [lift,pair,mul_add,mul_smul_comm,row,(Flow.boundary m T v _ s).1,
    (Flow.boundary m T v _ s).2]
  simp

theorem spin_slit (x : Spatial) (m T : ℝ) (v : Continuous V) (s t : ℝ) :
    HasDerivAt (fun u=>lift x (Flow.past m T V) u s)
      (generator x m (V t)*lift x (Flow.past m T V) t s) t ∧
    HasDerivAt (fun u=>lift x (Flow.future m T V) u s)
      (generator x m (V t)*lift x (Flow.future m T V) t s) t :=
  ⟨lift_d x (Flow.past_d m T v) s t,lift_d x (Flow.future_d m T v) s t⟩

end Clifford

end UV.OpticalMoment
