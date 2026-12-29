import UV.ZeroKuboSideband
import UV.ZeroBeamAssignments
import UV.ZeroSpinTrace
import UV.ZeroThermalPacket

/-! The two signed characters of a real torus frequency. Negative labels encode minus sine. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open Matrix UV.CellSpectrum UV.RelativeSoft UV.HeatLinkMarks UV.HeatLinkMarks.ElectricOrders
open UV.WilsonCharge UV.FurtherCurvatureShell UV.SectorPlane UV.NextCurvatureLaw
open UV.ThermalTrace
open scoped Matrix.Norms.L2Operator Classical
namespace Soft.Line
local notation "V" => OSFourSpace

structure Ray (D:ChordFrame) where
  k:MeanZeroMode
  u:UnitVector V

variable {D:ChordFrame} (C:Ray D)
def opposite (i:Bool):= !i
def beams (i:Bool):=momentum D (if i then C.k.val else -C.k.val)
def weights (s i:Bool):ℂ:=
  ((Real.sqrt 2:ℝ):ℂ)/2 * (if s then if i then Complex.I else -Complex.I else 1)

theorem beams_opposite (i:Bool):beams C (opposite i)= -beams C i:=by
  apply Subtype.ext
  have hn (k:TorusMode):D.mom (-k)= -D.mom k:=by
    rw [show -k=0-k by simp,D.sub,D.zero,zero_sub]
  cases i <;> simp [beams,opposite,momentum_value,hn]

theorem weights_pair (s i:Bool):weights s i * weights s (opposite i)=1/2:=by
  have e:((Real.sqrt 2:ℝ):ℂ)^2=2:=by exact_mod_cast Real.sq_sqrt (by norm_num:(0:ℝ)≤2)
  cases i <;> cases s <;> simp [weights,opposite] <;> ring_nf <;> simp [e] <;> ring

theorem beams_injective:Function.Injective (beams C):=by
  have t:C.k.val≠ -C.k.val:=by
    intro h
    apply C.k.property
    funext j
    have v:=congrFun h j
    change C.k.val j= -C.k.val j at v
    change C.k.val j=0
    omega
  intro i j h
  unfold beams at h
  apply (momentum D).injective at h
  cases i <;> cases j <;> simp_all [Ne.symm t]

end Soft.Line
end UV.HeatBulk
