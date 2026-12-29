import UV.MagneticConversionClusterLayout
import UV.MagneticConversionClusterSource

/-! Physical vertex table. The two rows at a conversion event share a single triplet index and the same normal sample. Either side may instead be a curl insertion. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial

inductive Half where
  | pair (s:Spin)
  | photon (r:Fin 2)
  | source (o:BoundedProbe)
  | external (b:VectorPacket) (h:∀ i,Packet (b i))

def Half.size:Half→ℕ
  | .pair _=>2
  | .photon _=>1
  | .external _ _=>1
  | .source _=>1

def Half.legs (P:Depth) (R:Polarization) (i:Fin 3) (a:Bool):
    (H:Half)→Fin H.size→Leg
  | .pair s=>Leg.pair i s a
  | .photon r=>fun _=>Leg.light P R i r a
  | .source o=>fun _=>Leg.curl P o i a
  | .external b h=>fun _=>Leg.test P b h i a

structure Event where
  i:Fin 3
  left:Half
  right:Half

def Event.size (v:Event):ℕ:=v.left.size+v.right.size

def Event.legs (P:Depth) (R:Polarization) (v:Event):Fin v.size→Leg:=
  Fin.append (v.left.legs P R v.i true) (v.right.legs P R v.i false)

structure Blocks (b n:ℕ) where
  extra:Fin b→ℕ
  row:∀ i:Fin b,Fin (extra i+1)→Event
  time:∀ i:Fin b,Fin (extra i+1)→Fin n

namespace Blocks
variable {b n:ℕ} (D:Blocks b n) (P:Depth) (R:Polarization)

def layout:Layout b where
  part:=fun i=>⟨D.extra i,fun j=>(D.row i j).size,fun j=>(D.row i j).legs P R⟩

def clocks (t:Fin n→ℝ):(D.layout P R).Times:=fun i j=>t (D.time i j)
theorem clocks_m:Measurable (D.clocks P R):=
  measurable_pi_iff.mpr fun i=>measurable_pi_iff.mpr fun j=>measurable_pi_apply (D.time i j)

end Blocks


end Cluster
end UV.Conversion
