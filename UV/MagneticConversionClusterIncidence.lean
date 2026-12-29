import UV.MagneticConversionClusterMultiplier
import UV.MagneticConversionOperator

/-! The actual incidences in a conversion monomial. Two distinct heat legs carry the two spin-slot momenta. A photon and each curl test have their own Poisson leg. -/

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

structure Leg where
  d:ℕ
  pos:0<d
  coeff:S→ℂ
  measurable:Measurable coeff
  C:ℝ
  nn:0≤C
  bound:∀ p,‖coeff p‖≤C*(1+‖p‖)
  adj:Bool

namespace Leg
def matter (c:ℂ) (a:Bool):Leg where
  d:=2
  pos:=by decide
  coeff:=fun _=>c
  measurable:=measurable_const
  C:=‖c‖
  nn:=norm_nonneg _
  bound:=fun p=>le_mul_of_one_le_right (norm_nonneg _) (by simp)
  adj:=a

def pair (i:Fin 3) (s:Spin) (a:Bool):Fin 2→Leg:=![matter (triplet i s) a,matter 1 a]

def light (P:Depth) (R:Polarization) (i:Fin 3) (r:Fin 2) (a:Bool):Leg where
  d:=1
  pos:=by decide
  coeff:=fun p=>magnet P.L p (R.vec p r) i
  measurable:=(magnet_m P.L R i).comp (measurable_id.prodMk measurable_const)
  C:=P.L⁻¹
  nn:=inv_nonneg.mpr P.length.le
  bound:=fun p=>magnet_bound P.length p _ (R.unit _ _) i
  adj:=a

theorem packet_constant {f:S→ℂ} (h:Packet f):∃ C:ℝ,0≤C ∧ ∀ p,‖f p‖≤C:=by
  obtain ⟨c,k⟩:=h.2.isCompact.exists_bound_of_continuousOn h.1.continuousOn
  refine ⟨max 0 c,le_max_left _ _,fun p=>?_⟩
  by_cases e:f p=0
  · simp [e]
  exact le_max_of_le_right (k p (subset_tsupport _ e))

def test (P:Depth) (b:VectorPacket) (h:∀ i,Packet (b i)) (i:Fin 3) (a:Bool):Leg where
  d:=1
  pos:=by decide
  coeff:=magnetic P.L b i
  measurable:=(curl_packet P.L h i).1.measurable
  C:=(packet_constant (curl_packet P.L h i)).choose
  nn:=(packet_constant (curl_packet P.L h i)).choose_spec.1
  bound:=fun p=>by
    have z:=(packet_constant (curl_packet P.L h i)).choose_spec
    exact (z.2 p).trans (le_mul_of_one_le_right z.1 (by simp))
  adj:=a

def factor (L:Leg) (p x:S):ℂ:=
  if L.adj then conj (osc p x*L.coeff p) else osc p x*L.coeff p

theorem factor_m (L:Leg):Measurable (fun y:S × S=>L.factor y.1 y.2):=by
  have a:=L.measurable
  have b:=osc_cont.measurable
  unfold factor
  split <;> fun_prop

theorem factor_le (L:Leg) (p x:S):‖L.factor p x‖≤L.C*(1+‖p‖):=by
  unfold factor
  split <;> simpa [norm_mul] using L.bound p
end Leg


end Cluster
end UV.Conversion
