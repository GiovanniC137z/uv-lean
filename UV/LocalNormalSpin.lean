import UV.LocalNormalPieceFourier

/-! Any entry of the free Dirac time orderings. With positive Fourier phase the derivative is multiplied by i. Coincident ordered contractions use the filled, negative branch by default. A reversed Wick sign can be absorbed in the spin entry. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
structure Spin where
  unit:ℂ
  β:ℂ
  α:Fin 3→ℂ

namespace Spin
variable (A:Spin)

def order (d:ℝ):ℂ:=if 0<d then 1 else -1

theorem order_m:Measurable order:=Measurable.ite (measurableSet_lt measurable_const
  measurable_id) measurable_const measurable_const

theorem order_n (d:ℝ):‖order d‖≤1:=by unfold order;split_ifs <;>simp

def line (m d:ℝ) (z:S) (t:ℝ):ℂ:=
  (1/2:ℂ)*(order d*A.unit*Clock.plain.piece .scalar m d z t+
    (m:ℂ)*A.β*Clock.green.piece .scalar m d z t+
    ∑ i,Complex.I*A.α i*Clock.green.piece (.partialD i) m d z t)

theorem line_m {α:Type} [MeasurableSpace α] (m:ℝ) {d t:α→ℝ} {z:α→S}
    (a:Measurable d) (b:Measurable z) (u:Measurable t):
    Measurable (fun x=>A.line m (d x) (z x) (t x)):=by
  unfold line
  apply measurable_const.mul
  apply Measurable.add
  · exact (((order_m.comp a).mul_const _).mul
      (Clock.plain.piece_m _ _ a b u)).add (measurable_const.mul
      (Clock.green.piece_m _ _ a b u))
  exact Finset.measurable_fun_sum _ (fun i _=>measurable_const.mul
    (Clock.green.piece_m _ _ a b u))

def numerator (m:ℝ) (k:S):ℂ:=(m:ℂ)*A.β+∑ i,(k i:ℂ)*A.α i

def projection (m d:ℝ) (k:S):ℂ:=
  1/2*(order d*A.unit+A.numerator m k*((√(m^2+‖k‖^2):ℝ):ℂ)⁻¹)

def ordered (m t d:ℝ) (k:S):ℂ:=
  A.projection m d k * (exp (-(t*‖k‖^2))*exp (-√(m^2+‖k‖^2)*|d|):ℝ)

end Spin
end UV.LocalNormal
