import UV.LocalNormalSpinTame
import UV.LocalNormalScalarFourier

/-! Position-space Wick lines for the smeared Dirac and measured scalar fields. Both endpoints contribute, including when their labels coincide. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
inductive Wick
 | fermion (m:ℝ) (p:0<m) (A:Spin)
 | boson (μ:ℝ) (p:0<μ)

namespace Wick
variable (w:Wick)

def eval (d:ℝ) (z:S) (a b:ℝ):ℂ:=match w with
 | .fermion m _ A=>A.line m d z (a^2+b^2)
 | .boson m _=>1/2*Scalar.line m d z (a+b)

theorem eval_m {α:Type} [MeasurableSpace α] {d a b:α→ℝ} {z:α→S}
    (h:Measurable d) (e:Measurable z) (p:Measurable a) (q:Measurable b):
    Measurable (fun x=>w.eval (d x) (z x) (a x) (b x)):=by
  cases w with
  | fermion m _ A=>exact A.line_m _ h e ((p.pow_const _).add (q.pow_const _))
  | boson m _=>exact measurable_const.mul (Scalar.line_m _ h e (p.add q))

theorem eval_tame {ι α:Type} [Fintype ι] {a b:Sample ι→ℝ}
    (p:Window a) (q:Window b) (d:α→ℝ) (z:α→S):
    Tame (fun y x=>((1+‖z y‖)^4:ℝ)*w.eval (d y) (z y) (a x) (b x)):=by
  cases w with
  | fermion m h A=>exact A.line_tame (p.sq.add q.sq) h d z
  | boson m h=>
    convert Spin.times_tame (Scalar.line_tame (p.add q) h d z) (1/2:ℂ) using 1
    funext y x
    rw [eval,mul_left_comm]

end Wick
end UV.LocalNormal
