import UV.MagneticConversionClusterEnvelope
import UV.ContinueTwoBandFourier

/-! Spatial heat kernel and its single spatial derivatives. The variance parameter is a lapse, with no Fourier-period factor in the spatial momentum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field


inductive Jet
  | scalar
  | partialD (i:Fin 3)

namespace Jet
variable (j:Jet)

def degree:Jet→ℕ
  | .scalar=>0
  | .partialD _=>1

def coeff:Jet→S→ℝ
  | .scalar=>fun _=>1
  | .partialD i=>fun z=>-(z i)/2

def power:ℝ:=3/2+j.degree
def C:ℝ:=((4*π)^(3/2:ℝ))⁻¹
theorem C_pos:0<C:=by unfold C;positivity
theorem power_lo:0≤j.power:=by unfold power;positivity
theorem power_hi:j.power≤3:=by cases j <;> norm_num [power,degree]

def location (z:S) (t:ℝ):ℝ:=‖z‖^2/(4*t)
def K (z:S) (t:ℝ):ℝ:=j.coeff z*C*t^(-j.power)*exp (-location z t)

theorem coeff_m:Measurable j.coeff:=by
  cases j with
  | scalar=>exact measurable_const
  | partialD i=>exact ((PiLp.continuous_apply 2 _ i).measurable.neg.div_const _)

theorem coeff_le (z:S):‖j.coeff z‖≤1+‖z‖:=by
  cases j with
  | scalar=>simp [coeff]
  | partialD i=>
    rw [coeff,norm_div,norm_neg]
    rw [Real.norm_of_nonneg (by norm_num:(0:ℝ)≤2)]
    linarith [PiLp.norm_apply_le z i,norm_nonneg z]

theorem measurable_K {α:Type} [MeasurableSpace α] {t:α→ℝ} {z:α→S}
    (a:Measurable z) (b:Measurable t):Measurable (fun x=>j.K (z x) (t x)):=by
  have u:=j.coeff_m.comp a
  unfold K location;fun_prop

theorem physical {w:ℝ} (h:0<w) (z:S):Jet.scalar.K z (w^2)=twoBandDisplacementDensity w z:=by
  rw [K,power,degree,C,coeff,location,twoBandDisplacementDensity]
  have _:=h
  simp only [Nat.cast_zero,add_zero,one_mul]
  rw [Real.mul_rpow (by positivity:0≤4*π) (sq_nonneg w),mul_inv,
    Real.rpow_neg (sq_nonneg w),div_eq_inv_mul (‖z‖^2)]

theorem gradient (i:Fin 3) (z:S) {t:ℝ} (p:0<t):
    (Jet.partialD i).K z t= -z i/(2*t)*Jet.scalar.K z t:=by
  simp only [K,coeff,power,degree,Nat.cast_zero,add_zero,Nat.cast_one]
  rw [neg_add_rev,Real.rpow_add p,Real.rpow_neg_one]
  ring

theorem derivative (z:S) {t:ℝ} (h:0<t):
    HasDerivAt (j.K z) (j.K z t*((-j.power+location z t)/t)) t:=by
  have a:= (hasDerivAt_id' t).rpow_const (p:=-j.power) (Or.inl h.ne')
  have b:HasDerivAt (location z) (-location z t/t) t:=by
    unfold location
    convert (hasDerivAt_const t (‖z‖^2)).div ((hasDerivAt_id' t).const_mul 4)
      (by positivity) using 1
    field_simp
    ring
  convert (a.const_mul (j.coeff z*C)).mul b.neg.exp using 1
  unfold K
  rw [Real.rpow_sub_one h.ne',Pi.neg_apply]
  ring

end Jet


end UV.LocalNormal
