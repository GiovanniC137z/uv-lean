import UV.MagneticConversionMask
import UV.MagneticConversionShift
import UV.MagneticConversionSeries

/-! Equal-time measurements in a spectral coordinate of the normal field. N counts ordinary matter and Maxwell quanta, so cutting at N leaves all normal excitations available. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Λ:Type} [MeasurableSpace Λ] {η:Measure Λ}
local notation "N" => Lp ℂ 2 η


structure Chart (μ:Measure Ω) (η:Measure Λ) where
  J : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 η
  count:Λ→ℕ
  cm:Measurable count

namespace Chart
variable (B:Chart μ η)
def act (u:Mask Λ):X→L[ℂ] X:=
  B.J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (u.op.comp B.J.toContinuousLinearEquiv.toContinuousLinearMap)

theorem view (u:Mask Λ) (v:X): B.J (B.act u v)=u.op (B.J v):=B.J.apply_symm_apply _

theorem val (u:Mask Λ) (v:X):∀ᵐ x ∂η,B.J (B.act u v) x=(u.val x:ℂ)*B.J v x:=by
  rw [B.view]
  exact u.ae _

theorem contract (u:Mask Λ) (v:X):‖B.act u v‖≤‖v‖:=by
  rw [←B.J.norm_map (B.act u v),B.view,←B.J.norm_map v]
  exact u.norm _

theorem swap (u:Mask Λ) (v w:X):⟪v,B.act u w⟫=⟪B.act u v,w⟫:=by
  rw [←B.J.inner_map_map,←B.J.inner_map_map (B.act u v) w,B.view,B.view,u.swap]

theorem commute (u t:Mask Λ) (v:X):B.act u (B.act t v)=B.act t (B.act u v):=by
  apply B.J.injective;apply Lp.ext
  filter_upwards [B.val u (B.act t v),B.val t (B.act u v),B.val t v,B.val u v] with x a b e g
  rw [a,b,e,g];ring

def sector (k:ℕ):Mask Λ where
  val:={x|B.count x≤k}.indicator (fun _=>1)
  m:=measurable_const.indicator (measurableSet_le B.cm measurable_const)
  nn x:=indicator_nonneg (fun _ _=>zero_le_one) x
  cap x:=by simp only [indicator];split <;>norm_num
def cut (k:ℕ):X→L[ℂ] X:=B.act (B.sector k)

theorem cut_id (v:X) (k:ℕ):B.cut k (B.cut k v)=B.cut k v:=by
  apply B.J.injective;apply Lp.ext
  unfold cut
  filter_upwards [B.val (B.sector k) (B.act (B.sector k) v),B.val (B.sector k) v] with x a b
  rw [a,b]
  simp only [sector,indicator];split <;>simp

end Chart

structure Ratio (Λ:Type) [MeasurableSpace Λ] extends Mask Λ where
  pos:∀ x,0<val x

namespace Ratio
variable (u:Ratio Λ)

def piece (n:ℕ):Mask Λ where
  val x:=(1-u.val x)^n
  m:=(measurable_const.sub u.m).pow_const n
  nn x:=pow_nonneg (sub_nonneg.mpr (u.cap x)) _
  cap x:=pow_le_one₀ (sub_nonneg.mpr (u.cap x)) (sub_le_self _ (u.nn _))

def actual (d:ℝ) (p:0≤d):Mask Λ where
  val x:=Real.exp (-(u.val x)*d)
  m:= (u.m.neg.mul measurable_const).exp
  nn _ :=(Real.exp_pos _).le
  cap x:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (u.nn x)) p)

end Ratio
end UV.Conversion
