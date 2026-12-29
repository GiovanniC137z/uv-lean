import UV.MagneticConversionOverlap
import UV.MagneticConversionWeight

/-! The relative integral produces a vector in the full normal Hilbert space. Its pairing with the magnetic readout is strictly positive at each total momentum. -/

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
open ProbabilityTheory
variable {F:Free μ} {B:Chart μ η} {K:Core F B}
namespace Local
variable (Z:Local K)


def measured (k l:S):=B.act (Z.heatPair k l) K.vac
def average (k:S):=∫ l,relC l • Z.measured k l ∂mom

theorem heat_m (k:S):AEStronglyMeasurable (Z.measured k) mom:=by
  exact B.measurable_actual (Z.relative 2) (f:=fun _=>K.vac)
    aestronglyMeasurable_const (d:=fun l=>Z.L^2*two k l)
    (fun _=>mul_nonneg (sq_nonneg _) (two_nonneg ..)) (by unfold two;fun_prop)
theorem measured_le (k l:S):‖Z.measured k l‖≤1:=(B.contract _ _).trans_eq K.unit

theorem relative_integrable (k:S):Integrable (fun l=>relC l • Z.measured k l) mom:=by
  refine (packet_int rel_packet).norm.mono' ((packet_int rel_packet).1.smul (Z.heat_m k))
    (.of_forall fun l=>?_)
  rw [norm_smul];exact mul_le_of_le_one_right (norm_nonneg _) (Z.measured_le ..)

theorem average_le (k:S):‖Z.average k‖≤∫ l,‖relC l‖ ∂mom:=by
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (Z.relative_integrable k).norm (packet_int rel_packet).norm (fun l=>?_))
  rw [norm_smul];exact mul_le_of_le_one_right (norm_nonneg _) (Z.measured_le ..)

theorem average_m:AEStronglyMeasurable Z.average mom:=by
  have t:AEStronglyMeasurable (fun x:S×S=>Z.measured x.1 x.2) (mom.prod mom):=
    B.measurable_actual (Z.relative 2) (f:=fun _=>K.vac)
      aestronglyMeasurable_const (d:=fun x:S×S=>Z.L^2*two x.1 x.2)
      (fun _=>mul_nonneg (sq_nonneg _) (two_nonneg ..)) (by unfold two;fun_prop)
  exact ((packet_int rel_packet).1.comp_snd.smul t).integral_prod_right'

theorem strict (k:S):0<⟪B.act (Z.poisson k) K.vac,Z.average k⟫.re:=by
  let v:=B.act (Z.poisson k) K.vac
  have m:Integrable (fun l=>⟪v,relC l • Z.measured k l⟫) mom:=(Z.relative_integrable k).const_inner _
  have b (l:S):⟪v,relC l • Z.measured k l⟫.re=rel l*⟪v,Z.measured k l⟫.re:=by
    rw [inner_smul_right,relC,Complex.re_ofReal_mul]
  have q (l:S):0<⟪v,Z.measured k l⟫.re:=Z.overlap_strict k l
  have e:(∫ l,⟪v,relC l • Z.measured k l⟫.re ∂mom)=⟪v,Z.average k⟫.re:=by
    rw [average,←integral_inner (Z.relative_integrable k)]
    exact integral_re m
  have d:Integrable (fun l=>⟪v,relC l • Z.measured k l⟫.re) mom:=m.re
  rw [←e,integral_pos_iff_support_of_nonneg (fun l=>by rw [b];exact mul_nonneg (rel_pos l) (q l).le) d]
  refine (mom_open (s:={x|rel x≠0}) (isOpen_ne_fun rel_c continuous_const) ⟨0,by simp [rel_zero]⟩).trans_le (measure_mono ?_)
  intro l h
  rw [Function.mem_support,b]
  exact mul_ne_zero h (q l).ne'


end Local
end UV.Conversion
