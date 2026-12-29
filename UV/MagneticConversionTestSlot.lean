import UV.MagneticConversionCurl
import UV.MagneticConversionClassical

/-! An external curl leg is a measured classical field. It has no unobserved relative or polarization label once the curl is specified. -/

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


abbrev onePoint:Measure Unit:=Measure.dirac ()

def leg:Channel onePoint where
  d x:=Z.photonD x.1
  dm:=Z.photon_m.comp measurable_fst
  dn x:=Z.photon_nn x.1
  hit _:=1
  hm:=measurable_const
  b _:=1
  mass:=memLp_const _
  C:=(3+Z.L⁻¹)^2
  cp:=by positivity
  major:=by
    rintro ⟨k,_⟩
    dsimp only
    rw [norm_one,norm_one,mul_one,tail,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
    refine (pow_le_pow_left₀ (by positivity)
      ((show 1+‖k‖≤3+‖k‖ by linarith).trans (boost Z.length (norm_nonneg k))) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (le_add_of_nonneg_right (Z.photon_nn k)) (by decide)) (by positivity)

def input (f:S→ℂ) (v:X) (x:S×Unit):=f x.1 • v

theorem input_packet {f:S→ℂ} (p:Packet f) (v:X): Z.leg.packet (input f v):=by
  obtain ⟨r,g,h⟩:=p.2.isCompact.isBounded.subset_closedBall_lt 0 (0:S)
  have t:MemLp (fun _ :Unit=>(1:ℝ)) 2 onePoint:=memLp_const _
  have m:MemLp (fun x:S×Unit=>‖f x.1‖) 2 (mom.prod onePoint):=by
    simpa only [mul_one] using (product_size (packet_mem p).norm t).1
  refine ⟨m.of_le_mul (c:=‖v‖) ((packet_mem p).1.comp_fst.smul aestronglyMeasurable_const) ?_,
    Z.L*r,mul_nonneg Z.length.le g.le,?_⟩
  · filter_upwards with x
    rw [input,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_comm]
  intro x e
  have b:f x.1≠0:=fun k=>e (by simp [input,k])
  have y:‖x.1‖≤r:=by simpa using Metric.mem_closedBall.mp (h (subset_tsupport f b))
  exact mul_le_mul_of_nonneg_left y Z.length.le


end Local
end UV.Conversion
