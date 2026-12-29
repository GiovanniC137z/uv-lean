import UV.MagneticConversionClusterTranslation

/-! Vacuum matrix element in the same single-coordinate law used by the multipoint clusters. -/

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
open Cluster

namespace Local
variable (Z:Local K)

def depth:Depth:=⟨Z.L,Z.length,Z.δ,Z.power⟩

def projected (k l:S) (u:ℝ):ℝ:=Real.exp (-(Z.depth.w u)*‖k‖-
  (Z.depth.w u)^2*(‖k-l‖^2+‖l‖^2))

theorem actual_projection (k l:S):
    ⟪B.act (Z.poisson k) K.vac,B.act (Z.heatPair k l) K.vac⟫.re=
    ∫ u,Z.projected k l u ∂gaussianReal 0 1:=by
  have h:Measurable (Z.projected k l):=by unfold projected Depth.w;fun_prop
  rw [Z.overlap_int,←Z.law.map_eq,integral_map Z.law.measurable.aemeasurable
    h.aestronglyMeasurable]
  rfl

theorem projected_strict (k l:S):
    0<∫ u,Z.projected k l u ∂gaussianReal 0 1:=by
  rw [←Z.actual_projection]
  exact Z.overlap_strict k l

theorem conversion_weights (k l:S) (u:ℝ):
    Z.depth.attenuation 1 ‖k‖ u *
    (Z.depth.attenuation 2 ‖k-l‖ u * Z.depth.attenuation 2 ‖l‖ u)=
      Z.projected k l u:=by
  simp only [Depth.attenuation,projected,←Real.exp_add]
  congr 1;ring
end Local


end UV.Conversion
