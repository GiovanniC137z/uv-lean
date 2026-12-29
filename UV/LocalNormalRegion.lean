import UV.LocalNormalJointLimit

/-! A finite convex spatial region, including open and closed cubes of any size. All constants below are independent of its shape. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field


structure Region where
  set:Set S
  measurable:MeasurableSet set
  bound:volume set≠⊤
  convex:Convex ℝ set

namespace Region
variable (D:Region)

def μ:Measure S:=volume.restrict D.set

instance finite:IsFiniteMeasure D.μ:=isFiniteMeasure_restrict.mpr D.bound
def V:ℝ:=volume.real D.set

theorem xpos:0≤D.V:=measureReal_nonneg
theorem mass:D.μ.real univ=D.V:=by simp [Measure.real,μ,V]

theorem midpoint {x y:S} (a:x∈D.set) (b:y∈D.set):
    (1/2:ℝ) • (x+y)∈D.set:=by
  rw [smul_add]
  exact D.convex a b (by norm_num) (by norm_num) (by norm_num)

theorem integral_bound {f:S→ℝ} (p:∀ x,0≤f x) (h:Integrable f):
    (∫ x,f x ∂D.μ)≤∫ x,f x:=
  integral_mono_measure Measure.restrict_le_self (ae_of_all _ p) h
end Region


end UV.LocalNormal
