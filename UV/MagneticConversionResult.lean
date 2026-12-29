import UV.MagneticConversionClusterOrders
import UV.MagneticConversionProjection

/-! Exact forward cone and connected fixed-order integrability for the same positive conversion square. -/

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

namespace Model
variable [SecondCountableTopology (Lp ℂ 2 μ)] (M:Model K)

/-- The free-coordinate identities are inputs. The interacting graph closure, joint spectral support,
nonzero curl response, contact derivative and spatial integrability are conclusions. -/
theorem replacement_conversion_cone_uv {κ:ℝ} (p:0≤κ):
    M.Spectral κ ∧ (∀ k l:S,0<∫ u,M.Z.projected k l u ∂gaussianReal 0 1) ∧
      Orders M.Z.depth M.pol:=
  ⟨M.exact_spectrum p,M.Z.projected_strict,orders _ _⟩
end Model


end UV.Conversion
