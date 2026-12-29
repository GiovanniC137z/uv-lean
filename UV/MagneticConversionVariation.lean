import UV.MagneticConversionContact

/-! The magnetic variation uses the same shift in the annihilation row and its adjoint. Its vacuum current is obtained by an actual real derivative, including the factor κ. -/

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
namespace Model
variable (M:Model K)


theorem quadratic (z w:ℂ) (x:ℝ):
    HasDerivAt (fun t:ℝ=>(t:ℂ)*z+(t:ℂ)^2*w) (z+2*x*w) x:=by
  have e:= (hasDerivAt_id' x).ofReal_comp
  simpa [Pi.pow_apply] using ((e.mul_const z).add ((e.pow 2).mul_const w))

variable [SecondCountableTopology (Lp ℂ 2 μ)]
theorem variations {f:VectorPacket} (p:∀ i,Packet (f i)) (κ:ℝ) {v:X} (h:v∈K.D):
    HasDerivAt (M.element κ f v) (M.matter.Response M.light (M.external f) κ v) 0 ∧
    HasDerivAt (deriv (M.element κ f v)) (2*M.contact κ f v) 0:=by
  rw [funext (M.response_eq p κ h)]
  let R:=M.matter.Response M.light (M.external f) κ v
  let W:=M.contact κ f v
  have z:deriv (fun t:ℝ=>(t:ℂ)*R+(t:ℂ)^2*W)=(fun x:ℝ=>R+2*x*W):=
    funext fun x=>(quadratic R W x).deriv
  constructor
  · simpa using quadratic R W 0
  rw [z]
  have e:=(hasDerivAt_id' (0:ℝ)).ofReal_comp
  simpa using (((e.const_mul (2:ℂ)).mul_const W).const_add R)


end Model
end UV.Conversion
