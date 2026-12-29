import UV.ZeroKuboPeriod
import UV.ZeroThermalNative
import UV.ZeroWilsonSymmetry

/-! The spin action intertwines every derivative of the massive heat-link symbol. The two unit polarizations are transported in the same sector plane. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks UV.RelativeSoft
open UV.FurtherCurvatureShell UV.ThermalTrace UV.MarkedRay
open scoped Matrix.Norms.L2Operator ContDiff Classical
namespace Soft
local notation "V" => OSFourSpace
variable {m a:ℝ} (hm:0<m) (ha:0<a)
variable {L:Motion} (S:SpinAction L)

theorem rotate_kinetic (a:ℝ) (k:V):rotate S (kinetic a k)=kinetic a (L k):=by
  have c (x:V):compressedCliffordVertex x=Complex.I • diracSlash x:=rfl
  simp only [kinetic,c,L.norm_map,←Complex.coe_smul,map_smul,rotate_slash]

theorem rotate_derivative (a:ℝ) (n:ℕ) (k:V) (v:Fin n→V):
    rotate S (iteratedFDeriv ℝ n (kinetic a) k v)=
      iteratedFDeriv ℝ n (kinetic a) (L k) (fun i=>L (v i)):=by
  let R:DiracMatrix→L[ℝ]DiracMatrix:=(rotate S).toContinuousLinearMap.restrictScalars ℝ
  let T:=L.toContinuousLinearEquiv.toContinuousLinearMap
  have e:R ∘ kinetic a=kinetic a ∘ T:=funext fun x=>rotate_kinetic S a x
  have h:=contDiff_infty.mp (kinetic_smooth a) n
  have p:=congrArg (fun f:V→DiracMatrix=>iteratedFDeriv ℝ n f k v) e
  dsimp only at p
  rw [R.iteratedFDeriv_comp_left h.contDiffAt le_rfl,
    T.iteratedFDeriv_comp_right h k le_rfl] at p
  exact p

include hm in
theorem rotate_heat_leg (a:ℝ) (k:V):rotate S (propagator m a k)=propagator m a (L k):=by
  simp only [heat_leg hm,freeDiracPropagator,freeDiracNumerator,map_add,map_smul,rotate_one,
    rotate_slash,L.norm_map,norm_smul]

end Soft
end UV.HeatBulk
