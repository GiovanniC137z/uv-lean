import UV.PhotonLimitSplitBackground

/-! Both line integrals in the window equal their evaluations on the coupled currents. The temporal integral is oriented from departure to arrival. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join
variable {R:ℝ} (hr:0<R) (a c:ℝ) (d:Panel) (z:Triple)

theorem scalar_profile (x:Spatial) (t:ℝ) (r:Bool):
    (∫ b in c..t,scalarLine R a c d z r (b,x))=
      ∑ i:d.1,unitMass R * part r (harmonic R i x*(gain R a i /freq R i:ℝ)) *
        listen d z i (scalar r) (node (freq_pos hr i) c t none):=by
  simp only [scalarLine,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finset_sum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_mul_const,scalar_integral d z i c r (freq_pos hr i)]
    ring
  exact fun i _=>((scalar_continuous d z i (scalar r) c).mul continuous_const).intervalIntegrable ..

theorem vertical_edge (w:Wind) (x y:Step) (r:Bool):
    (∫ b in x.1..y.1,scalarLine R a c d z r (b,x.2))=
      ∑ i:d.1,listen d z i (scalar r) (edge hr a c w x y i (scalar r)):=by
  have m:Continuous (fun t=>scalarLine R a c d z r (t,x.2)):=
    (scalar_ok a c d z R r).comp (continuous_id.prodMk continuous_const)
  rw [←intervalIntegral.integral_interval_sub_left
      (m.intervalIntegrable (μ:=volume) c y.1) (m.intervalIntegrable (μ:=volume) c x.1),
    scalar_profile hr,scalar_profile hr,←Finset.sum_sub_distrib]
  simp only [edge,scalar,map_smul,map_sub,smul_eq_mul,mul_sub]

theorem horizontal_edge (w:Wind) (x y:Step) (l:Ray):
    let p:=push R w x y
    (∫ b in (0:ℝ)..1,vectorLine hr a c d z l (y.1,x.2+b • p) p)=
      ∑ i:d.1,listen d z i (ray l) (edge hr a c w x y i (ray l)):=by
  intro p
  simp only [vectorLine,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,smul_eq_mul,
    intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
      edge,ray,Vacuum.mean,along,Finset.mul_sum,map_smul,smul_eq_mul,vectorAt,p]
    exact Finset.sum_congr rfl fun _ _=>by ring
  intro i _
  exact ((continuous_const.mul (along_tangent x p i R l.1)).mul continuous_const).intervalIntegrable ..

end Join
end UV.PhotonLimit
