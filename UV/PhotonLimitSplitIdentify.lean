import UV.PhotonLimitSplitProfiles

/-! Pathwise identity for each truncated pair, followed by joint measurability in the path and all three Gaussian fields. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 190000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join
variable {R:ℝ} (hr:0<R) (a c:ℝ) (d:Panel) (z:Triple)

theorem link_eval (w:Wind) (x y:Step):
    link (scenery hr a c d z) w x y=
      ∑ i:d.1,∑ j:Port,listen d z i j (edge hr a c w x y i j):=by
  let p:=push R w x y
  change (∫ t in x.1..y.1,∑ r,scalarLine R a c d z r (t,x.2))+
    (∫ t in (0:ℝ)..1,(∑ l,vectorLine hr a c d z l (y.1,x.2+t • p)) p)=_
  have h (r:Bool):IntervalIntegrable (fun t=>scalarLine R a c d z r (t,x.2))
      volume x.1 y.1:=
    ((scalar_ok a c d z R r).comp (continuous_id.prodMk continuous_const)).intervalIntegrable ..
  have b (l:Ray):IntervalIntegrable (fun t:ℝ=>vectorLine hr a c d z l (y.1,x.2+t • p) p)
      volume 0 1:=by
    apply Continuous.intervalIntegrable
    have e:=vector_ok hr a c d z l
    fun_prop
  simp only [ContinuousLinearMap.sum_apply]
  rw [intervalIntegral.integral_finset_sum (fun r _=>h r),
    intervalIntegral.integral_finset_sum (fun l _=>b l)]
  dsimp only [p]
  simp only [vertical_edge hr a c d z w x y,horizontal_edge hr a c d z w x y]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=Ray)),←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _=>(port_sum (fun j=>listen d z i j (edge hr a c w x y i j))).symm

theorem charge_eval (n:ℕ) {k:ℕ} (P:Vacuum.Path k):
    charge (scenery hr a c (panels n) z) P=emit n (path hr a c P) z:=by
  rw [path,emit_sum]
  simp only [charge,line,link_eval,screen]

open TopologicalSpace in
theorem separate {X Y:Type} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [MetrizableSpace Y] [SecondCountableTopology Y] [OpensMeasurableSpace Y]
    (f:Y→X→ℝ) (t:∀ x,Continuous fun y=>f y x) (e:∀ y,Measurable (f y)):
    Measurable (fun p:X × Y=>f p.2 p.1):=
  (measurable_uncurry_of_continuous_of_measurable (u:=f) t e).comp measurable_swap

theorem charge_joint (n k:ℕ):Measurable (fun p:Vacuum.Path k × Triple=>
    emit n (path hr a c p.1) p.2):=by
  let f:=fun z:Triple=>fun P:Vacuum.Path k=>emit n (path hr a c P) z
  have h (P:Vacuum.Path k):Continuous (fun z=>f z P):=by
    unfold f emit SlabPhoton.cylinder
    fun_prop
  have e (z:Triple):Measurable (f z):=by
    unfold f
    simp_rw [←charge_eval]
    exact charge_meas (scenery hr a c (panels n) z) (2*k+2)
  exact separate f h e

end Join
end UV.PhotonLimit
