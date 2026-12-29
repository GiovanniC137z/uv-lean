import UV.RelativisticFlightVacuumQuadratic

/-! Joint measurability follows from actual representatives. It holds for all radii and displacements even though each L² representative is fixed only almost everywhere. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {cal:Bool} (M:Model cal)
variable {n:ℕ} (u:SpinFrame n)
variable (s:Residual n) (e:ℝ)

theorem op_rep (x:Occupied n):
    ∃ f:(ℝ × Spatial) × Mesh × Waves→ℂ,Measurable f ∧ ∀ r z,
      ⇑(displacementOp M u s e r z x) =ᵐ[dataLaw M] fun y=>f ((r,z),y):=by
  induction x using Finsupp.induction_linear with
  | zero=>
    refine ⟨fun _=>0,measurable_const,fun r z=>?_⟩
    rw [map_zero]
    exact Lp.coeFn_zero ..
  | add x y g h=>
    obtain ⟨f,m,a⟩:=g
    obtain ⟨p,l,b⟩:=h
    refine ⟨fun y=>f y+p y,m.add l,fun r z=>?_⟩
    rw [map_add]
    filter_upwards [Lp.coeFn_add (displacementOp M u s e r z x) (displacementOp M u s e r z y),
      a r z,b r z] with y c d w
    rw [c,Pi.add_apply,d,w]
  | single a c=>
    by_cases k:∃ i,removal s a i
    · obtain ⟨i,t⟩:=k
      let j:Probe n:=(i.mode,a.2)
      let q:=charge s.1 e
      have l:Measurable (fun y:(ℝ × Spatial) × Mesh × Waves=>lossRaw M u q y.1.1 y.1.2 j y.2):=
        ((raw_m M u j).comp measurable_snd).sub (shiftedRaw_m M u q j)
      refine ⟨_,measurable_const (a:=c*Occupation.sign i s.2) |>.mul l,fun r z=>?_⟩
      rw [op_one M u s e r z t]
      exact (Lp.coeFn_smul _ _).trans ((loss_ae M u q r z j).mono fun y h=>by
        rw [Pi.smul_apply,h,smul_eq_mul])
    refine ⟨fun _=>0,measurable_const,fun r z=>?_⟩
    rw [op_off M u s e r z k]
    exact Lp.coeFn_zero ..

theorem overlap_m (x y:Occupied n):
    Measurable (fun t:ℝ × Spatial=>overlap M u s e t.1 t.2 x y):=by
  obtain ⟨f,m,a⟩:=op_rep M u s e x
  obtain ⟨g,l,b⟩:=op_rep M u s e y
  have t:Measurable (fun z=>g z*conj (f z)):=l.mul (continuous_star.measurable.comp m)
  convert (t.stronglyMeasurable.integral_prod_right' (ν:=dataLaw M)).measurable using 1
  funext ⟨r,z⟩
  rw [overlap,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a r z,b r z] with w d c
  rw [RCLike.inner_apply,d,c]

end UV.WilsonForm.FlightVacuum
