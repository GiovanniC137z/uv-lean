import UV.RelativisticFlightVacuumSymbol

/-! At zero electric charge the lifted Wilson kernel is independent of the photon sample. Its action on each normalized spatial wave recovers the heat channel at that momentum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open UV.FixedShell UV.OpticalMoment.AllStrength UV.OpticalMoment.Clifford
open UV.NeutralTipPair SlabKernel
variable (M:OpticalMoment.Model) {n:ℕ} (u:SpinFrame n)

variable (r:ℝ) (w:Waves)
def kernel0:=spatial M 0 r (connection M (r,w))

theorem field_free (a b:Mesh):
    (kernel0 M r w).val a b=M.spatialStep (Band.fixed M r) noField 0 M.T a b:=by
  rw [kernel0,spatial_exact]
  simp only [spatialStep,matrixLift,oneImage,zero_mul]

theorem kernel_wave (hr:r∈interval) (k:OpticalMoment.Site) {x:Spatial} (hx:x∈M.cell) (a b:Slot):
    (∫ y,(kernel0 M r w).val (x,a) (y,b)*M.placeWave k y ∂M.cellLaw)=
      M.placeWave k x * bare M r (M.momentum k) a b:=by
  have t:M.T∈Icc (0:ℝ) M.T:=⟨M.ht.le,le_rfl⟩
  have v:(Band.fixed M r).val M.T=r:=if_pos hr
  simp_rw [field_free]
  rcases M.E.slots with h|h
  · rw [M.scalar_mode h (Band.fixed M r) t k hx a b,v,bare,if_pos h]
  rw [M.spin_mode h (Band.fixed M r) t k hx a b,v,bare,if_neg (by rw [h];decide)]

theorem slot_split (K:Bounded Mesh) (v:Mode n) (x:Mesh):
    (∫ y,K.val x y * modeVec M u v y ∂M.meshLaw)=
    ∑ b:Slot,(∫ y,K.val x (y,b)*M.placeWave v.2 y ∂M.cellLaw) /
      (√M.cellSize:ℂ)*u v.1 b:=by
  have a:Integrable (fun y=>K.val x y*modeFn M u v y) M.meshLaw:=by
    refine (L2.integrable_inner (𝕜:=ℂ) (row M.meshLaw K x) (modeVec M u v)).congr ?_
    filter_upwards [(mode_mem M u v).coeFn_toLp,row_coe M.meshLaw K x] with y e l
    rw [RCLike.inner_apply,l,modeVec,e,starRingEnd_self_apply,mul_comm]
  have h:(fun y=>K.val x y * modeVec M u v y)=ᵐ[M.meshLaw] fun y=>K.val x y * modeFn M u v y:=by
    filter_upwards [(mode_mem M u v).coeFn_toLp] with y e
    rw [modeVec,e]
  rw [integral_congr_ae h,integral_prod_symm _ a,integral_count]
  refine Finset.sum_congr rfl fun b _=>?_
  simp only [modeFn,basisTone,←mul_assoc,←mul_div_assoc,integral_mul_const,integral_div]

theorem mode_action (hr:r∈interval) (v:Mode n) {x:Spatial} (hx:x∈M.cell) (a:Slot):
    (∫ y,(kernel0 M r w).val (x,a) y*modeVec M u v y ∂M.meshLaw)=
    basisTone M v.2 x*(∑ b,bare M r (M.momentum v.2) a b*u v.1 b):=by
  rw [slot_split,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _=>?_
  rw [kernel_wave M r w hr v.2 hx a b,basisTone]
  ring

end UV.WilsonForm.FlightVacuum
