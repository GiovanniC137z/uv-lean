import UV.RelativisticFlightVacuumLevy

/-! Absolute convergence of the covariant jump form on all finite occupation tests and local boundedness on the radial core. The factor one half is kept in the integrand. -/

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
open UV.Flight

variable (w:Weight)
def element (r:ℝ) (z:Spatial) (x y:Occupied n):ℂ:=
  ((w.val z/2:ℝ):ℂ)*overlap M u s e r z x y

def slot :Form (Occupied n):=fun r x y=>∫ z,element M u s e w r z x y ∂levy M.m

theorem element_m (x y:Occupied n):
    Measurable (fun a:ℝ × Spatial=>element M u s e w a.1 a.2 x y):=
  ((w.m.comp measurable_snd).div_const _).complex_ofReal.mul (overlap_m M u s e x y)

theorem element_pair (r:ℝ) (z:Spatial):Pairing (element M u s e w r z):=
  (Pairing.pull (displacementOp M u s e r z)).times (w.val z/2)

theorem element_pos (r:ℝ) (z:Spatial) (x:Occupied n):
    (element M u s e w r z x x).re=w.val z/2*‖displacementOp M u s e r z x‖^2:=by
  rw [element,Complex.re_ofReal_mul,norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

theorem element_le (r:ℝ) (z:Spatial) (x y:Occupied n):
    ‖element M u s e w r z x y‖≤‖overlap M u s e r z x y‖:=by
  rw [element,norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (w.nn z) zero_le_two)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [w.le z])

variable (h:unitFrame u)
include h
theorem element_int (r:ℝ) (x y:Occupied n):
    Integrable (fun z=>element M u s e w r z x y) (levy M.m):=by
  obtain ⟨A,_,b⟩:=overlap_bound M u s e h r x y
  exact ((square_int M.hm).const_mul A).mono'
    ((element_m M u s e w x y).comp measurable_prodMk_left).aestronglyMeasurable
    (.of_forall fun z=>(element_le M u s e w r z x y).trans (b r le_rfl z))

theorem slot_fibre:Fibre (slot M u s e w):=by
  haveI:SFinite (levy M.m):=by unfold levy;infer_instance
  refine ⟨fun r=>?_,fun x y=>
    ((element_m M u s e w x y).stronglyMeasurable.integral_prod_right' (ν:=levy M.m)).measurable,?_⟩
  · have k:=element_int M u s e w h r
    have v:=element_pair M u s e w r
    unfold slot
    refine ⟨fun x y=>?_,fun x y z=>?_,fun x y c=>?_⟩
    · rw [←integral_conj];exact integral_congr_ae (.of_forall fun z=>(v z).swap x y)
    · rw [←integral_add (k ..) (k ..)]
      exact integral_congr_ae (.of_forall fun d=>(v d).add x y z)
    rw [←integral_const_mul]
    exact integral_congr_ae (.of_forall fun z=>(v z).scale x y c)
  intro x y K a l
  obtain ⟨t,d⟩:=lower_radius M K a l
  obtain ⟨A,_,b⟩:=overlap_bound M u s e h t x y
  exact ⟨_,fun r hr=>norm_integral_le_of_norm_le ((square_int M.hm).const_mul A)
    (.of_forall fun z=>(element_le M u s e w r z x y).trans (b r (d r hr) z))⟩

end UV.WilsonForm.FlightVacuum
