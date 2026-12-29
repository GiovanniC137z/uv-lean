import UV.RelativisticFlightVacuumIntegral

/-! On each residual configuration the small-jump approximants have bounded columns. Their limit is the entire magnetic form, including arbitrarily small displacements. -/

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

variable (h:unitFrame u)
include h

theorem slot_columns (N:ℕ):
    Columns (embed (fibres n)) (slot M u s e (trim N)):=by
  intro y _ _ _
  let c:=4*‖embed _ y‖
  have a:0≤c:=by unfold c;positivity
  have t:=trim_int M.hm N
  refine ⟨(∫ z,(trim N).val z ∂levy M.m)*c,
    mul_nonneg (integral_nonneg (trim N).nn) a,fun x r _=>?_⟩
  refine (norm_integral_le_of_norm_le (t.mul_const (c*‖embed _ x‖)) ?_).trans_eq ?_
  · filter_upwards with z
    rw [element,norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg ((trim N).nn z) zero_le_two)]
    exact mul_le_mul (by linarith [(trim N).nn z]) (overlap_column M u s e h r z x y)
      (norm_nonneg _) ((trim N).nn z)
  rw [integral_mul_const,←mul_assoc]

theorem slot_positive (w:Weight) (r:ℝ) (x:Occupied n):
    0≤(slot M u s e w r x x).re ∧ (slot M u s e w r x x).re≤(slot M u s e all r x x).re:=by
  have i:=element_int M u s e w h r x x
  have j:=element_int M u s e all h r x x
  have eq (p:Weight):(slot M u s e p r x x).re=∫ z,(element M u s e p r z x x).re ∂levy M.m:=
    (integral_re (element_int M u s e p h r x x)).symm
  simp only [eq]
  constructor
  · apply integral_nonneg
    intro z
    change 0≤(element M u s e w r z x x).re
    rw [element_pos]
    exact mul_nonneg (div_nonneg (w.nn _) zero_le_two) (sq_nonneg _)
  apply integral_mono i.re j.re
  intro z
  change (element M u s e w r z x x).re≤(element M u s e all r z x x).re
  rw [element_pos,element_pos]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (w.le z) zero_le_two) (sq_nonneg _)

theorem slot_limit (r:ℝ) (x y:Occupied n):
    Tendsto (fun N=>slot M u s e (trim N) r x y) atTop (𝓝 (slot M u s e all r x y)):=by
  obtain ⟨A,_,b⟩:=overlap_bound M u s e h r x y
  apply tendsto_integral_of_dominated_convergence _
    (fun N=>(element_int M u s e (trim N) h r x y).aestronglyMeasurable)
    ((square_int M.hm).const_mul A)
    (fun N=>.of_forall fun z=>(element_le M u s e (trim N) r z x y).trans (b r le_rfl z))
  filter_upwards with z
  apply tendsto_const_nhds.congr'
  by_cases f:z=0
  · have a:=b r le_rfl z
    rw [f,norm_zero,zero_pow (by decide:2≠0),mul_zero,norm_le_zero_iff] at a
    simp only [f,element,a,mul_zero,EventuallyEq.rfl]
  filter_upwards [trim_limit f] with N l
  rw [element,element,l];rfl

end UV.WilsonForm.FlightVacuum
