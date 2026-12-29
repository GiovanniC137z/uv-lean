import UV.RelativisticFlightVacuumExhaust
import UV.RelativisticFlightVacuumSum

/-! The full radial jump form on one residual configuration. The truncation is taken to the limit in the diagonal form, with the radial core itself providing the majorant. -/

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

variable (d:Chart) (h:unitFrame u)
def piece (w:Weight):=d.potential (slot M u s e w)
def integrand (w:Weight) (x:C (Occupied n)) (r:ℝ):=
  d.f r*(slot M u s e w r (x.val r) (x.val r)).re

theorem ordered (w:Weight) (x:C (Occupied n)) {r:ℝ} (b:r∈interval) (h:unitFrame u):
    0≤ integrand M u s e d w x r ∧ integrand M u s e d w x r≤ integrand M u s e d all x r:=by
  obtain ⟨p,q⟩:=slot_positive M u s e h w r (x.val r)
  exact ⟨mul_nonneg (d.pos b).le p,mul_le_mul_of_nonneg_left q (d.pos b).le⟩

include h
theorem radial_int (w:Weight) (x:C (Occupied n)):
    Integrable (integrand M u s e d w x) dr:=by
  have a:=d.insert_int (slot_fibre M u s e w h) x x
  refine a.re.congr (.of_forall fun r=>?_)
  exact Complex.re_ofReal_mul ..

theorem piece_ordered (w:Weight) (x:C (Occupied n)):
    0≤(piece M u s e d w x x).re ∧ (piece M u s e d w x x).re≤(piece M u s e d all x x).re:=by
  rw [piece,piece,d.potential_re (slot_fibre M u s e w h),d.potential_re (slot_fibre M u s e all h)]
  have a:=radial_ae.mono fun _ b=>ordered M u s e d w x b h
  exact ⟨integral_nonneg_of_ae (a.mono fun _ w=>w.1),
    integral_mono_ae (radial_int M u s e d h w x) (radial_int M u s e d h all x)
      (a.mono fun _ w=>w.2)⟩

theorem radial_limit (x:C (Occupied n)):
    Tendsto (fun N=>(piece M u s e d (trim N) x x).re) atTop (𝓝 (piece M u s e d all x x).re):=by
  have a (w:Weight):(piece M u s e d w x x).re=∫ r,integrand M u s e d w x r ∂dr:=
    d.potential_re (slot_fibre M u s e w h) x
  simp only [a]
  apply tendsto_integral_of_dominated_convergence _
    (fun N=>(radial_int M u s e d h (trim N) x).aestronglyMeasurable)
    (radial_int M u s e d h all x)
  · intro N
    filter_upwards [radial_ae] with r hr
    obtain ⟨b,c⟩:=ordered M u s e d (trim N) x hr h
    exact (Real.norm_of_nonneg b).trans_le c
  filter_upwards with r
  exact tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp
    (slot_limit M u s e h r (x.val r) (x.val r)))

theorem piece_admissible :
    Admissible (d.lift (embed (fibres n))) (piece M u s e d all):=by
  refine exhaust (d.potential_pair (slot_fibre M u s e all h))
    (fun x=>(piece_ordered M u s e d h all x).1) (fun y=>?_)
  obtain ⟨N,hN⟩:∃ N,(piece M u s e d all y y).re≤2*(piece M u s e d (trim N) y y).re:=by
    rcases (piece_ordered M u s e d h all y).1.eq_or_lt with k|k
    · exact ⟨0,by rw [←k];exact mul_nonneg zero_le_two (piece_ordered M u s e d h (trim 0) y).1⟩
    obtain ⟨N,a⟩:=((radial_limit M u s e d h y).eventually
      (Ioi_mem_nhds (half_lt_self k))).exists
    change (piece M u s e d all y y).re/2<(piece M u s e d (trim N) y y).re at a
    exact ⟨N,by linarith⟩
  have b:=slot_fibre M u s e (trim N) h
  exact ⟨_,d.potential_pair b,piece_ordered M u s e d h (trim N),hN,
    d.potential_column b (slot_columns M u s e h N) y⟩

end UV.WilsonForm.FlightVacuum
