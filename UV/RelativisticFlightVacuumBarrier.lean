import UV.RelativisticFlightVacuumAngular
import UV.OpticalEndpointFormEigenstates

/-! The angular barrier uses the actual Fourier integer of each occupied configuration. It is a positive diagonal term with bounded columns on the compactly supported radial core. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable (d:Chart) (l j:ℤ) {n:ℕ}

def angularPrice (a:fibres n):ℝ:=(winding l j a.1:ℝ)^2

def centrifugal (n:ℕ):Form (Occupied n):=fun r x y=>
  ((1/d.f r^2:ℝ):ℂ)*level (angularPrice l j) x y

theorem centrifugal_reg (n:ℕ):Regular (embed (fibres n)) (centrifugal d l j n):=by
  let g:=fun r=>1/d.f r^2
  have a:Measurable g:=measurable_const.div (d.m.pow_const _)
  have b:ContinuousOn g interval:=continuousOn_const.div
    (d.c.continuousOn.pow 2) (fun _ h=>(pow_pos (d.pos h) _).ne')
  refine ⟨fun r=>(level_pair _).times (g r),fun x y=>a.complex_ofReal.mul measurable_const,?_,?_⟩
  · intro y K h k
    obtain ⟨A,w⟩:=h.exists_bound_of_continuousOn (b.mono k)
    let v:=weighted (angularPrice l j) y
    refine ⟨max A 0*‖v‖,by positivity,fun x r hr=>?_⟩
    rw [centrifugal,norm_mul,Complex.norm_real,mul_assoc,mul_comm ‖v‖]
    exact mul_le_mul ((w r hr).trans (le_max_left ..)) (norm_inner_le_norm ..)
      (norm_nonneg _) (le_max_right ..)
  intro r _ x
  rw [centrifugal,Complex.re_ofReal_mul,level_diag]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem centrifugal_exact (r:ℝ) (x:Occupied n):
    (centrifugal d l j n r x x).re=∑ a∈x.support,
      Band.angular d (winding l j a.1) r * ‖x a‖^2:=by
  rw [centrifugal,Complex.re_ofReal_mul,level_diag,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _=>?_
  unfold angularPrice Band.angular;ring

theorem centrifugal_admissible (n:ℕ):
    Admissible (Decay.entrance d n) (d.potential (centrifugal d l j n)):=by
  have a:=centrifugal_reg d l j n
  have k:=d.potential_pair a.fibre
  have b (x:C (Occupied n)):0≤(d.potential (centrifugal d l j n) x x).re:=by
    rw [d.potential_re a.fibre]
    exact integral_nonneg_of_ae (radial_ae.mono fun r h=>mul_nonneg (d.pos h).le (a.2.2.2 r h _))
  exact exhaust k b fun y=>⟨_,k,fun x=>⟨b x,le_rfl⟩,by linarith [b y],
    d.potential_column a.fibre a.2.2.1 y⟩

end UV.WilsonForm.FlightVacuum
