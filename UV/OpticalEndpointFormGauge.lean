import UV.OpticalEndpointFormCoordinate
import UV.OpticalEndpointOrderedGauge

/-! A single realization of all equal-time Maxwell chord phases. Exact reversal holds everywhere and antisymmetrization leaves the Gaussian amplitudes unchanged almost surely. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
namespace Band
variable {cal:Bool} (M:Model cal)

def sample (u:ℝ×Waves) (a:Address) (n:LiftIndex):ℝ:=(process M n).choose ((u.1,a),u.2)
def dose (u:ℝ×Waves) (a:Address) (n:LiftIndex):ℝ:=
  (sample M u a n-sample M u (backAddress a) (-n))/2
theorem dose_m (n:LiftIndex) :
    Measurable (fun z:(ℝ×Waves)×Address=>dose M z.1 z.2 n):=by
  have m (i:LiftIndex):=(process M i).choose_spec.1
  have h:Measurable backAddress:=measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
  exact (((m n).comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)).sub
    ((m (-n)).comp ((measurable_fst.fst.prodMk ((h.comp measurable_snd))).prodMk measurable_fst.snd))).div_const _

def connection (u:ℝ×Waves):Flux where
  dose:=dose M u
  m n:=(dose_m M n).comp (f:=fun a=>(u,a)) (measurable_const.prodMk measurable_id)
  rev _ _ _ _:=by simp only [dose,backAddress,neg_neg];ring

theorem connection_m:flux_m (connection M):=dose_m M

theorem connection_ae (r:ℝ) (a:Address) (n:LiftIndex):
    (fun x=>(connection M (r,x)).dose a n) =ᵐ[white MaxwellMode]
      (fieldVar unitBasis (lineVector M r a n):Waves→ℝ):=by
  obtain ⟨t,x,y⟩:=a
  have h:=(process M n).choose_spec.2 (r,t,x,y)
  have k:=(process M (-n)).choose_spec.2 (r,t,y,x)
  simp only [vector_rev,field_minus] at k
  filter_upwards [h,k,Lp.coeFn_neg (fieldVar unitBasis (lineVector M r (t,x,y) n))] with ξ u v b
  simp only [connection,dose,sample,backAddress,←u,←v,b,Pi.neg_apply]
  ring

theorem connection_law (r:ℝ) (a:Address) (n:LiftIndex) (q:ℝ):
    (∫ x,UV.SlabPhoton.Vacuum.character (q*(connection M (r,x)).dose a n) ∂white MaxwellMode)=
      Complex.exp ((-(q^2*‖lineVector M r a n‖^2)/2:ℝ):ℂ):=by
  rw [←field_character unitBasis]
  apply integral_congr_ae
  filter_upwards [connection_ae M r a n] with x h
  rw [h]

end Band

end UV.WilsonForm
