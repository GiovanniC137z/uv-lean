import UV.PhotonLimitCutSlide

/-! Unitary transport pinned to the cut. Both charged hopping blocks use the same clock. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.SectorPlane UV.OpticalMoment UV.SlabPhoton.Vacuum
open UV.SlabPhoton
open Magnetic SlabKernel
open scoped ComplexInnerProductSpace
namespace Sew
variable {R σ:ℝ} (hr:1≤R) (hs:0<σ) (B:Background R) (q g c:ℝ)

open private onsitePrimitive onsite_primitive_continuous from UV.ContinueTwoBandFourierSlab

def clock:Phase TwoBandPoint where
  val p:=twoBandOnsiteTransport B.scalarPart q p.1 c p.2
  m:=by
    have a:=onsite_primitive_continuous B.cs
    have b:=a.comp (show Continuous (fun x:TwoBandPoint=>(c,x.2)) by fun_prop)
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (a.sub b)))).measurable
  unit _:=twoBand_onsite_transport_unit ..

theorem clock_mul (t s:ℝ) (x:Spatial):
    (clock B q c).val (t,x)*conj ((clock B q c).val (s,x))=
      twoBandOnsiteTransport B.scalarPart q t s x:=by
  simp only [clock,twoBandOnsiteTransport,←Complex.exp_conj,map_mul,map_neg,map_sub,
    Complex.conj_I,Complex.conj_ofReal,←Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

def gauge (t:ℝ) (x y:Spatial):ℂ:=
  conj ((clock B q c).val (t,x))*
  twoBandPeriodizedHop B.field q g σ (side R) (side R) (side R) t x y*
  (clock B q c).val (t,y)

theorem gauge_m (hp:0<side R) (hs:0<σ):
    Measurable (fun p:ℝ × Spatial × Spatial=>gauge (σ:=σ) B q g c p.1 p.2.1 p.2.2):=
  ((Complex.continuous_conj.measurable.comp
    ((clock B q c).m.comp (measurable_fst.prodMk measurable_snd.fst))).mul
    (twoBand_periodized_hop_measurable B.cf q g hs hp hp hp)).mul
      ((clock B q c).m.comp (measurable_fst.prodMk measurable_snd.snd))

theorem gauge_b (hp:0<side R) (hs:0<σ):
    ∃ C:ℝ,0≤C ∧ ∀ t x y,x∈cube R→y∈cube R→‖gauge (σ:=σ) B q g c t x y‖≤C:=by
  obtain ⟨C,a,b⟩:=twoBand_periodized_hop_bounded B.field q g hs hp hp hp
  refine ⟨C,a,fun t x y u v=>?_⟩
  rw [gauge,norm_mul,norm_mul,Complex.norm_conj,Phase.unit,Phase.unit,mul_one,one_mul]
  exact (b t x y u v).2

end Sew
end UV.PhotonLimit
