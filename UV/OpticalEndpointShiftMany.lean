import UV.OpticalEndpointShiftRingCuts
import UV.OpticalEndpointShiftWords

/-! Attach an arbitrary number of unmarked cycles before a single joint Fourier transformation. The same angular factor applies to all the retained and extra time ends. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model false)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Product.Ports
variable {n d:ℕ}

def closedCycles (D:BundleGap) (k:D.Sector) (p:M.Path) (P:Ports d)
    (f:Rings n × Plane (d+n)→Moves) (z:Rings n) (ξ:Plane (d+n)) :=
  ringCost z * (P.add (M.ringPorts p z)).transform M.T
    (fun y=>M.historyWeight D k p (f (z,y))) ξ

theorem cycles_sewn (D:BundleGap) (k:D.Sector) (hb:M.E.b=0) (p:M.Path)
    (P:Ports d) (b:P.valid) {f:Rings n × Plane (d+n)→Moves} (m:Measurable f) (z:Rings n) :
    let Q:=P.add (M.ringPorts p z)
    let W:=fun y=>M.historyWeight D k p (f (z,y))
    Integrable (M.closedCycles D k p P f z) ∧
    (∫ ξ,M.closedCycles D k p P f z ξ)=
      ringCost z * ∫ y,Q.admission W y*Q.exitSide y ∂seamCubeMeasure (d+n) M.slab ∧
    (∫⁻ ξ,‖M.closedCycles D k p P f z ξ‖ₑ)≤
      ENNReal.ofReal (P.cost M.T)*ENNReal.ofReal (M.ringPrice p z) := by
  intro Q W
  have q:Q.valid:=b.add (M.ring_valid hb p z)
  have a:Measurable W:=M.history_m D k measurable_const (m.comp measurable_prodMk_left)
  obtain ⟨u,v,w⟩:=transform_integral q M.ht a (fun y=>M.history_bound D k p _)
  refine ⟨u.const_mul _,(integral_const_mul _ _).trans (congrArg (ringCost z*·) v),?_⟩
  simp only [closedCycles,enorm_mul]
  rw [lintegral_const_mul' _ _ enorm_ne_top]
  refine (mul_le_mul' le_rfl w).trans ?_
  rw [←ofReal_norm,←ENNReal.ofReal_mul (norm_nonneg _),
      ←ENNReal.ofReal_mul (P.cost_nn _),show Q=P.add (M.ringPorts p z) from rfl,add_price,mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (M.ring_payment hb p z) (P.cost_nn _))

theorem cycles_m {Ω:Type} [MeasurableSpace Ω] (D:BundleGap) (k:D.Sector)
    {p:Ω→M.Path} {P:Ω→Ports d} {f:Ω→Rings n × Plane (d+n)→Moves}
    {z:Ω→Rings n} {ξ:Ω→Plane (d+n)} (a:Measurable p) (g:regular P)
    (m:Measurable (Function.uncurry f)) (b:Measurable z) (h:Measurable ξ) :
    Measurable (fun x=>M.closedCycles D k (p x) (P x) (f x) (z x) (ξ x)) := by
  have e:Measurable (fun x:Ω × Plane (d+n)=>f x.1 (z x.1,x.2)) :=
    m.comp (f:=fun x:Ω × Plane (d+n)=>(x.1,z x.1,x.2))
      (measurable_fst.prodMk ((b.comp measurable_fst).prodMk measurable_snd))
  exact ((ringCost_m n).comp b).mul ((g.add (M.ring_regular a b)).fourier M.T
    (W:=fun x y=>M.historyWeight D k (p x) (f x (z x,y)))
    (M.history_m D k (a.comp measurable_fst) e) h)

end Model

end UV.OpticalMoment
