import UV.OpticalEndpointShiftIntegrand
import UV.OpticalEndpointShiftPositive

/-! The absolute integral is bounded uniformly in the incoming angular label and the output displacement. No ordering or independence of the angular histories is assumed. -/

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


variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
    {n d:ℕ} {l r:List (Fin n)} {ν:Measure Y}
    {F:M.Base X n × Y→ℂ} {P:M.Base X n × Y→Ports d}
    {f:∀ m:ℕ,M.Input X Y n × Extra d m→Moves}

variable [SFinite ν] (μ:Measure X) [IsFiniteMeasure μ]

theorem every_sf (small:2*|M.g|<M.m) : SFinite (M.everyLaw n d μ ν) := by
  letI:∀ a,SFinite (M.extraLaw d a):=M.extra_sf small d
  exact Series.aggregate_sf _ _

omit [SFinite ν] in
theorem changing_sectors (hb:M.E.b=0) (small:2*|M.g|<M.m)
    (g:M.Staged l r ν F P) (u:exactList l) (z:exactList r)
    (m:∀ a,Measurable (f a)) (D:BundleGap) :
    D.BoundedFibres (M.collected F P f D) (M.everyLaw n d μ ν) := by
  obtain ⟨C,_,b⟩:=M.all_cycles hb small
  obtain ⟨L,e,a⟩:=M.wide_if g.2.2.2 u z μ C 0 (sq_pos_of_pos D.pos)
  refine ⟨M.collected_m g m D,L,e,fun k v w=>?_⟩
  let V:=fun x:M.Path × X=>M.paidReference D v w C x.1
  let G:=fun q=>F q*((P q).cost M.T:ℂ)
  have i : Integrable (M.integrand V G) (M.ensemble n μ ν) ∧
      (∫ q,‖M.integrand V G q‖ ∂M.ensemble n μ ν)≤‖v‖*(L*‖w‖) :=
    a v w V ((M.paidReference_m ..).comp measurable_fst)
      (fun p _ _=>M.paidReference_cap D v w C p)
  letI:∀ j,SFinite (M.extraLaw d j):=M.extra_sf small d
  have c : (∫⁻ y,‖M.collected F P f D k v w y‖ₑ ∂M.everyLaw n d μ ν)≤
      ENNReal.ofReal (‖v‖*(L*‖w‖)) := by
    rw [everyLaw,Series.aggregate_abs _ _ (M.collected_m g m D k v w)]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal i.2)
    rw [ofReal_integral_norm_eq_lintegral_enorm i.1]
    apply lintegral_mono_ae
    have h:∀ᵐ q ∂M.ensemble n μ ν,M.inside q.1:=Measure.quasiMeasurePreserving_fst.ae M.good
    filter_upwards [h] with q hq
    have r:=b D k q.1 hq (P (M.atPorts q)) (g.2.2.1 (M.atPorts q) hq)
      (fun n y=>f n (q,y)) (fun n=>(m n).comp measurable_prodMk_left)
      (M.jointReference D v w q.1*F (M.atPorts q))
    exact r.trans_eq (M.paid_enorm D v w C _ _ _)
  have t:Integrable (M.collected F P f D k v w) (M.everyLaw n d μ ν) :=
    ⟨(M.collected_m g m D k v w).aestronglyMeasurable,c.trans_lt ENNReal.ofReal_lt_top⟩
  rw [←ofReal_integral_norm_eq_lintegral_enorm t,ENNReal.ofReal_le_ofReal_iff (by positivity)] at c
  exact ⟨t,c⟩

end Model

end UV.OpticalMoment
