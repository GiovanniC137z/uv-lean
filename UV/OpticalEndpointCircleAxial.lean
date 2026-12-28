import UV.OpticalEndpointCircleProcess

/-! The reference probability is the joint law of either endpoint. The conditional kernel keeps the actual radial endpoint and the Haar coordinate together. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary

theorem plant_m (θ : Theta) :
    Measurable (fun q : M.Path × Noise=>M.plant q.1 q.2 θ) :=
  M.grow_m.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

theorem disintegrate {f : Polar × M.History→ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ a,∫⁻ q,f (a,q) ∂M.outward a ∂stationary)=
     ∫⁻ q,f (M.endAt M.T q,q) ∂M.geometry := by
  have m : Measurable (fun q : M.History=>f (M.endAt M.T q,q)) :=
    mf.comp ((M.end_m _).prodMk measurable_id)
  rw [M.integrate_geo m,stationary,lintegral_prod_symm _ (mf.lintegral_kernel_prod_right'
    (κ:=M.outward)).aemeasurable]
  simp only [M.plant_end]
  have mr : Measurable (fun x : M.Seed=> f ((x.1.val M.T,x.2.2),M.grow x)) :=
    mf.comp ((((observe _).comp measurable_fst).prodMk measurable_snd.snd).prodMk M.grow_m)
  let F (p : M.Path) (θ : Theta) := ∫⁻ z,f ((p.val M.T,θ),M.plant p z θ) ∂noise
  have mF : Measurable (Function.uncurry F) := by
    have ms : Measurable (fun x : (M.Path × Theta) × Noise =>
        f ((x.1.1.val M.T,x.1.2),M.plant x.1.1 x.2 x.1.2)) :=
      mr.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
    exact ms.lintegral_prod_right'
  calc
    _ = ∫⁻ θ,∫⁻ p,F p θ ∂M.law ∂haar := by
      apply lintegral_congr
      intro θ
      let G (q : ℝ × M.Path) := ∫⁻ z,f ((q.1,θ),M.plant q.2 z θ) ∂noise
      have mG : Measurable G := by
        have ms : Measurable (fun x : (ℝ × M.Path) × Noise=>
            f ((x.1.1,θ),M.plant x.1.2 x.2 θ)) :=
          mf.comp ((measurable_fst.fst.prodMk measurable_const).prodMk
            ((M.plant_m θ).comp (measurable_fst.snd.prodMk measurable_snd)))
        exact ms.lintegral_prod_right'
      have e : (∫⁻ r,∫⁻ p,G (r,p) ∂branch M.ht r ∂UV.OpticalMoment.law) =
          ∫⁻ p, F p θ ∂M.law := by
        rw [←Measure.lintegral_compProd mG,RadialCut.disintegration,lintegral_map mG
          (show Measurable (fun p : M.Path=>(p.val M.T,p)) from (observe _).prodMk measurable_id)]
      rw [←e]
      apply lintegral_congr
      intro r
      exact M.integrate_out (r,θ) (f:=fun q=>f ((r,θ),q))
        (mf.comp (measurable_const.prodMk measurable_id))
    _ = ∫⁻ p,∫⁻ θ,F p θ ∂haar ∂M.law := (lintegral_lintegral_swap (f:=F) mF.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro p
      exact (lintegral_lintegral_swap (f:=fun z θ=>f ((p.val M.T,θ),M.plant p z θ))
        (mr.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm

theorem center_law :
    stationary ⊗ₘ M.outward = M.geometry.map (fun q=>(M.endAt M.T q,q)) := by
  apply Measure.ext_of_lintegral
  intro f mf
  erw [Measure.lintegral_compProd mf,M.disintegrate mf,
    lintegral_map mf ((M.end_m _).prodMk measurable_id)]
  rfl

theorem release : M.outward ∘ₘ stationary=M.geometry := by
  erw [←Measure.snd_compProd,M.center_law,Measure.snd,
    Measure.map_map measurable_snd ((M.end_m _).prodMk measurable_id)]
  exact Measure.map_id

theorem radial_marginal : M.geometry.map Prod.fst=M.law := by
  rw [geometry,Measure.map_map measurable_fst M.grow_m]
  exact Measure.fst_prod

theorem here (t : ℝ) : M.geometry.map (M.endAt t)=stationary := by
  apply Measure.ext_of_lintegral
  intro f mf
  erw [lintegral_map mf (M.end_m t),M.integrate_geo (mf.comp (M.end_m t)),
    stationary,lintegral_prod _ mf.aemeasurable]
  have he : UV.OpticalMoment.law=M.law.map (fun p=>p.val t) :=
    (neutral_continuous_radial_marginal M.ht t).symm
  rw [he,lintegral_map mf.lintegral_prod_right' (observe t)]
  apply lintegral_congr
  intro p
  have hc (z : Noise) : (∫⁻ θ,f (M.endAt t (M.plant p z θ)) ∂haar)=
      ∫⁻ θ, f (p.val t,θ) ∂haar := by
    simp only [endAt,location,M.plant_angle]
    exact lintegral_add_right_eq_self (μ:=haar) (fun θ=>f (p.val t,θ)) _
  simp only [Function.comp_apply,hc,lintegral_const,measure_univ,mul_one]

end Model

end UV.OpticalMoment
