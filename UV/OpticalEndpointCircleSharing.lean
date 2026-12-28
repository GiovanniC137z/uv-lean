import UV.OpticalEndpointCircleTwin

/-! Joint disintegration at the physical midpoint. There is one reference law on the polar coordinate, followed by two identical conditional transfers. -/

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

theorem reorder (r : ℝ) (θ : Theta) {f : M.History × M.History→ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ p,∫⁻ z,f (M.twinsWith θ p z) ∂noise.prod noise ∂(branch M.ht ×ₖ branch M.ht) r)=
      ∫⁻ q,f q ∂(M.outward ×ₖ M.outward) (r,θ) := by
  let K := branch M.ht r
  have m : Measurable (fun p : Duo M.T=>∫⁻ z,f (M.twinsWith θ p z) ∂noise.prod noise) :=
    (mf.comp (M.twins_m θ)).lintegral_prod_right'
  rw [Kernel.lintegral_prod _ _ _ m,Kernel.lintegral_prod _ _ _ mf]
  have ms : Measurable (fun q : M.History=>∫⁻ w, f (q,w) ∂M.outward (r,θ)) :=
    mf.lintegral_prod_right'
  rw [M.integrate_out _ ms]
  apply lintegral_congr
  intro u
  have mu (v : M.Path) : Measurable (fun z : Noise × Noise=> f (M.twinsWith θ (u,v) z)) :=
    (mf.comp (M.twins_m θ)).comp (measurable_const.prodMk measurable_id)
  let F (v : M.Path) (z : Noise) :=
    ∫⁻ y, f (M.plant u z θ,M.plant v y θ) ∂noise
  have mF : Measurable (Function.uncurry F) := by
    have m' : Measurable (fun x : (M.Path × Noise) × Noise=>
        f (M.plant u x.1.2 θ,M.plant x.1.1 x.2 θ)) :=
      mf.comp (((M.plant_m θ).comp (measurable_const.prodMk measurable_fst.snd)).prodMk
        ((M.plant_m θ).comp (measurable_fst.fst.prodMk measurable_snd)))
    exact m'.lintegral_prod_right'
  calc
    _ = ∫⁻ v,∫⁻ z,F v z ∂noise ∂K := lintegral_congr fun v=>lintegral_prod _ (mu v).aemeasurable
    _ = ∫⁻ z,∫⁻ v,F v z ∂K ∂noise := lintegral_lintegral_swap (f:=F) mF.aemeasurable
    _ = _ := lintegral_congr fun z=>(M.integrate_out (r,θ)
      (f:=fun q=>f (M.plant u z θ,q)) (mf.comp (measurable_const.prodMk measurable_id))).symm

theorem twin_law :
    M.geometry.map M.twin=(M.half.outward ×ₖ M.half.outward) ∘ₘ stationary := by
  apply Measure.ext_of_lintegral
  intro f mf
  have m : Measurable (fun q=>f (M.twin q)) := mf.comp M.twin_m
  let G (p : M.Path) (θ : Theta) := ∫⁻ z, f (M.half.twinsWith θ (pair M.ht p) z) ∂noise.prod noise
  have mG : Measurable (Function.uncurry G) := by
    have m' : Measurable (fun x : (M.Path × Theta) × (Noise × Noise)=>
        f (M.half.twinsWith x.1.2 (pair M.ht x.1.1) x.2)) :=
      mf.comp ((M.half.grow_m.comp (((M.cut_m false).comp measurable_fst.fst).prodMk
        (measurable_snd.fst.prodMk measurable_fst.snd))).prodMk
        (M.half.grow_m.comp (((M.cut_m true).comp measurable_fst.fst).prodMk
          (measurable_snd.snd.prodMk measurable_fst.snd))))
    exact m'.lintegral_prod_right'
  rw [lintegral_map mf M.twin_m,M.integrate_geo m,
    Measure.lintegral_bind (M.half.outward ×ₖ M.half.outward).aemeasurable mf.aemeasurable,
    stationary,lintegral_prod_symm _ (mf.lintegral_kernel (κ:=M.half.outward ×ₖ M.half.outward)).aemeasurable]
  calc
    _ = ∫⁻ p,∫⁻ θ,G p θ ∂haar ∂M.law := lintegral_congr fun p=>M.pair_tilt p mf
    _ = ∫⁻ θ,∫⁻ p,G p θ ∂M.law ∂haar := lintegral_lintegral_swap (f:=G) mG.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro θ
      let H (p : Duo M.half.T) := ∫⁻ z,f (M.half.twinsWith θ p z) ∂noise.prod noise
      have mH : Measurable H := (mf.comp (M.half.twins_m θ)).lintegral_prod_right'
      change (∫⁻ p,H (pair M.ht p) ∂neutralContinuousRadialLaw M.ht)=_
      erw [←lintegral_map mH (pair_m M.ht),bisection,double,
        Measure.lintegral_bind (branch M.half.ht ×ₖ branch M.half.ht).aemeasurable mH.aemeasurable]
      exact lintegral_congr fun r=>M.half.reorder r θ mf

end Model

end UV.OpticalMoment
