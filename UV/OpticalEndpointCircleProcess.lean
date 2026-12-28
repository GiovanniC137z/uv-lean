import UV.OpticalEndpointCircleHistory

/-! Independent Brownian and Haar sampling over the stationary radial transfer. Conditioning on the last polar coordinate gives an explicit Markov kernel. -/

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
attribute [local instance] RadialCut.lawProb
local instance radial_stationary : IsProbabilityMeasure M.law := neutral_continuous_radial_probability M.ht

abbrev Seed := M.Path × Noise × Theta
abbrev rawLaw := M.law.prod (noise.prod haar)
def plant (p : M.Path) (z : Noise) (θ : Theta) : M.History :=
  (p,anchored (stretch (M.clock p M.T) z),θ)
def grow (q : M.Seed) := M.plant q.1 q.2.1 q.2.2

theorem grow_m : Measurable M.grow := by
  have m : Measurable (fun q : M.Seed=>stretch (M.clock q.1 M.T) q.2.1) :=
    chart (f:=stretch) (g:=fun q : M.Seed=>M.clock q.1 M.T) (k:=fun q=>q.2.1)
      stretch_m (M.period_m.comp measurable_fst) measurable_snd.fst
  exact measurable_fst.prodMk ((anchored_c.measurable.comp m).prodMk measurable_snd.snd)

def geometry := M.rawLaw.map M.grow
instance geo_prob : IsProbabilityMeasure M.geometry := Measure.isProbabilityMeasure_map M.grow_m.aemeasurable

def garden : Kernel Polar M.Seed :=
  (branch M.ht).comap (Prod.fst : Polar→ℝ) measurable_fst ×ₖ
    (Kernel.const Polar noise ×ₖ Kernel.deterministic (Prod.snd : Polar→Theta) measurable_snd)

instance garden_markov : IsMarkovKernel M.garden := by unfold garden;infer_instance
def outward := M.garden.map M.grow

instance outward_markov : IsMarkovKernel M.outward := Kernel.IsMarkovKernel.map _ M.grow_m

theorem integrate_out (a : Polar) {f : M.History→ℝ≥0∞} (m : Measurable f) :
    (∫⁻ q,f q ∂M.outward a)=
      ∫⁻ p,∫⁻ z,f (M.plant p z a.2) ∂noise ∂branch M.ht a.1 := by
  erw [outward,Kernel.lintegral_map _ M.grow_m _ m,garden,Kernel.lintegral_prod _ _ _ (m.comp M.grow_m),
    Kernel.comap_apply]
  apply lintegral_congr
  intro p
  have m' : Measurable (fun x : Noise × Theta=>f (M.grow (p,x))) :=
    m.comp (M.grow_m.comp (measurable_const.prodMk measurable_id))
  erw [Kernel.lintegral_prod _ _ _ m',Kernel.const_apply]
  exact lintegral_congr fun z=>Kernel.lintegral_deterministic _

theorem integrate_geo {f : M.History→ℝ≥0∞} (m : Measurable f) :
    (∫⁻ q,f q ∂M.geometry)=∫⁻ p,∫⁻ z,∫⁻ θ,f (M.plant p z θ) ∂haar ∂noise ∂M.law := by
  erw [geometry,lintegral_map m M.grow_m,lintegral_prod _ (m.comp M.grow_m).aemeasurable]
  exact lintegral_congr fun p=>lintegral_prod _ ((m.comp M.grow_m).comp
    (measurable_const.prodMk measurable_id)).aemeasurable

theorem plant_end (p : M.Path) (z : Noise) (θ : Theta) :
    M.endAt M.T (M.plant p z θ)=(p.val M.T,θ) := M.finish _

theorem plant_angle (p : M.Path) (z : Noise) (θ : Theta) (t : ℝ) :
    M.angle (M.plant p z θ) t = θ +
      ((stretch (M.clock p M.T) z (M.index p t) - stretch (M.clock p M.T) z 1 : ℝ) : Theta) := by
  simp [angle,liftAngle,plant,anchored]

theorem plant_heat (j : ℤ) (p : M.Path) (θ : Theta) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) M.T) (ht : t∈Icc (0:ℝ) M.T) (h : s≤t) :
    (∫ z,fourier j (M.angle (M.plant p z θ) t-M.angle (M.plant p z θ) s) ∂noise) =
      (Real.exp (-((j:ℝ)^2*(M.clock p t-M.clock p s))):ℂ) := by
  rw [←CircleClock.heat j (M.cycle p) (M.clock_range p hs) (M.clock_range p ht) (M.clock_order p hs ht h)]
  apply integral_congr_ae
  filter_upwards with z
  rw [M.plant_angle,M.plant_angle,add_sub_add_left_eq_sub,←AddCircle.coe_sub,sub_sub_sub_cancel_right,
    index,index,M.clip_self ht,M.clip_self hs]

end Model

end UV.OpticalMoment
