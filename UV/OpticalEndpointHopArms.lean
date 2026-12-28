import UV.OpticalEndpointHopProbability

/-! Folding at a common middle radius. Either half of the weighted slab has the shorter charged law. No independence between the two endpoint radii is assumed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Hopping
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone
open RadialCut
attribute [local instance] RadialCut.lawProb
variable {T:ℝ} (ht:0<T) {j:Gap.Sector} {a:Free j}
namespace Profile
variable (f:Profile a)

def oneWeight (p:RadialHistory T) := ENNReal.ofReal (f.endWeight p)
include ht in
theorem one_m : Measurable (@oneWeight T j a f) := (f.endWeight_m ht).ennreal_ofReal

def select (b:Bool) (q:Duo T) := if b then q.2 else q.1
theorem select_m (b:Bool) : Measurable (select (T:=T) b) := by
  cases b
  · exact measurable_fst
  · exact measurable_snd

theorem two_arms (b:Bool) {F:RadialHistory T→ℝ≥0∞} (m:Measurable F) :
    (∫⁻ q,f.oneWeight q.1*f.oneWeight q.2*F (select b q) ∂double ht)=
    ∫⁻ p,F p ∂f.charged ht := by
  have h : Measurable (fun q:Duo T=>f.oneWeight q.1*f.oneWeight q.2*F (select b q)) :=
    (((f.one_m ht).comp measurable_fst).mul ((f.one_m ht).comp measurable_snd)).mul (m.comp (select_m b))
  let G (x:ℝ × RadialHistory T) := f.oneWeight x.2*F x.2*ENNReal.ofReal (f.f x.1)
  have g : Measurable G :=
    (((f.one_m ht).mul m).comp measurable_snd).mul (f.m.ennreal_ofReal.comp measurable_fst)
  rw [double,Measure.lintegral_bind (branch ht ×ₖ branch ht).aemeasurable h.aemeasurable]
  refine Eq.trans ?_ ((distribute ht g).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [f.conditional_ground ht] with r a
    change (∫⁻ p,f.oneWeight p ∂branch ht r)=ENNReal.ofReal (f.f r) at a
    rw [Kernel.prod_apply]
    have y : Measurable (fun p=>f.oneWeight p*F p) := (f.one_m ht).mul m
    dsimp only [G]
    rw [lintegral_mul_const _ y]
    cases b
    · have e (q:Duo T) : f.oneWeight q.1*f.oneWeight q.2*F (select false q)=
          f.oneWeight q.1*F q.1*f.oneWeight q.2 := by rw [mul_right_comm];rfl
      simp_rw [e]
      rw [lintegral_prod_mul y.aemeasurable (f.one_m ht).aemeasurable,a]
    · have e (q:Duo T) : f.oneWeight q.1*f.oneWeight q.2*F (select true q)=
          f.oneWeight q.1*(f.oneWeight q.2*F q.2) := by rw [mul_assoc];rfl
      simp_rw [e]
      rw [lintegral_prod_mul (f.one_m ht).aemeasurable y.aemeasurable,a,mul_comm]
  rw [charged,lintegral_withDensity_eq_lintegral_mul _ (f.density_m ht).ennreal_ofReal m]
  apply lintegral_congr
  intro p
  dsimp only [G,oneWeight,Pi.mul_apply,density]
  rw [ENNReal.ofReal_mul (f.endWeight_nn ht _),mul_right_comm]

end Profile

end Hopping

end UV.OpticalMoment
