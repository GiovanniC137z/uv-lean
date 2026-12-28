import UV.OpticalEndpointGapDensity

/-! Two arbitrary radial endpoints have a joint second moment controlled by the product of their squared norms. This estimate is independent of the angular label. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Gap
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone

open scoped NNReal
local instance : IsProbabilityMeasure law := neutral_density_data.1
variable {T : ℝ}

def observations (v w : Boundary) (p : RadialHistory T) := v.f (p.val 0)*w.f (p.val T)

theorem obs_m (v w : Boundary) : Measurable (observations (T:=T) v w) := by
  exact (v.m.comp (by fun_prop : Measurable (fun p:RadialHistory T=>p.val 0))).mul
    (w.m.comp (by fun_prop : Measurable (fun p:RadialHistory T=>p.val T)))

theorem obs_nn (v w : Boundary) (p : RadialHistory T) : 0≤observations v w p :=
  mul_nonneg (v.nn _) (w.nn _)

theorem observation_bound (hT : 0<T) :
    ∃ D : ℝ,0≤D ∧ ∀ v w : Boundary,
      MemLp (observations v w) 2 (neutralContinuousRadialLaw hT) ∧
      sqrt (∫ p,observations v w p ^2 ∂neutralContinuousRadialLaw hT) ≤ D*size v*size w := by
  obtain ⟨C,h⟩:=joint_ends hT
  refine ⟨sqrt C,by positivity,fun v w=>?_⟩
  let F (q : ℝ×ℝ) := v.f q.1^2*w.f q.2^2
  let g (p:RadialHistory T) := (p.val 0,p.val T)
  have m : Measurable g := by unfold g;fun_prop
  have mf : Measurable F := ((v.m.comp measurable_fst).pow_const 2).mul
    ((w.m.comp measurable_snd).pow_const 2)
  have i : Integrable F (C • law.prod law) :=
    (v.sq.mul_prod w.sq).smul_measure (c:=(C:ℝ≥0∞)) ENNReal.coe_ne_top
  have e : (fun p:RadialHistory T=>observations v w p^2)=F ∘ g := by
    ext p;exact mul_pow _ _ _
  constructor
  · apply (memLp_two_iff_integrable_sq (obs_m v w).aestronglyMeasurable).mpr
    rw [e]
    exact (i.mono_measure h).comp_measurable m
  · have b:=integral_mono_measure h (ae_of_all _ fun q=>show 0≤F q by unfold F;positivity) i
    change (∫ p,F p ∂(neutralContinuousRadialLaw hT).map g) ≤ _ at b
    rw [integral_map m.aemeasurable mf.aestronglyMeasurable,integral_smul_nnreal_measure,
      NNReal.smul_def,smul_eq_mul] at b
    unfold F at b
    rw [integral_prod_mul (fun r=>v.f r^2) (fun r=>w.f r^2)] at b
    rw [e]
    apply (sqrt_le_sqrt b).trans_eq
    rw [sqrt_mul (by positivity),sqrt_mul (integral_nonneg fun _=>sq_nonneg _),mul_assoc]
    rfl

end Gap

end UV.OpticalMoment
