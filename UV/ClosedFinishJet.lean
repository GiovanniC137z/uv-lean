import UV.ClosedFinishMoments
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Bare hopping order two. Vacancy and the intermediate particle-hole
channel are distinct. At fixed pair endpoints the off-diagonal hopping
block and its adjoint contract with the two vacuum legs. The Gaussian
variable is the oriented sum, with the full frequency-space covariance.
We keep the real part, sufficient to detect a divergent coefficient. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

variable {T d κ m : ℝ}

def background (hT : 0<T) (b : TransverseMode d) (p:ℝ × Spatial) :=
  (timeBump hT p.1 * cos ⟪orderedTorusMomentum (fun _ => d) b.winding,p.2⟫) •
    (b.polarization : Spatial)

theorem background_data (hT : 0<T) (hd : 0<d) (b : TransverseMode d) :
    ContDiff ℝ ∞ (background hT b) ∧ 0<‖orderedTorusMomentum (fun _ => d) b.winding‖ ∧
    (∀ q,⟪orderedTorusMomentum (fun _ => d) b.winding,background hT b q⟫=0) ∧
    (∀ t∉Ioo 0 T,∀ x,background hT b (t,x)=0) := by
  refine ⟨?_,hd.trans_le (ordered_torus_gap hd (fun _ => le_rfl) b.nonzero),?_,?_⟩
  · have h : ContDiff ℝ ∞ (timeBump hT) := (timeBump hT).contDiff
    unfold background
    exact ((h.comp contDiff_fst).mul ((contDiff_const.inner ℝ contDiff_snd).cos)).smul contDiff_const
  · intro q
    simp [background,real_inner_smul_right,b.transverse]
  · intro t ht x
    have e : timeBump hT t=0 := by
      apply (timeBump hT).zero_of_le_dist
      rw [Real.dist_eq]
      change T/8≤_
      by_contra! he
      exact ht ⟨by linarith [(abs_lt.mp he).1],by linarith [(abs_lt.mp he).2]⟩
    simp [background,e]

/-- The first hop is unfolded, with the second in the image fixed by
the net winding. This is the density before absorbing the first
Jacobian into the normalized Gaussian step. -/
theorem return_weight_lifts (hk : 0<κ) (d m : ℝ) (q:ReturnHistory T) (hr : 0<firstR q) :
    returnWeight κ m d q =
      exp (-(2*m*(q.1.1.2-q.1.1.1))) * ((sqrt (firstR q))^3 *
        twoBandDisplacementDensity (sqrt (κ*firstR q)) (firstLift q)) *
          twoBandDisplacementDensity (sqrt (κ*lastR q)) (lastLift d q) := by
  rw [firstLift,rescaled_lift_density hk hr];rfl

/-- Off-diagonal creation with coefficient z and its adjoint. -/
def pairHop (z : ℂ) (v:ℂ × ℂ) : ℂ × ℂ := (star z * v.2,z * v.1)

theorem pair_contraction (z w a:ℂ) :
    (pairHop z (1,0)).1=0 ∧
    (pairHop w ((pairHop z (1,0)).1,a*(pairHop z (1,0)).2)).1 = star w * (a*z) := by
  simp [pairHop]

def earlyPhase (hT : 0<T) (b : TransverseMode d) (e l : ℝ) (q:ReturnHistory T) :=
  Complex.exp ((l*(e*(timeBump hT q.1.1.1 * measuredChord b q.2.2.1 q.2.2.2 (firstR q))):ℝ)*Complex.I)

def latePhase (hT : 0<T) (b : TransverseMode d) (e l : ℝ) (q:ReturnHistory T) :=
  Complex.exp ((l*(e*(timeBump hT q.1.1.2 * probeLift b (q.2.2.1+firstLift q) (lastLift d q)
    (lastR q))):ℝ)*Complex.I)

/-- The closing matrix element uses the adjoint of the reverse link.
The variance is twice the half-variance and retains the cross term. -/
def bareContraction (hT : 0<T) (b : TransverseMode d) (e l : ℝ) (q:ReturnHistory T) :=
  let v := pairHop (earlyPhase hT b e l q) (1,0)
  let a := (exp (-(e^2*returnGauss d q)):ℂ) *
    charFun (gaussianReal 0 (2*returnPhoton d q).toNNReal) e
  (pairHop (star (latePhase hT b e l q)) (v.1,a*v.2)).1.re

theorem bare_contraction_formula (hT : 0<T) (hd : 0<d) (b : TransverseMode d)
    (e l : ℝ) (q:ReturnHistory T) :
    bareContraction hT b e l q =
      exp (-(e^2*returnCost d q))*cos (l*(e*returnReadout hT b q)) := by
  have hp : 0 ≤ returnPhoton d q := by
    apply div_nonneg _ (by positivity)
    exact tsum_nonneg fun k => (pair_frequency_bound hd _ _ _ _ _ _ _ k).2.1
  have cf : charFun (gaussianReal 0 (2*returnPhoton d q).toNNReal) e =
      (exp (-(e^2*returnPhoton d q)):ℂ) := by
    rw [charFun_gaussianReal,Complex.ofReal_exp]
    congr 1
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  have phase : latePhase hT b e l q*earlyPhase hT b e l q =
      Complex.exp ((l*(e*returnReadout hT b q):ℝ)*Complex.I) := by
    unfold latePhase earlyPhase returnReadout
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  dsimp only [bareContraction]
  rw [(pair_contraction _ _ _).2,star_star,cf,←Complex.ofReal_mul,←exp_add,
    show -(e^2*returnGauss d q)+ -(e^2*returnPhoton d q)=-(e^2*returnCost d q) by unfold returnCost;ring,
    mul_left_comm,phase,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp [Complex.exp_re,Complex.mul_im,Complex.mul_re]

def bareReturnCoefficient (hT : 0<T) (b : TransverseMode d) (κ m e l:ℝ) :=
  ∫ q,bareContraction hT b e l q ∂returnLaw hT d κ m

theorem bare_return_integrable (hT : 0<T) (hd : 0<d) (hk : 0<κ) (hm : 0<m)
    (b : TransverseMode d) (e l:ℝ) :
    Integrable (bareContraction hT b e l) (returnLaw hT d κ m) := by
  letI := return_finite hT hd hk hm
  have mc := return_cost_data (T:=T) hd
  have ml := return_readout_measurable hT b
  apply (integrable_const (1:ℝ)).mono'
  · have eq := funext (bare_contraction_formula hT hd b e l)
    rw [eq]
    exact (((mc.1.const_mul _).neg.exp).mul ((ml.const_mul _).const_mul _).cos).aestronglyMeasurable
  · apply ae_of_all;intro q
    rw [bare_contraction_formula hT hd,norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs]
    exact mul_le_one₀ (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (mc.2 _))))
      (abs_nonneg _) (abs_cos_le_one _)

/-- A representative through degree two. The arbitrary higher-order term
is invisible to the bare coefficient and need not be analytic. -/
def bareReturnJet (hT : 0<T) (b : TransverseMode d) (κ m e : ℝ) (Z : ℝ→ℝ)
    (R : ℝ→ℝ→ℝ) (l g:ℝ) :=
  Z l*(1+g^2*bareReturnCoefficient hT b κ m e l)+g^3*R l g

theorem bare_return_order (hT : 0<T) (b : TransverseMode d) (κ m e : ℝ)
    (Z : ℝ→ℝ) (R : ℝ→ℝ→ℝ) (hR : ∀ l, ContinuousAt (R l) 0) (l:ℝ) :
    let f := bareReturnJet hT b κ m e Z R
    Tendsto (fun g => (f l g-f l 0)/g^2) (𝓝[≠] 0)
      (𝓝 (f l 0*bareReturnCoefficient hT b κ m e l)) := by
  intro f
  have a := (tendsto_id (α:=ℝ) (x:=𝓝 0)).mul (hR l).tendsto
  have q := (a.add_const (Z l*bareReturnCoefficient hT b κ m e l)).mono_left
    (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  simp only [zero_mul,zero_add] at q
  have s : f l 0=Z l := by simp [f,bareReturnJet]
  rw [s]
  apply q.congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  change g≠0 at hg
  dsimp [f,bareReturnJet];field_simp;ring

end UV.ClosedReturn
