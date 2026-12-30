import UV.MovingSeamMaxComplex

/-! The interval supremum is a maximum over ordered endpoint pairs. Separate real and imaginary components of a single complex weight. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}
namespace CWeight
variable (w : CWeight M.T)

def oscillation (φ : ℝ → ℝ) (p : M.Path) :=
  width M.T (w.against (pathValue M φ p))

theorem at_c (hc : Continuous φ) (t : ℝ) :
    Continuous (fun p => w.against (pathValue M φ p) t) := by
  have hi : Continuous (Function.uncurry (fun (p : M.Path) r => w.d r * (pathValue M φ p r:ℂ))) :=
    (w.smooth.comp continuous_snd).mul (Complex.continuous_ofReal.comp (joint_value M hc))
  have hu (x : ℝ) := continuous_const (y:=w.h x) |>.mul
    (Complex.continuous_ofReal.comp (path_at M hc x))
  exact ((hu t).sub (hu 0)).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hi _ _)

theorem oscillation_m (hc : Continuous φ) : Measurable (w.oscillation M φ) :=
  width_m M.ht (fun p => w.against_cont (path_continuous M hc p)) (w.at_c M hc)

theorem oscillation_nn (hc : Continuous φ) (p : M.Path) : 0 ≤ w.oscillation M φ p :=
  width_nn M.ht (w.against_cont (path_continuous M hc p))

theorem oscillation_le (hc : Continuous φ) (p : M.Path) :
    w.oscillation M φ p ≤
      2 * (prefixMax M w.realPart φ p + prefixMax M w.imagPart φ p) := by
  have hu := path_continuous M hc p
  have hq := w.against_cont hu
  refine (width_le M.ht hq).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  obtain ⟨x,hx,he⟩ := height_at M.ht hq
  rw [he]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hi : IntervalIntegrable (fun t => w.d t * (pathValue M φ p t:ℂ)) volume 0 x :=
    (w.smooth.mul (Complex.continuous_ofReal.comp hu)).intervalIntegrable _ _
  rw [w.re_eq x hi,w.im_eq x hi,←Real.norm_eq_abs,←Real.norm_eq_abs]
  exact add_le_add (height_ge (w.realPart.continuous_primitive hu) hx)
    (height_ge (w.imagPart.continuous_primitive hu) hx)

def coefficient (s : ℝ) := (2:ℝ)^s * ((2:ℝ)^s * (2*prefixConstant s))

theorem coefficient_pos (hs : 2 ≤ s) : 0 < coefficient s :=
  mul_pos (by positivity) (mul_pos (by positivity) (mul_pos (by norm_num) (prefixConstant_pos hs)))

theorem maximal (P : Probe) (hs : 2 ≤ s) (hc : Continuous P.H.f) (hσ : Small σ)
    (ha : P.agrees σ) :
    MomentLE (f.charged M.ht) s (w.oscillation M P.H.f)
      (coefficient s * (√M.T)^s * moment f.marginalLaw σ s) := by
  have h0 : 0 ≤ s := by linarith
  have h1 := prefix_maximal f M w.realPart P hs hc hσ ha
  have h2 := prefix_maximal f M w.imagPart P hs hc hσ ha
  have hm : 0 ≤ prefixConstant s * (√M.T)^s * moment f.marginalLaw σ s :=
    mul_nonneg (mul_nonneg (prefixConstant_pos hs).le (by positivity)) (moment_nn ..)
  have h3 := h1.add h2 h0 hm hm (prefixMax_m M _ hc)
    (prefixMax_nn M _ hc) (prefixMax_nn M _ hc)
  have h4 := h3.scale (fun p => add_nonneg (prefixMax_nn M _ hc p)
    (prefixMax_nn M _ hc p)) (show (0:ℝ) ≤ 2 by norm_num)
  refine (h4.dom_all h0 (fun p =>
    ⟨w.oscillation_nn M hc p,w.oscillation_le M hc p⟩)).weaken ?_
  unfold coefficient
  exact le_of_eq (by ring)

end CWeight

end UV.MovingChargedDepth.Maximal
