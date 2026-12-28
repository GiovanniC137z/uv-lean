import UV.NeutralTipContinuousPath
import UV.WilsonPhotonProcess
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The real isonormal field on the clock line. Its interval features will be used at all radii and throughout a marked graph. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real UV.OpticalPairVolume

set_option maxHeartbeats 1600000

open ProbabilityTheory
namespace CircleClock

open UV.WilsonCharge Matrix
abbrev V := Lp ℝ 2 (volume : Measure ℝ)
local instance : Inhabited V := ⟨0⟩
abbrev Noise := V → ℝ
abbrev Q := formCovariance V

def noise : Measure Noise := (osPositiveGaussianProcess Q).exists.choose

theorem cylindrical : IsProjectiveLimit (α:=fun _=>ℝ) noise Q.family :=
  (osPositiveGaussianProcess Q).exists.choose_spec

instance : IsProbabilityMeasure noise := by
  haveI (I : Finset V) : IsProbabilityMeasure (Q.family I) :=
    @OSPositiveCovariance.law_probability _ Q I _ (Classical.decEq _) Subtype.val
  exact cylindrical.isProbabilityMeasure

theorem scalar (h : V) :
    noise.map (fun z => z h) = gaussianReal 0 ⟨‖h‖^2,sq_nonneg _⟩ := by
  classical
  apply Measure.ext_of_charFun
  funext t
  let s : Unit → V := fun _ => h
  let a : Unit → ℝ := fun _ => t
  have hp := osPositiveGaussian_projection Q noise cylindrical s
  have hL := MarkedPhoton.projectionLaw_characteristic _ (Q.pos s) a
  change MarkedPhoton.photonCharacteristic (Q.law s) a = _ at hL
  erw [←hp,MarkedPhoton.photonCharacteristic,integral_map
    ((measurable_pi_lambda _ fun i => measurable_pi_apply (s i)).aemeasurable : AEMeasurable (fun x : Noise => x ∘ s) noise) (by fun_prop)] at hL
  rw [charFun_gaussianReal,charFun_apply_real,integral_map
    ((measurable_pi_apply h).aemeasurable : AEMeasurable (fun x : Noise => x h) noise) (by fun_prop)]
  simp [dotProduct,mulVec,s,a,Q,formCovariance,real_inner_self_eq_norm_sq] at hL
  rw [hL]
  simp
  congr 1
  ring

theorem linear_relation {ι : Type} [Fintype ι] (s : ι → V) (t : ι → ℝ)
    (hlin : ∑ i, t i • s i = 0) : ∀ᵐ z ∂noise, ∑ i, t i * z (s i) = 0 := by
  classical
  have hW := osPositiveProcess_wick Q noise cylindrical
  let G (z : Noise) := ∑ i, t i * z (s i)
  let P (i j : ι) (z : Noise) := z (s i)*z (s j)
  have hi (i j : ι) : Integrable (P i j) noise :=
    (hW.integrable [s i,s j]).congr (Eventually.of_forall fun z => by simp [osMonomial,P])
  have hp (i j : ι) : (∫ z, P i j z ∂noise) = inner ℝ (s i) (s j) := by
    simpa [P,osMonomial,osWickMoment,List.zipIdx,List.eraseIdx,Q,formCovariance] using
      hW.moment 1 [s i,s j] (by simp)
  have he (z : Noise) : G z ^2 = ∑ i, ∑ j, (t i*t j)*P i j z := by
    simp only [G,sq,Finset.sum_mul,Finset.mul_sum,P]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have ha (i j : ι) := (hi i j).const_mul (t i*t j)
  have hb (i : ι) : Integrable (fun z => ∑ j, t i*t j*P i j z) noise :=
    integrable_finset_sum _ (fun j _ => ha i j)
  have hG : Integrable (fun z => G z ^2) noise := by
    simp_rw [he]
    exact integrable_finset_sum _ (fun i _ => hb i)
  have hz : (∫ z, G z^2 ∂noise) = 0 := by
    simp_rw [he,integral_finset_sum Finset.univ (fun i _ => hb i)]
    have hstep (i : ι) : (∫ z, ∑ j, t i*t j*P i j z ∂noise) =
        ∑ j, t i*t j*inner ℝ (s i) (s j) := by
      rw [integral_finset_sum _ (fun j _ => ha i j)]
      simp only [integral_const_mul,hp]
    simp only [hstep]
    have hin : inner ℝ (∑ i, t i • s i) (∑ i, t i • s i) = 0 := by rw [hlin]; simp
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,←mul_assoc] at hin
    simpa only [real_inner_comm (s _) (s _)] using hin
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (G z)) hG).mp hz] with z h
  exact sq_eq_zero_iff.mp h

theorem linear_eval {ι : Type} [Fintype ι] (s : ι → V) (t : ι → ℝ) :
    ∀ᵐ z ∂noise, z (∑ i, t i • s i) = ∑ i, t i * z (s i) := by
  let f : Option ι → V := fun q => Option.elim q (∑ i, t i • s i) s
  let g : Option ι → ℝ := fun q => Option.elim q (-1) t
  have hz : ∑ i, g i • f i = 0 := by rw [Fintype.sum_option]; simp [g,f]
  filter_upwards [linear_relation f g hz] with z h
  rw [Fintype.sum_option] at h
  simp [g,f] at h
  linarith

theorem linear_two (a b : ℝ) (x y : V) :
    ∀ᵐ z ∂noise, z (a • x+b • y) = a*z x+b*z y := by
  simpa [Fin.sum_univ_two] using linear_eval ![x,y] ![a,b]

theorem sub_eval (x y : V) : ∀ᵐ z ∂noise,z (x-y)=z x-z y := by
  simpa [sub_eq_add_neg] using linear_two 1 (-1) x y

end CircleClock

end UV.OpticalMoment
