import UV.ContinueOSPositiveWick
import Mathlib.Probability.Moments.ComplexMGF

/-! At a fixed depth the two sources act on one cylinder field. Work on
a real test space H paired with its field space F. The transfer on tests
is the transpose under this pairing. No inverse, simultaneous eigenbasis
or trace-class Hilbert-space covariance is needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix
open scoped NNReal
namespace UV.JointGaussian

variable {H : Type} (Q : OSPositiveCovariance H) {μ : Measure (H → ℝ)}
  (hμ : IsProjectiveLimit (α := fun _ => ℝ) μ Q.family)
include hμ

theorem second (x y : H) :
    Integrable (fun z => z x * z y) μ ∧ (∫ z, z x * z y ∂μ) = Q.entry x y := by
  have hW := osPositiveProcess_wick Q μ hμ
  constructor
  · exact (hW.integrable [x,y]).congr (Eventually.of_forall fun z => by simp [osMonomial])
  · simpa [osMonomial,osWickMoment,List.zipIdx,List.eraseIdx] using hW.moment 1 [x,y] (by simp)

theorem exponential (x : H) :
    Integrable (fun z => exp (z x)) μ ∧
    (∫ z, exp (z x) ∂μ) = exp (Q.entry x x / 2) := by
  classical
  haveI (I : Finset H) : IsProbabilityMeasure (Q.family I) :=
    @OSPositiveCovariance.law_probability _ Q I _ (Classical.decEq _) Subtype.val
  haveI : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hv : 0 ≤ Q.entry x x := by
    rw [←(second Q hμ x x).2]
    exact integral_nonneg fun _ => mul_self_nonneg _
  have law : μ.map (fun z => z x) = gaussianReal 0 ⟨Q.entry x x,hv⟩ := by
    apply Measure.ext_of_charFun
    funext t
    let s : Unit → H := fun _ => x
    let a : Unit → ℝ := fun _ => t
    have hp := osPositiveGaussian_projection Q μ hμ s
    have hL := MarkedPhoton.projectionLaw_characteristic _ (Q.pos s) a
    change MarkedPhoton.photonCharacteristic (Q.law s) a = _ at hL
    erw [←hp,MarkedPhoton.photonCharacteristic,integral_map
      ((measurable_pi_lambda _ fun i => measurable_pi_apply (s i)).aemeasurable :
        AEMeasurable (fun z : H → ℝ => z ∘ s) μ) (by fun_prop)] at hL
    rw [charFun_gaussianReal,charFun_apply_real,integral_map
      ((measurable_pi_apply x).aemeasurable : AEMeasurable (fun z : H → ℝ => z x) μ) (by fun_prop)]
    simp [dotProduct,mulVec,s,a] at hL
    rw [hL]
    simp
    congr 1
    ring
  have h : (∫ z, exp (z x) ∂μ) = exp (Q.entry x x / 2) := by
    simpa [mgf] using mgf_gaussianReal law 1
  exact ⟨by by_contra hn; exact (exp_pos _).ne' (h.symm.trans (integral_undef hn)), h⟩

variable [AddCommGroup H] [Module ℝ H] {F : Type*} [AddCommGroup F] [Module ℝ F]
    (pair : H →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : H →ₗ[ℝ] F)
    (hC : ∀ u v, Q.entry u v = pair u (C v))
include hC

theorem add_eval (x y : H) :
    ∀ᵐ z ∂μ, z (x+y) = z x + z y := by
  let s : Fin 3 → H := ![x+y,x,y]
  let t : Fin 3 → ℝ := ![1,-1,-1]
  let g (z : H → ℝ) := ∑ i, t i * z (s i)
  have h (z : H → ℝ) : g z ^ 2 = ∑ i, ∑ j, (t i*t j)*(z (s i)*z (s j)) := by
    simp only [g,sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hi (i j : Fin 3) := (second Q hμ (s i) (s j)).1.const_mul (t i * t j)
  have hr (i : Fin 3) := integrable_finset_sum Finset.univ (fun j _ => hi i j)
  have hg : Integrable (fun z => g z^2) μ := by
    simp_rw [h]
    exact integrable_finset_sum _ (fun i _ => hr i)
  have hz : (∫ z, g z^2 ∂μ) = 0 := by
    simp_rw [h,integral_finset_sum _ (fun i _ => hr i),
      integral_finset_sum _ (fun j _ => hi _ j), integral_const_mul,
      fun i j => (second Q hμ i j).2,hC]
    simp [Fin.sum_univ_succ,s,t,map_add]
    ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (g z)) hg).mp hz] with z he
  have hl := sq_eq_zero_iff.mp he
  simp [g,s,t,Fin.sum_univ_succ] at hl
  linarith

variable (P : F →ₗ[ℝ] F) (T : H →ₗ[ℝ] H) (hT : ∀ u v, pair (T u) v = pair u (P v))

theorem free_functional (J j : H) :
    Integrable (fun z => exp (z J + z (T j))) μ ∧
    (∫ z, exp (z J + z (T j)) ∂μ) =
      exp (pair (J + T j) (C (J + T j)) / 2) := by
  have he := (add_eval Q hμ pair C hC J (T j)).mono fun _ hz => congrArg exp hz
  obtain ⟨hi,h⟩ := exponential Q hμ (J + T j)
  rw [hC] at h
  exact ⟨hi.congr he,(integral_congr_ae he).symm.trans h⟩

include hT in
theorem joint_blocks (J j L l : H) :
    Integrable (fun z => (z J + z (T j)) * (z L + z (T l))) μ ∧
    (∫ z, (z J + z (T j)) * (z L + z (T l)) ∂μ) =
      pair J (C L) + pair J (C (T l)) + pair j (P (C L)) + pair j (P (C (T l))) := by
  have he : (fun z : H → ℝ => z (J + T j) * z (L + T l)) =ᵐ[μ]
      (fun z => (z J + z (T j)) * (z L + z (T l))) := by
    filter_upwards [add_eval Q hμ pair C hC J (T j),add_eval Q hμ pair C hC L (T l)] with z h k
    rw [h,k]
  obtain ⟨hi,h⟩ := second Q hμ (J + T j) (L + T l)
  refine ⟨hi.congr he,?_⟩
  rw [← integral_congr_ae he,h,hC]
  simp only [map_add,LinearMap.add_apply,hT]
  ring

end UV.JointGaussian
