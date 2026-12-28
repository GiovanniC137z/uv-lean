import UV.OpticalEndpointCircleTime

/-! For disjoint successive clock intervals compute the whole angular characteristic function, even when the angular integer changes between intervals. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory
namespace CircleClock

variable {ι : Type} [Fintype ι]

theorem chainNorm (V₀ : ι→V) (j : ι→ℤ) (o : ∀ i k,i≠k→inner ℝ (V₀ i) (V₀ k)=0) :
    ‖∑ i,(j i:ℝ) • V₀ i‖^2=∑ i,(j i:ℝ)^2*‖V₀ i‖^2 := by
  rw [←real_inner_self_eq_norm_sq,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum,Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  · intro k _ h
    rw [real_inner_smul_left,real_inner_smul_right,o i k h.symm,mul_zero,mul_zero]
  · exact fun h=>False.elim (h (Finset.mem_univ _))

theorem gaussian_word (V₀ : ι→V) (j : ι→ℤ) :
    (∫ z,∏ i, fourier (j i) ((z (V₀ i):ℝ):Angle) ∂noise) =
      (Real.exp (-(‖∑ i,(j i:ℝ) • V₀ i‖^2/2)):ℂ) := by
  let v:=∑ i,(j i:ℝ) • V₀ i
  have h : (∫ z,∏ i, fourier (j i) ((z (V₀ i):ℝ):Angle) ∂noise) =
      charFun (noise.map (fun z=>z v)) 1 := by
    rw [charFun_apply_real,integral_map ((measurable_pi_apply v).aemeasurable :
      AEMeasurable (fun z : Noise=>z v) noise) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [linear_eval V₀ (fun i=>(j i:ℝ))] with z hz
    unfold v
    simp only [real_character,←Complex.exp_sum,←Finset.sum_mul,hz,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.ofReal_one,one_mul]
  rw [h,scalar,charFun_gaussianReal,Complex.ofReal_exp]
  simp only [NNReal.coe_mk,v]
  congr 1
  push_cast
  ring

theorem no_overlap {c u v x y : ℝ} (hc : 0<c)
    (hu : u∈Icc (0:ℝ) c) (hv : v∈Icc (0:ℝ) c) (hx : x∈Icc (0:ℝ) c) (hy : y∈Icc (0:ℝ) c)
    (a : u≤v) (b : x≤y) (h : v≤x ∨ y≤u) :
    inner ℝ (spot c v-spot c u) (spot c y-spot c x)=0 := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right,spot_pair hc hv hy,spot_pair hc hv hx,
    spot_pair hc hu hy,spot_pair hc hu hx]
  rcases h with h|h
  · rw [min_eq_left (h.trans b),min_eq_left h,min_eq_left (a.trans (h.trans b)),min_eq_left (a.trans h)]
    ring
  · rw [min_eq_right (h.trans a),min_eq_right (b.trans (h.trans a)),min_eq_right h,min_eq_right (b.trans h)]
    ring

end CircleClock

end UV.OpticalMoment
