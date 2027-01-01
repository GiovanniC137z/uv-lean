import UV.EditionCutThreshold
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Recover the shell derivative used in the light cut from the actual
normal ball. The interior derivative has a continuous extension to zero. -/
noncomputable section
namespace UV.EditionCut
open MeasureTheory Set Real Metric Filter EditionMass
open scoped Topology
variable {n : ℕ} (L : ℝ) (i : Fin n)

theorem volume_pos (n : ℕ) : 0 < volume.real (ball (0 : Carrier n) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

theorem radial (hn : 0<n) : avg (fun y : Carrier n => ‖y‖^2) = n/((n:ℝ)+2) := by
  letI : NeZero n := ⟨hn.ne'⟩
  let f (r : ℝ) := r^2
  have he : (ball (0:Carrier n) 1).indicator (fun y => ‖y‖^2) =
      fun y => (Iio 1).indicator f ‖y‖ := by
    ext y
    simp [indicator,mem_ball,f]
  rw [avg,← integral_indicator measurableSet_ball,he,integral_fun_norm_addHaar volume ((Iio 1).indicator f)]
  simp only [finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul]
  have hp : (fun r : ℝ => r^(n-1) * (Iio 1).indicator f r) =
      (Iio 1).indicator (fun r => r^(n+1)) := by
    ext r; simp [indicator,f,←pow_add,show n-1+2=n+1 by omega]
  rw [hp,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,integral_pow,one_pow,zero_pow (by omega),sub_zero]
  push_cast
  have hv := volume_pos n
  field_simp
  ring

theorem moment : avg (fun y : Carrier n => y i ^ 2) = 1/((n:ℝ)+2) := by
  have hn : 0<n := i.pos
  have e (j : Fin n) : avg (fun y : Carrier n => y i ^ 2) = avg (fun y : Carrier n => y j ^ 2) := by
    let A : Carrier n ≃ₗᵢ[ℝ] Carrier n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    rw [←invariance A]
    have he : ∀ y, A y i = y j := fun y =>
      congrArg (fun k => y k) (Equiv.swap_apply_left i j)
    simp only [he]
  have h : (n:ℝ)*avg (fun y : Carrier n => y i ^ 2) = n/((n:ℝ)+2) := by
    rw [←radial hn]
    calc
      _ = ∑ j, avg (fun y : Carrier n => y j ^ 2) := by
        simp_rw [←e]; simp
      _ = _ := by
        simp only [avg,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,←Finset.mul_sum]
        rw [integral_finset_sum]
        intro j _
        exact (ContinuousOn.integrableOn_compact (f := fun y : Carrier n => y j ^ 2)
          (isCompact_closedBall 0 1) (by fun_prop)).mono_set ball_subset_closedBall
  apply mul_left_cancel₀ (Nat.cast_pos (α:=ℝ) |>.mpr hn).ne'
  rw [h,mul_one_div]

def chi (v : ℝ) := avg (fun y : Carrier n => cos (√v * (L*y i)))

def dotChi (v : ℝ) := avg (fun y : Carrier n => -((L*y i)^2)/2 * sinc (√v*(L*y i)))

def db (v : ℝ) := 2 * chi L i v * dotChi L i v

theorem continuous_avg {f : ℝ → Carrier n → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun z => avg (f z)) := by
  let μ := (volume : Measure (Carrier n)).restrict (ball 0 1)
  have h := continuous_parametric_integral_of_continuous (μ:=μ) hf (isCompact_closedBall 0 1)
  have he : μ.restrict (closedBall 0 1) = μ := by
    rw [Measure.restrict_restrict measurableSet_closedBall, inter_eq_right.mpr ball_subset_closedBall]
  simp only [he] at h
  exact continuous_const.mul h

theorem chi_cont : Continuous (chi L i) := by
  unfold chi
  apply continuous_avg
  unfold Function.uncurry
  fun_prop

theorem shell_cont : Continuous (db L i) := by
  have hd : Continuous (dotChi L i) := by
    unfold dotChi
    apply continuous_avg
    unfold Function.uncurry
    fun_prop
  exact (continuous_const.mul (chi_cont L i)).mul hd

theorem shell_moment : db L i 0 = -(L^2)/((n:ℝ)+2) := by
  have h : chi L i 0 = 1 := by
    simp [chi,avg,Measure.real]
    exact inv_mul_cancel₀ (volume_pos n).ne'
  rw [db,h]
  have he : dotChi L i 0 = (-(L^2)/2)*avg (fun y : Carrier n => y i ^ 2) := by
    simp only [dotChi,avg,Real.sqrt_zero,zero_mul,sinc_zero,mul_one,
      show ∀ x : ℝ, -((L*x)^2)/2= -(L^2)/2*x^2 by intro x; ring,integral_const_mul]
    ring
  rw [he,moment]
  ring

theorem chi_deriv {v : ℝ} (hv : 0<v) : HasDerivAt (chi L i) (dotChi L i v) v := by
  let F (x : ℝ) (y : Carrier n) := cos (√x*(L*y i))
  let D (x : ℝ) (y : Carrier n) := -((L*y i)^2)/2 * sinc (√x*(L*y i))
  let B := ball (0 : Carrier n) 1
  have int {f : Carrier n → ℝ} (hf : Continuous f) : IntegrableOn f B :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hi : IntegrableOn (F v) B := int (by unfold F; fun_prop)
  have hb : IntegrableOn (fun y : Carrier n => |-((L*y i)^2)/2|) B := int (by fun_prop)
  have hm : ∀ᶠ x in 𝓝 v, AEStronglyMeasurable (F x) (volume.restrict B) :=
    Eventually.of_forall fun x => (show Continuous (F x) by unfold F; fun_prop).aestronglyMeasurable
  have hd : AEStronglyMeasurable (D v) (volume.restrict B) :=
    (show Continuous (D v) by unfold D; fun_prop).aestronglyMeasurable
  have he : HasDerivAt (fun x => ∫ y in B, F x y) (∫ y in B, D v y) v := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) hv hm hi hd _ hb _).2
    · exact ae_of_all _ fun y x _ => by
        unfold D; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_sinc_le_one _)
    · refine ae_of_all _ fun y x hx => ?_
      rw [mem_ball,Real.dist_eq,abs_lt] at hx
      have h : 0<x := by linarith
      convert ((Real.hasDerivAt_sqrt h.ne').mul_const (L*y i)).cos using 1
      unfold D
      by_cases h0 : L*y i=0
      · simp [h0]
      · rw [sinc_of_ne_zero (mul_ne_zero (sqrt_pos.mpr h).ne' h0)]
        field_simp
  exact he.const_mul _

theorem shell_deriv {v : ℝ} (hv : 0<v) :
    HasDerivAt (fun t => chi L i t ^ 2) (db L i v) v := by
  simpa [db] using (chi_deriv L i hv).pow 2

theorem shell_origin :
    HasDerivWithinAt (fun t => chi L i t ^ 2) (-(L^2)/((n:ℝ)+2)) (Ici 0) 0 := by
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioi 0)
  · exact fun x hx => (shell_deriv L i hx).differentiableAt.differentiableWithinAt
  · exact ((chi_cont L i).pow 2).continuousWithinAt
  · exact self_mem_nhdsWithin
  · rw [←shell_moment L i]
    apply ((shell_cont L i).continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (shell_deriv L i hv).deriv.symm

theorem shell_limit (b : Axes n) {m : ℝ} (hm : 0<m) (hL : 0<L) :
    Tendsto (fun U => ((rho b L m U 0 + correction b L m 0 (db L i) U)/rho b L m U 0-1)/U)
      (𝓝[>] 0) (𝓝 (-2*L^2/(3*((n:ℝ)+2)))) :=
  light_limit b hm hL (shell_cont L i).continuousOn (shell_moment L i)

end UV.EditionCut
