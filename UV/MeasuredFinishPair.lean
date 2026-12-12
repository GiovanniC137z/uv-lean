import UV.RestShellEntire
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! Direct tests of the 248-dimensional light-shell mark. A bound
using only the unit ball support is slightly less sharp than the exact
variance. One extra short interval suffices with that bound. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real ProbabilityTheory Filter
open RestShell DiracTransfer
open scoped Topology

theorem mark_lower (y : ℝ) : 1-y^2/496≤ballMark y := by
  let f := fun (i : Fin 248) (w : BallSpace) => cos (y*w i)
  have hi (i) : Integrable (f i) shell := by
    apply (integrable_const 1).mono' (show Continuous (f i) by unfold f; fun_prop).aestronglyMeasurable
    filter_upwards with w
    exact (Real.norm_eq_abs _).trans_le (abs_cos_le_one _)
  have he (i) : (∫ w, f i w ∂shell)=ballMark y := by
    rw [ballMark,normal_shell_characteristic_radial
      (p:=EuclideanSpace.single (0:Fin 248) y) (q:=EuclideanSpace.single i y)
      (by simp [EuclideanSpace.norm_single]),normal_shell_axis_cosine]
  have hw : ∀ᵐ w ∂shell, ‖w‖<1 := by
    simpa [Metric.mem_ball] using (ae_cond_mem (μ:=(volume : Measure BallSpace))
      (s:=Metric.ball (0:BallSpace) 1) measurableSet_ball)
  have h : (∫ _ : BallSpace, (248-y^2/2) ∂shell) ≤ ∫ w, ∑ i, f i w ∂shell := by
    apply integral_mono_ae (integrable_const _) (integrable_finset_sum _ (fun i _ => hi i))
    filter_upwards [hw] with w hw'
    have hh : 248-y^2/2 ≤ ∑ i : Fin 248, (1-(y*w i)^2/2) := by
      have hw2 := sq_le_sq₀ (norm_nonneg w) zero_le_one |>.mpr hw'.le
      rw [EuclideanSpace.norm_sq_eq] at hw2
      simp only [Real.norm_eq_abs,sq_abs,one_pow] at hw2
      simp only [mul_pow,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,←Finset.sum_div,←Finset.mul_sum]
      norm_num
      nlinarith [mul_le_mul_of_nonneg_left hw2 (sq_nonneg y)]
    exact hh.trans (Finset.sum_le_sum fun i _ => one_sub_sq_div_two_le_cos)
  rw [integral_finset_sum _ (fun i _ => hi i)] at h
  simp [he] at h
  linarith

def zeroTransfer (j : ℝ) := 2*(√(1+j^2)-1)

theorem mark_zero_at_bessel {j : ℝ} (hj : 0<j) (h : normalBesselJPoisson 124 j = 0) :
    0<zeroTransfer j ∧ lightMark 1 1 (zeroTransfer j) = 0 := by
  have ht := sq_sqrt (by positivity : 0≤1+j^2)
  have hs : 1<√(1+j^2) := by nlinarith [sqrt_nonneg (1+j^2),sq_pos_of_pos hj]
  refine ⟨by unfold zeroTransfer; linarith,?_⟩
  have eq : zeroTransfer j*(1+zeroTransfer j/(4*(1:ℝ)^2))=j^2 := by
    unfold zeroTransfer; nlinarith
  rw [lightMark,eq,sqrt_sq hj.le,one_mul,ballMark,
    (normal_shell_poisson_formula (Fin 248) (by simp)).2 _
      (by rw [Ne,EuclideanSpace.single_eq_zero_iff]; exact hj.ne')]
  simp [EuclideanSpace.norm_single,abs_of_pos hj]
  norm_num
  simp [h]

def rootTerms (h x j b R D : ℝ) := h^2*b + 8*h*j - 4/3*x*R*h^2*D

theorem rooted_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {j : ℝ} (hj : 0<j) (h : normalBesselJPoisson 124 j = 0)
    (g chord bubble R D : Ω→ℝ) :
    let X := zeroTransfer j
    (∫ y, rootTerms (lightMark 1 1 X * g y) X (chord y) (bubble y) (R y) (D y) ∂μ) /
      (16*π^2*X) = 0 := by
  simp [rootTerms,(mark_zero_at_bessel hj h).2]

def openPair (s : ℝ) :=
  (1+2/s)*√(1-4/s)*ballMark (√(s*(s/4-1)))^2/s

theorem open_pair_continuous : ContinuousOn openPair (Ici 4) := by
  have hc : Continuous ballMark := by
    unfold ballMark
    have hj : Continuous (fun u : ℝ => EuclideanSpace.single (0:Fin 248) u) := by
      have ev : (fun u : ℝ => EuclideanSpace.single (0:Fin 248) u) =
          fun u : ℝ => u • EuclideanSpace.single (0:Fin 248) (1:ℝ) := by
        ext u i
        simp [EuclideanSpace.single_apply]
      rw [ev]; fun_prop
    exact Complex.continuous_re.comp (normal_shell_characteristic_continuous.comp hj)
  apply ContinuousOn.div _ continuousOn_id (fun x hx => by change 4≤x at hx; change x≠0; linarith)
  apply ContinuousOn.mul _ ((hc.comp (by fun_prop : Continuous (fun s : ℝ => √(s*(s/4-1))))).continuousOn.pow 2)
  apply ContinuousOn.mul (continuousOn_const.add (continuousOn_const.div continuousOn_id
    (fun x hx => by change 4≤x at hx; change x≠0; linarith)))
  exact (continuousOn_const.sub (continuousOn_const.div continuousOn_id
    (fun x hx => by change 4≤x at hx; change x≠0; linarith))).sqrt

theorem open_pair_nonneg {s : ℝ} (hs : 4≤s) : 0≤openPair s := by
  unfold openPair; have : 0<s := by linarith
  positivity

theorem open_pair_integrable : IntegrableOn openPair (Ioi 4) := by
  obtain ⟨C,hC,h⟩ := normal_shell_characteristic_decay (Fin 248) (by simp)
  have hd (x : ℝ) (hx : x∈Ici (4:ℝ)) :
      HasDerivAt (fun y => -(8*C)/y) (8*C/x^2) x := by
    have hp : 0<x := by change 4≤x at hx; linarith
    convert (hasDerivAt_const x (-(8*C))).div (hasDerivAt_id' x) hp.ne' using 1
    ring
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun x _ => by positivity)
    (tendsto_const_nhds.div_atTop tendsto_id)
  refine hi.mono' (open_pair_continuous.mono Ioi_subset_Ici_self |>.aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 4<x := hx
  have hp : 0<x := by linarith
  rw [norm_eq_abs,abs_of_nonneg (open_pair_nonneg hx'.le)]
  let v := √(x*(x/4-1))
  let p := EuclideanSpace.single (0:Fin 248) v
  have hv : 0≤v := sqrt_nonneg _
  have he : ‖p‖=v := by simp [p,EuclideanSpace.norm_single,abs_of_nonneg hv]
  have h1 : |ballMark v| ≤ 1 := (Complex.abs_re_le_norm _).trans (normal_shell_characteristic_le_one p)
  have h2 : |ballMark v| ≤ C/(1+v)^2 := (Complex.abs_re_le_norm _).trans (by simpa [he] using h p)
  have hv2 : x/4 ≤ (1+v)^2 := by
    have e : v^2=x*(x/4-1) := sq_sqrt (mul_nonneg hp.le (by linarith))
    nlinarith [sq_nonneg (x-4)]
  have h3 : ballMark v ^ 2 ≤ 4*C/x := by
    refine le_trans ?_ (show C/(1+v)^2 ≤ 4*C/x by
      rw [div_le_div_iff₀ (by positivity) hp]; nlinarith [mul_le_mul_of_nonneg_left hv2 hC.le])
    rw [←sq_abs,sq]; exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans h2
  have hh : (1+2/x)*√(1-4/x) ≤ 2 := by
    apply le_trans (mul_le_of_le_one_right (by positivity) (sqrt_le_one.mpr (by simp; positivity)))
    have : 2/x≤1 := (div_le_one hp).mpr (by linarith)
    linarith
  unfold openPair
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul hh h3 (sq_nonneg _) (by norm_num)) hp.le) ?_
  field_simp; linarith

end UV.MeasuredFinish
