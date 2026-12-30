import UV.MovingLaw
import UV.MovingBound
import UV.MovingAdmission

/-! Both estimates for one and the same switching family. The constant is independent of every sufficiently small real radius h. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


variable {u χ : ℝ → ℝ} {d : ℝ}


def Estimate (q C h : ℝ) (f w : ℝ → ℝ) :=
  GroundLaw f q w ∧ action f (deriv f) ≤ C/h ∧
    C⁻¹*h^3*exp (-C/h) ≤ ∫ y in Icc h (2*h),w y

theorem uniform_family (D : Switch d u χ) (hq : 0<q) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∃ w, Estimate q C h (metric u χ h) w := by
  obtain ⟨M,hm,hu,hv⟩ := shapes_bounded D
  obtain ⟨c,hc,hl⟩ := lower D
  obtain ⟨b,hb,hb1,hw⟩ := fixed_window D
  let C := max (budget M c) (max (2*q/c) (M/c))
  have h0 : M/c≤C := (le_max_right ..).trans (le_max_right ..)
  have h1 : 2*q/c≤C := (le_max_left ..).trans (le_max_right ..)
  have h2 : budget M c≤C := le_max_left ..
  have cp := (div_pos hm hc).trans_le h0
  refine ⟨C,cp,?_⟩
  have hz : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd : Tendsto (fun h => 2*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using hz.const_mul 2
  have he : Tendsto (fun h => (3*π^2/b^2+4*q^2)*(M*h^2)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((((hz.pow 2).const_mul M).pow 2).const_mul (3*π^2/b^2+4*q^2))
  filter_upwards [self_mem_nhdsWithin,hd.eventually_lt_const D.radius,
    hd.eventually_lt_const (by norm_num : (0:ℝ)<1/2),he.eventually_lt_const (sq_pos_of_pos hq)]
      with h (hh : 0<h) hr hhalf he'
  obtain ⟨ha,hs⟩ := uniform D hm hu hv hh hr
  obtain ⟨A,hle⟩ := admitted D hh hr hc (fun y hy => (ha y hy).2) (hl h hh hr)
  obtain ⟨w,H,hmass⟩ := from_metric A hq hb (by linarith) (hw h hh hhalf)
    hh (by linarith) hm hc (fun y hy => (ha y hy).1) (hl h hh hr) hs he'
  refine ⟨w,H,hle.trans (div_le_div_of_nonneg_right h2 hh.le),le_trans ?_ hmass⟩
  have hinv : C⁻¹ ≤ c/M := by
    rw [←inv_div]
    exact (inv_le_inv₀ cp (div_pos hm hc)).mpr h0
  exact mul_le_mul (mul_le_mul_of_nonneg_right hinv (by positivity))
    (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h1) hh.le))
    (exp_pos _).le (by positivity)

end UV.MovingCollar
