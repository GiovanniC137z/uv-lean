import UV.AxialMetric
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Square completion on every finite subinterval. A violation of the trace lower bound would force positive energy density on the whole half-line. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.HolonomyBoundary

open UV.RoughCurvature UV.ExpandedNormalWord UV.AbsoluteContinuity
variable {b r t a : ℝ} {v : ℝ → ℝ}

def Admitted (b : ℝ) (v : ℝ → ℝ) :=
  (∀ t>0, AbsolutelyContinuousOnInterval v 0 t) ∧ IntegrableOn (density b v) (Ioi 0)

theorem density_nn (b : ℝ) (v : ℝ → ℝ) (t : ℝ) : 0≤density b v t := by
  unfold density
  positivity

def flux (b : ℝ) (v : ℝ → ℝ) (t : ℝ) := 2*b*v t*deriv v t

theorem flux_bound (b : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    ‖flux b v t‖ ≤ density b v t := by
  rw [Real.norm_eq_abs,abs_le,flux,density]
  constructor <;> nlinarith only [sq_nonneg (deriv v t - b*v t),sq_nonneg (deriv v t + b*v t)]

theorem flux_integrable (h : Admitted b v) (ht : 0<t) :
    IntegrableOn (flux b v) (Ioc 0 t) := by
  have hm := (h.1 t ht).continuousOn
  rw [uIcc_of_le ht.le] at hm
  have hmeas : AEStronglyMeasurable v (volume.restrict (Ioc 0 t)) :=
    (hm.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine (h.2.mono_set Ioc_subset_Ioi_self).mono' ?_ (.of_forall (flux_bound b v))
  exact (aestronglyMeasurable_const.mul hmeas).mul (measurable_deriv v).aestronglyMeasurable

theorem boundary (h : Admitted b v) (ht : 0<t) :
    b*(v 0)^2 - b*(v t)^2 ≤ ∫ z in Ioi 0, density b v z := by
  have hc := h.1 t ht
  have hi := flux_integrable h ht
  have hD : AbsolutelyContinuousOnInterval (fun z => b*(v z*v z)) 0 t :=
    (show AbsolutelyContinuousOnInterval (fun _ => b) 0 t from
      (LipschitzWith.const b).lipschitzOnWith.absolutelyContinuousOnInterval).fun_mul
        (hc.fun_mul hc)
  have he : (∫ z in (0:ℝ)..t, flux b v z) = b*(v t*v t)-b*(v 0*v 0) := by
    apply integral_eq_sub_of_ac_hasDeriv_ae hD ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hi)
    filter_upwards [ac_ae_hasDerivAt hc] with z hz
    apply ((hz.fun_mul hz).const_mul b).congr_deriv
    unfold flux
    ring
  rw [intervalIntegral.integral_of_le ht.le] at he
  have hh : (∫ z in Ioc 0 t, -flux b v z) ≤ ∫ z in Ioc 0 t, density b v z := by
    exact integral_mono hi.neg (h.2.mono_set Ioc_subset_Ioi_self) (fun z =>
      (neg_le_abs _).trans ((Real.norm_eq_abs _).symm.le.trans (flux_bound b v z)))
  rw [integral_neg,he] at hh
  refine le_trans ?_ (setIntegral_mono_set h.2
    (.of_forall fun z => density_nn _ _ _) (Eventually.of_forall (fun _ h => Ioc_subset_Ioi_self (h : _∈Ioc 0 t))))
  change _ ≤ ∫ z in Ioc 0 t, density b v z
  linarith only [hh]

theorem lower (h : Admitted b v) (hb : 0≤b) :
    b*(v 0)^2 ≤ ∫ z in Ioi 0,density b v z := by
  rcases hb.eq_or_lt with h0|h0
  · rw [←h0,zero_mul]
    exact integral_nonneg (density_nn _ _)
  by_contra! he
  let c := b*(v 0)^2-∫ z in Ioi 0,density b v z
  have hc : 0<c := sub_pos.mpr he
  have hconst : IntegrableOn (fun _ => b*c) (Ioi (0:ℝ)) := by
    apply h.2.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have h1 : c ≤ b*(v z)^2 := by
      unfold c
      linarith [boundary h hz]
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos h0 hc),density]
    nlinarith only [mul_le_mul_of_nonneg_left h1 hb,sq_nonneg (deriv v z)]
  have hn := (integrableOn_const_iff (C:=b*c)).mp hconst
  simpa only [Real.volume_Ioi,lt_self_iff_false] using
    hn.resolve_left (by simpa using (mul_pos h0 hc).ne')

end UV.HolonomyBoundary
