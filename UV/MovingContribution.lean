import UV.MovingCharge

/-! A lower bound on each weighted integral. Extended values keep the statement valid even when a single free mass is already infinite. -/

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

open UV.HeatLinkDeterminant
variable {m κ α C : ℝ} {w : ℝ → ℝ} {B : NormalReciprocalBasis}


def contribution (B : NormalReciprocalBasis) (m κ α h : ℝ) (f w : ℝ → ℝ) :=
  ∫⁻ y in Ioc (0:ℝ) 1, ENNReal.ofReal
    (h*exp (-action f (deriv f)+ radialVacuumLog B m κ (y^α))*w y)

theorem gain (hh : 0<h) (hc : 0<C) :
    1/(120*C*h) ≤ h*exp (-C/h+(2*C+1)/h)*(C⁻¹*h^3*exp (-C/h)) := by
  have H := pow_div_factorial_le_exp (1/h) (by positivity) 5
  norm_num [Nat.factorial] at H
  calc
    _ = (1/h)^5/120*(h^4/C) := by field_simp
    _ ≤ exp (1/h)*(h^4/C) := mul_le_mul_of_nonneg_right (by simpa using H) (by positivity)
    _ = _ := by
      rw [show (1:ℝ)/h=-C/h+(2*C+1)/h+-C/h by ring,exp_add]
      ring

theorem contribution_lower (he : Estimate q C h f w) (hh : 0<h) (hh1 : 2*h≤1) (hc : 0<C)
    (hz : ∀ y∈Icc h (2*h),(2*C+1)/h ≤ radialVacuumLog B m κ (y^α)) :
    ENNReal.ofReal (1/(120*C*h)) ≤ contribution B m κ α h f w := by
  obtain ⟨⟨D,hq,hw,hn,_⟩,ha,hm⟩ := he
  let K := h*exp (-C/h+(2*C+1)/h)
  have hp : 0<K := by unfold K;positivity
  have hs : Icc h (2*h) ⊆ Ioc (0:ℝ) 1 := fun _ hy => ⟨hh.trans_le hy.1,hy.2.trans hh1⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ((gain hh hc).trans
    (mul_le_mul_of_nonneg_left hm hp.le))) ?_
  rw [←integral_const_mul,ofReal_integral_eq_lintegral_ofReal
    (hw.continuousOn.integrableOn_Icc.const_mul K) ?_]
  · unfold contribution
    refine le_trans ?_ (lintegral_mono_set hs)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add
        (by rw [neg_div];exact neg_le_neg ha) (hz _ hy))) hh.le) (hn _ (hs hy)))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact mul_nonneg hp.le (hn _ (hs hy))

end UV.MovingCollar
