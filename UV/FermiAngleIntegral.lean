import UV.FermiAngleWaves
import UV.FermiLengthTrace
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation at positive mass. Both angular derivatives use the
same integrable bound, independent of the angle. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace UV.Length

theorem average_derivative {F D : ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    (hf : ∀ x, IntegrableOn (F x) (Ioi 0)) (hi : IntegrableOn B (Ioi 0))
    (hd : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => F s t) (D x t) x)
    (hb : ∀ t, 0 < t → ∀ x, ‖D x t‖ ≤ B t) (x : ℝ) :
    IntegrableOn (D x) (Ioi 0) ∧
    HasDerivAt (fun y => ∫ t in Ioi (0:ℝ), F y t) (∫ t in Ioi (0:ℝ), D x t) x := by
  have hD : AEStronglyMeasurable (D x) (volume.restrict (Ioi 0)) := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ))
      (f:=fun z t => z⁻¹ • (F (x+z) t - F x t))
      (fun z => (((hf (x+z)).sub (hf x)).aestronglyMeasurable.const_smul z⁻¹)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
      (hd t ht x).tendsto_slope_zero
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le zero_lt_one
    (.of_forall fun x => (hf x).aestronglyMeasurable) (hf x) hD
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht y _ => hb t ht y) hi
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht y _ => hd t ht y)

def slopePrice (h l m t : ℝ) := prefactor l t * exp (-m^2*t) * (volumeFactor h/t^2) * waveCost h t
def slopeCap (h m : ℝ) := 32/h^2 * (m^2)⁻¹ * (shell (h/2) / shell h)

theorem slope_cap {h l m t : ℝ} (hh : 0 < h) (hl : 0 < l) (hm : 0 < m) (ht : 0 < t) :
    slopePrice h l m t ≤ l*(slopeCap h m*errorBound h t) := by
  have hte : t * exp (-m^2*t) ≤ (m^2)⁻¹ := by
    rw [neg_mul,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _),
      inv_mul_eq_div,le_div_iff₀ (by positivity)]
    linarith [add_one_le_exp (m^2*t)]
  have hal : 0 < shell (h/2) := shell_pos _
  have hs : shell h ≠ 0 := (shell_pos h).ne'
  have hv : 0 < volumeFactor h := by unfold volumeFactor; positivity
  let U := prefactor l t*(volumeFactor h/t^2)*(32/h^2)*exp (-h^2/(8*t))*(shell (h/2)*(1+t^2))
  have hu : 0 < U := by unfold U prefactor; positivity
  calc
    _ = (t*exp (-m^2*t))*U := by unfold slopePrice waveCost U; ring
    _ ≤ (m^2)⁻¹*U := mul_le_mul_of_nonneg_right hte hu.le
    _ = _ := by
      unfold U prefactor errorBound slopeCap A
      rw [weight_identity ht]
      unfold UV.SewnScalar.w
      rw [show -(h^2/4)*1^2/(2*t)-0^2*t = -h^2/(8*t) by ring,
        show -(h^2/2)/(4*t) = -h^2/(8*t) by ring,show -(0:ℝ)^2*t = 0 by ring,exp_zero]
      field_simp

def heatD (wave : ℝ → ℝ → ℝ → Grid → ℝ) (h l m θ t : ℝ) :=
  density l t*exp (-m^2*t)*(volumeFactor h/t^2)*(∑' n, wave h t θ n)

theorem heatD_bound {h l m t : ℝ} (hh : 0 < h) (hl : 0 < l) (hm : 0 < m) (ht : 0 < t)
    (θ : ℝ) (W : ℝ → ℝ → ℝ → Grid → ℝ) (hW : ‖∑' n, W h t θ n‖ ≤ waveCost h t) :
    ‖heatD W h l m θ t‖ ≤ l*(slopeCap h m*errorBound h t) := by
  have hv : 0 < volumeFactor h := by unfold volumeFactor; positivity
  have h0 := (density_bound hl ht).1
  rw [heatD,norm_mul,norm_of_nonneg (by positivity)]
  apply le_trans _ (slope_cap hh hl hm ht)
  unfold slopePrice
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (density_prefactor hl ht)
        (exp_pos _).le) (by positivity)) hW (norm_nonneg _) (by unfold prefactor; positivity)

theorem heat_derivs {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (l m θ : ℝ) :
    HasDerivAt (fun x => heat h l m x t) (heatD wave1 h l m θ t) θ ∧
    HasDerivAt (fun x => heatD wave1 h l m x t) (heatD wave2 h l m θ t) θ := by
  have e := waves hh ht θ
  constructor
  · unfold heat
    simp_rw [poisson hh ht,←mul_assoc]
    exact e.1.const_mul _
  exact e.2.1.const_mul _

end UV.Length
