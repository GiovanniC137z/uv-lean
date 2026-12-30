import UV.AngularBridgeSpread
import UV.AngularWeightBound

/-! A radial excursion can be charged to one marked square displacement.
No equal-time or uniform-spacing assumption enters. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
open UV.ChargedSurvival UV.ExpandedNormalWord
namespace UV.AngularWord

local notation "R" => Ioc (0:ℝ) 1
local notation "μ" => radialMeasure
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

variable {n : ℕ}

def pen (P x : ℝ) := (2*x)^(-P)/x^2

theorem pre_interval {x : ℝ} (hx : x∈R) {z : Fin n → ℝ} (hz : ∀ i,z i∈R) :
    ∀ i,prepend x z i∈R := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [prepend] using hx
  simpa [prepend] using hz j

theorem add_pen (p : Fin (n+1) → ℝ) (hp : ∀ i,0≤p i)
    {x : ℝ} (hx : x∈R) {z : Fin n → ℝ} (hz : ∀ i,z i∈R) :
    weight (∑ a,p a) (2*x) ≤ radialWordWeight p (prepend x z) +
      ∑ i,ENNReal.ofReal (pen (∑ a,p a) x)*distSq x (z i) := by
  have hx0 := hx.1
  have hd : 0<2*x := by positivity
  by_cases h : ∀ i, z i≤2*x
  · apply le_add_right
    rw [←weight_at p hd]
    apply Finset.prod_le_prod'
    intro i _
    apply weight_anti (hp i) (pre_interval hx hz i).1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [prepend,Fin.cons_zero]
      linarith
    simpa [prepend] using h j
  push_neg at h
  obtain ⟨i,hi⟩ := h
  apply le_add_left
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i))
  rw [distSq,pen,weight,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (2*x)^(-(∑ a,p a))/x^2*x^2 := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx0.le (show x≤z i-x by linarith) _) (by positivity)

theorem charge_all {J : AngularCharge} (b : ChargedBasis J)
    (p u : Fin (n+1) → ℝ) (hp : ∀ i,0≤p i) (hu : ∀ i,0<u i)
    {x : ℝ} (hx : x∈R) :
    weight (∑ i,p i) (2*x)*heat (data b) (∑ i,u i) x x ≤
    (∫⁻ z,radialWordWeight p (prepend x z)*path (data b) u x x z ∂cube n) +
      ∑ _i : Fin n, ENNReal.ofReal (pen (∑ i,p i) x)*ENNReal.ofReal (8*√(∑ i,u i)) := by
  let P := ∑ i,p i
  let f := fun z => path (data b) u x x z
  let g := fun (i : Fin n) (z : Fin n → ℝ) => ENNReal.ofReal (pen P x)*(distSq x (z i)*f z)
  have hf := path_meas (data b) u x x
  have hg : ∀ i,Measurable (g i) := fun i =>
    measurable_const.mul (((distSq_meas x).comp (measurable_pi_apply i)).mul hf)
  rw [←path_integral _ u hu hx hx,←lintegral_const_mul _ hf]
  calc
    _ ≤ ∫⁻ z,radialWordWeight p (prepend x z)*f z + ∑ i,g i z ∂cube n := by
      apply lintegral_mono_ae
      filter_upwards [ae_cube n] with z hz
      have hh := mul_le_mul' (add_pen p hp hx hz) (le_refl (f z))
      rw [add_mul,Finset.sum_mul] at hh
      simpa only [g,P,mul_assoc] using hh
    _ ≤ _ := by
      rw [lintegral_add_right _ (Finset.measurable_sum _ (f:=g) (fun i _ => hg i)),
        lintegral_finset_sum _ (f:=g) (fun i _ => hg i)]
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro i _
      have hm : Measurable (fun z => distSq x (z i)*f z) :=
        ((distSq_meas x).comp (measurable_pi_apply i)).mul hf
      rw [show g i = fun z => ENNReal.ofReal (pen P x)*(distSq x (z i)*f z) from rfl,
        lintegral_const_mul _ hm]
      exact mul_le_mul' le_rfl (path_spread b hu hx i)

end UV.AngularWord
