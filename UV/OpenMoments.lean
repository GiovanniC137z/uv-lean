import UV.OpenScalar

/-! All inverse radial moments exist under the same law. Explicit power bounds on the opposite-chirality coefficient. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkGround
namespace UV.OpenRadial
variable {α p A m r z : ℝ}



variable {w : ℝ → ℝ} {N : ℝ}

theorem sharp_exp {c x : ℝ} (hc : 0<c) (hx : 0<x) (hN : 0<N) :
    x^N*exp (-(c*x)) ≤ (N/c)^N*exp (-N) := by
  have H := log_le_sub_one_of_pos (show 0<x/(N/c) by positivity)
  rw [log_div hx.ne' (by positivity),div_div_eq_mul_div] at H
  rw [rpow_def_of_pos hx,rpow_def_of_pos (by positivity),←exp_add,←exp_add,exp_le_exp]
  have h := mul_le_mul_of_nonneg_right H hN.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hN.ne',one_mul] at h
  linarith

theorem Tip.moments (hw : Tip p A w) (hp : 0<p) (hA : 0<A) (hN : 0<N) :
    IntegrableOn (fun r => w r*r^(-N)) unitBand := by
  obtain ⟨B,hB,hb⟩ := hw.margin hp hA (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  let c : ℝ := (1-1/2)*A
  have hc : 0<c := by dsimp [c]; positivity
  have hms := hw.integrable.aestronglyMeasurable.mul (measurable_id.pow_const (-N)).aestronglyMeasurable
  refine (((integrable_const (1:ℝ)).add (hw.integrable.integrable.const_mul B)).mul_const
    (((N/p)/c)^(N/p)*exp (-(N/p)))).mono' hms ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with r hr
  have hr0 := hr.1
  have hnn := hw.nonneg r
  change ‖w r * r^(-N)‖ ≤ (1+B*w r)*_
  rw [Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_right (hb r hr) (rpow_nonneg hr0.le (-N))).trans
  rw [mul_assoc,mul_comm (exp _)]
  have hc' := sharp_exp hc (rpow_pos_of_pos hr0 (-p)) (div_pos hN hp)
  rw [←rpow_mul hr0.le,show -p*(N/p)=-N by field_simp] at hc'
  exact mul_le_mul_of_nonneg_left hc' (by positivity)

theorem Tip.envelope (hw : Tip p A w) (hm : 0<m) (ha : 0<α) (hp : 0<p) (hA : 0<A)
    (hN : 0<N) (hz : 0<z) :
    z^N*vector α m w z ≤ (N^N*exp (-N)/m^2) * ∫ r in unitBand, w r * r^(-(α*N)) := by
  rw [vector,←integral_const_mul,←integral_const_mul]
  apply setIntegral_mono_on ((hw.integral α hm hz.le).const_mul _)
    ((hw.moments hp hA (mul_pos ha hN)).const_mul _) measurableSet_Ioc
  intro r hr
  have hr0 := hr.1
  have hw0 := hw.nonneg r
  have hs := sharp_exp one_pos (mul_pos hz (rpow_pos_of_pos hr0 α)) hN
  rw [one_mul,div_one,mul_rpow hz.le (rpow_nonneg hr0.le _),←rpow_mul hr0.le] at hs
  have H : z^N*heat α z r ≤ N^N*exp (-N)*r^(-(α*N)) := by
    rw [rpow_neg hr0.le,←div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (by unfold heat; linarith only [hs])
  rw [marked,←mul_div_assoc,←mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_left H hw0]) (by positivity)
    (denom_lower _ _ _ hz.le)

end UV.OpenRadial
