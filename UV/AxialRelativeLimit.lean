import UV.AxialShiftTrace

/-! Punctured two-sided asymptotic for the relative inverse. The zero harmonic supplies the full leading coefficient. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

open UV.ExpandedRadialOperator UV.ThermalPair.Duhamel


theorem difference_split (h : |b|≤1/2) :
    Summable (term b) ∧ difference b=(F 0-F (-b))+(∑' j,tailTerm b j) := by
  let D (j : ℤ) := if j=0 then (F 0-F (-b)) else 0
  have hD : HasSum D (F 0-F (-b)) := hasSum_ite_eq 0 _
  have he : term b=fun j => D j+tailTerm b j := by
    funext j
    by_cases hj : j=0 <;> simp [D,tailTerm,hj,term]
  have ht := hD.add (tail_estimate h).1.hasSum
  rw [difference,he]
  exact ⟨ht.summable,ht.tsum_eq⟩

theorem small : ∀ᶠ b : ℝ in 𝓝[≠] 0,b≠0 ∧ |b|≤1/2 := by
  have h := Metric.ball_mem_nhds (0:ℝ) (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h] with a ha ha'
  exact ⟨ha,le_of_lt (by simpa [Metric.mem_ball,Real.dist_eq] using ha')⟩

theorem scaled_tail : Tendsto (fun a => (∑' j,tailTerm a j)/scale a^(2/3:ℝ))
    (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto (fun a => (12/5)*scale a^(1/3:ℝ)*weightSum) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun a => (12/5)*scale a^(1/3:ℝ)*weightSum) 0 := by
      unfold scale
      exact (continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inr (by norm_num)))).mul continuousAt_const
    simpa [scale,Real.zero_rpow] using hc.continuousWithinAt (s:={(0:ℝ)}ᶜ) |>.tendsto
  apply squeeze_zero_norm' _ h
  filter_upwards [small] with a ha
  have hp : 0<scale a := by have := ha.1;unfold scale;positivity
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (Real.rpow_pos_of_pos hp _)]
  have hb : |∑' j,tailTerm a j|≤∑' j,|tailTerm a j| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (tail_estimate ha.2).1.norm
  refine (div_le_div_of_nonneg_right (hb.trans
    (tail_estimate ha.2).2) (by positivity)).trans_eq ?_
  rw [div_eq_iff (by positivity)]
  calc
    _ = (12/5)*scale a*weightSum := by unfold scale;ring
    _ = _ := by
      rw [show (12/5)*scale a^(1/3:ℝ)*weightSum*scale a^(2/3:ℝ)=
        (12/5)*(scale a^(1/3:ℝ)*scale a^(2/3:ℝ))*weightSum by ring,
        ←rpow_add hp,show (1/3+2/3:ℝ)=1 by norm_num,rpow_one]

def leading (a : ℝ) := Gamma (1/3)/10 * (2* |a| /3)^(2/3:ℝ)

theorem relative_limit : Tendsto (fun a => difference a/leading a) (𝓝[≠] 0) (𝓝 1) := by
  have hs : Tendsto (fun a => (F 0-F (-a))/scale a^(2/3:ℝ)) (𝓝[≠] 0) (𝓝 (Gamma (1/3)/10)) := by
    have h := (scaled_gamma.comp (show Tendsto (fun a : ℝ => -a) (𝓝[≠] 0) (𝓝 0)
      by simpa using (show Tendsto (fun x : ℝ => -x) (𝓝[≠] 0) (𝓝 (-0)) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id.neg))).div_const 10
    refine h.congr' ?_
    filter_upwards [small] with a ha
    have hp : 0<scale a := by have := ha.1;unfold scale;positivity
    rw [scaled_loss (neg_ne_zero.mpr ha.1),show scale (-a)=scale a by simp [scale]]
    dsimp only [Function.comp_apply]
    field_simp
  have hn : Gamma (1/3)/10≠0 := (div_pos (Gamma_pos_of_pos (by norm_num)) (by norm_num)).ne'
  have ht := (hs.add scaled_tail).div_const (Gamma (1/3)/10)
  rw [add_zero,div_self hn] at ht
  refine ht.congr' ?_
  filter_upwards [small] with a ha
  rw [(difference_split ha.2).2,←add_div,leading]
  unfold scale
  ring

end UV.AxialGreen
