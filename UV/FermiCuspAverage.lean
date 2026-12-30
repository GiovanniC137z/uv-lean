import UV.FermiCuspEnvelope

/-! Removing just the zero Fourier mode gives a differentiable
remainder, uniformly Lipschitz at scale ℓ on the angle chart. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace UV.Length

theorem local_average {F D : ℝ → ℝ → ℝ} {B : ℝ → ℝ} {S : Set ℝ} (ho : IsOpen S)
    (hf : ∀ x ∈ S, IntegrableOn (F x) (Ioi 0)) (hi : IntegrableOn B (Ioi 0))
    (hd : ∀ t, 0 < t → ∀ x ∈ S, HasDerivAt (fun s => F s t) (D x t) x)
    (hb : ∀ t, 0 < t → ∀ x ∈ S, ‖D x t‖ ≤ B t) {x : ℝ} (hx : x ∈ S) :
    IntegrableOn (D x) (Ioi 0) ∧
    HasDerivAt (fun y => ∫ t in Ioi (0:ℝ), F y t) (∫ t in Ioi (0:ℝ), D x t) x := by
  classical
  obtain ⟨ε,he,hs⟩ := Metric.isOpen_iff.mp ho x hx
  have hD : AEStronglyMeasurable (D x) (volume.restrict (Ioi 0)) := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ))
      (f:=fun z t => if x+z ∈ S then z⁻¹ • (F (x+z) t - F x t) else 0) ?_ ?_
    · intro z
      by_cases hz : x+z ∈ S
      · simp only [if_pos hz]
        exact (((hf (x+z) hz).sub (hf x hx)).aestronglyMeasurable.const_smul z⁻¹)
      simp only [if_neg hz]
      exact aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine (hd t ht x hx).tendsto_slope_zero.congr' ?_
    have H : Tendsto (fun z : ℝ => x+z) (𝓝[≠] 0) (𝓝 x) := by
      simpa only [add_zero] using (tendsto_const_nhds (x:=x)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0))
    filter_upwards [H.eventually (ho.mem_nhds hx)] with z hz using (if_pos hz).symm
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le he
    (Filter.Eventually.mono (ho.mem_nhds hx) fun y hy => (hf y hy).aestronglyMeasurable) (hf x hx) hD
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht y hy => hb t ht y (hs hy)) hi
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht y hy => hd t ht y (hs hy))

def stripped (h l θ : ℝ) := logTrace h l 0 θ - logTerm (l*(|θ|/h))
def residualPrice (h : ℝ) := ∫ t in Ioi (0:ℝ), cushion h t

theorem stripped_integral {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (θ : ℝ) :
    IntegrableOn (residual h l θ) (Ioi 0) ∧
    stripped h l θ = ∫ t in Ioi (0:ℝ), residual h l θ t := by
  have hs := heat_integrable hh hl 0 θ
  have hz := heat_log_integrable hl (|θ|/h)
  unfold residual stripped
  simp_rw [mode_zero]
  rw [integral_sub hs hz,heat_log hl (by positivity),←(spectral_trace hh hl 0 θ).tsum_eq]
  exact ⟨hs.sub hz,rfl⟩

theorem stripped_deriv {h l θ : ℝ} (hh : 0 < h) (hl : 0 < l) (hθ : θ ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (stripped h l) (∫ t in Ioi (0:ℝ), residualD h l θ t) θ ∧
    ‖∫ t in Ioi (0:ℝ), residualD h l θ t‖ ≤ l*residualPrice h := by
  have hv := (cushion_int hh).const_mul l
  have b (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) := residual_bound hh hl ht hx
  have hz := local_average (F:=residual h l) (D:=residualD h l) isOpen_Ioo
    (fun x _ => (stripped_integral hh hl x).1) hv
    (fun _ ht x _ => residual_deriv hh ht l x) b hθ
  have hE : stripped h l = fun x => ∫ t in Ioi (0:ℝ), residual h l x t :=
    funext (fun x => (stripped_integral hh hl x).2)
  rw [hE]
  refine ⟨hz.2,(norm_integral_le_integral_norm _).trans ?_⟩
  unfold residualPrice
  rw [← integral_const_mul]
  refine integral_mono_ae hz.1.norm hv ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using b t ht θ hθ

theorem residualD_zero (h l t : ℝ) : residualD h l 0 t = 0 := by
  simp [residualD,modeD,heatD,wave1]

theorem residualPrice_nonnegative {h : ℝ} (hh : 0 < h) : 0 ≤ residualPrice h := by
  have b := (stripped_deriv hh zero_lt_one (show (0:ℝ) ∈ Ioo (-1) 1 by norm_num)).2
  simpa only [one_mul] using (norm_nonneg _).trans b

end UV.Length
