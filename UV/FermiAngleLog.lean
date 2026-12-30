import UV.FermiAngleIntegral
import UV.FermiLengthExpansion

/-! Uncut length-by-length derivatives of the angle response. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace UV.Length

def angularFirst (h l m θ : ℝ) := ∫ t in Ioi (0:ℝ), heatD wave1 h l m θ t
def angularSecond (h l m θ : ℝ) := ∫ t in Ioi (0:ℝ), heatD wave2 h l m θ t
def angleBound (h m : ℝ) := slopeCap h m * windingConstant h

private theorem envelope_integral (f : ℝ → ℝ) (hf : IntegrableOn f (Ioi 0))
    (a b : ℝ) (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi 0))
    (hb : ∀ t, 0 < t → ‖f t‖ ≤ a*(b*g t)) :
    ‖∫ t in Ioi (0:ℝ), f t‖ ≤ a*(b*∫ t in Ioi (0:ℝ), g t) := by
  have ie : IntegrableOn (fun t => a*(b*g t)) (Ioi 0) :=
    (hg.const_mul b).const_mul a
  have e : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖f t‖ ≤ a*(b*g t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hb t ht
  have p := integral_mono_ae hf.norm ie e
  rw [integral_const_mul,integral_const_mul] at p
  exact (norm_integral_le_integral_norm _).trans p

set_option maxHeartbeats 350000 in
theorem log_derivatives {h l m : ℝ} (hh : 0 < h) (hl : 0 < l) (hm : 0 < m) (θ : ℝ) :
    HasDerivAt (logTrace h l m) (angularFirst h l m θ) θ ∧
    HasDerivAt (angularFirst h l m) (angularSecond h l m θ) θ ∧
    ‖angularFirst h l m θ‖ ≤ l*angleBound h m ∧
    ‖angularSecond h l m θ‖ ≤ l*angleBound h m := by
  let B := fun t => l*(slopeCap h m*errorBound h t)
  have hi : IntegrableOn B (Ioi 0) := ((error_int hh).const_mul (slopeCap h m)).const_mul l
  have h1 (t : ℝ) (ht : 0 < t) (x : ℝ) := heatD_bound hh hl hm ht x wave1 (waves hh ht x).2.2.1
  have h2 (t : ℝ) (ht : 0 < t) (x : ℝ) := heatD_bound hh hl hm ht x wave2 (waves hh ht x).2.2.2
  have hd := average_derivative (F:=heat h l m) (D:=heatD wave1 h l m) (heat_integrable hh hl m) hi
    (fun _ ht x => (heat_derivs hh ht l m x).1) h1
  have he := average_derivative (F:=heatD wave1 h l m) (D:=heatD wave2 h l m) (fun x => (hd x).1) hi
    (fun _ ht x => (heat_derivs hh ht l m x).2) h2 θ
  have b1 := envelope_integral (heatD wave1 h l m θ) (hd θ).1 l (slopeCap h m)
    (errorBound h) (error_int hh) (fun t ht => h1 t ht θ)
  have b2 := envelope_integral (heatD wave2 h l m θ) he.1 l (slopeCap h m)
    (errorBound h) (error_int hh) (fun t ht => h2 t ht θ)
  have e : logTrace h l m = fun x => ∫ t in Ioi (0:ℝ), heat h l m x t :=
    funext (fun x => (spectral_trace hh hl m x).tsum_eq)
  rw [e]
  unfold angularFirst angularSecond angleBound windingConstant
  exact ⟨(hd θ).2,he.2,b1,b2⟩

theorem angleBound_nonneg {h m : ℝ} (hh : 0 < h) (hm : 0 < m) : 0 ≤ angleBound h m := by
  simpa using (norm_nonneg _).trans (log_derivatives hh zero_lt_one hm 0).2.2.1

theorem angular_zero (h l m : ℝ) : angularFirst h l m 0 = 0 := by
  simp [angularFirst,heatD,wave1]

theorem log_nonnegative (h l m θ : ℝ) :
    0 ≤ logTrace h l m θ :=
  by
    unfold logTrace
    apply tsum_nonneg
    intro n
    exact (log_pos _).le

theorem length_antitone {h l s : ℝ} (hh : 0 < h) (hl : 0 < l) (hs : l ≤ s) (m θ : ℝ) :
    logTrace h s m θ ≤ logTrace h l m θ := by
  refine (spectral_trace hh (hl.trans_le hs) m θ).summable.tsum_le_tsum
    (fun n => ?_) (spectral_trace hh hl m θ).summable
  unfold logTerm
  exact log_le_log (by positivity) (add_le_add le_rfl (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hs (sqrt_nonneg _)))))

theorem measurable_log {h : ℝ} (hh : 0 < h) (m θ : ℝ) :
    AEStronglyMeasurable (fun l => logTrace h l m θ) (volume.restrict (Ioi 0)) := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset Grid))
    (f:=fun s l => ∑ n ∈ s, logTerm (l*√(m^2+momSq h θ n))) (fun _ => ?_) ?_
  · apply Measurable.aestronglyMeasurable
    unfold logTerm
    fun_prop
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with l hl
  exact (spectral_trace hh hl m θ).summable.hasSum

end UV.Length
