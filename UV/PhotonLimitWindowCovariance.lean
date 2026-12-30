import UV.PhotonLimitWindowMode

/-! Two-sided estimates on the mode covariance in Euclidean time. The lower estimate follows by retaining the spectral interval, while the upper estimate uses the entire positive measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PhotonBand.Window

set_option maxHeartbeats 1500000

open UV.PhotonBand

open UV.PhotonLimit.Spectral Real
variable {k δ t : ℝ} {F : ℝ → ℝ}

theorem lap_between (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : ∀ᵐ E ∂μ, 0 ≤ E)
    (δ k : ℝ) (ht : 0 ≤ t) :
    exp (-(k/√(ratio δ))*t) * μ.real (interval (ratio δ) k) ≤ lap μ t ∧
      lap μ t ≤ lap μ 0 := by
  let I := interval (ratio δ) k
  let c := exp (-(k/√(ratio δ))*t)
  have hm : MeasurableSet I := measurableSet_Ioo
  have he : ∀ᵐ E ∂μ, exp (-E*t) ≤ 1 :=
    hs.mono fun _ h => exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) ht)
  have hi : Integrable (fun E : ℝ => exp (-E*t)) μ := by
    refine (integrable_const (1:ℝ)).mono'
      (by fun_prop : Continuous (fun E : ℝ => exp (-E*t))).aestronglyMeasurable ?_
    filter_upwards [he] with E h
    rwa [Real.norm_of_nonneg (exp_pos _).le]
  constructor
  · have h : ∀ᵐ E ∂μ, I.indicator (fun _ => c) E ≤ exp (-E*t) := by
      filter_upwards with E
      by_cases hb : E ∈ I
      · rw [indicator_of_mem hb]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb.2.le) ht)
      rw [indicator_of_notMem hb]
      exact (exp_pos _).le
    have hl := integral_mono_ae ((integrable_const c).indicator hm) hi h
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm] at hl
    exact hl
  simpa [lap] using integral_mono_ae hi (integrable_const 1) he

theorem covariance (M : Mode F k δ) (ht : 0 ≤ t) :
    exp (-(k/√(ratio δ))*t) * (√(ratio δ)*floorMass δ/(2*k)) ≤ F t ∧
      F t ≤ 1/(2*k*(1-δ)) := by
  obtain ⟨μ,hμ,hp,hl,_,hm,_⟩ := mode_exists M
  have h := lap_between μ (hp.mono fun _ e => e.le) δ k ht
  rw [hl _ ht,hl _ le_rfl] at h
  exact ⟨(mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans h.1,h.2.trans (equal_time M).2⟩

theorem scaled (M : Mode F k δ) (ht : 0 ≤ t) :
    exp (-(t/√(ratio δ))) * (√(ratio δ)*floorMass δ/2) ≤ k*F (t/k) ∧
      k*F (t/k) ≤ 1/(2*(1-δ)) := by
  have hk := M.pos
  have hs := Real.sqrt_pos.mpr (ratio_pos M.nn M.small)
  have hw := sub_pos.mpr M.small
  obtain ⟨hl,hu⟩ := covariance M (div_nonneg ht hk.le)
  rw [show -(k/√(ratio δ))*(t/k) = -(t/√(ratio δ)) by field_simp] at hl
  exact ⟨le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left hl hk.le),
    (mul_le_mul_of_nonneg_left hu hk.le).trans_eq (by field_simp)⟩

end UV.PhotonBand.Window
