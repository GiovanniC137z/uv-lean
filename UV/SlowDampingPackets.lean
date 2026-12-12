import UV.SlowDampingSlope
import UV.RemainingSpatialReflection
import UV.Kernel

/-! A nonzero finite heat mixture without a zero atom admits a negative
smooth packet near any spatial momentum, even without a second moment. -/
noncomputable section
namespace UV.SlowDamping
open MeasureTheory Filter Real Set Metric
open scoped Topology ContDiff Matrix
abbrev P := SpatialReflectionMomentum

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]

/-- Use a constant extension on negative arguments. Only squared momenta enter. -/
def profile (ρ : Measure ℝ) (x : ℝ) := laplace ρ (max x 0)

theorem profile_data (hp : ∀ᵐ t ∂ρ, 0 < t) (hρ : ρ ≠ 0) :
    Continuous (profile ρ) ∧ (∀ x, 0 < profile ρ x ∧ profile ρ x ≤ ρ.real univ) ∧
    Tendsto (profile ρ) atTop (𝓝 0) := by
  let f (x t : ℝ) := exp (-t * max x 0)
  have hb (x : ℝ) : ∀ᵐ t ∂ρ, ‖f x t‖ ≤ 1 := by
    filter_upwards [hp] with t ht
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_right _ _))
  have hf (x : ℝ) : Integrable (f x) ρ :=
    (integrable_const (1:ℝ)).mono' (by unfold f; fun_prop) (hb x)
  refine ⟨continuous_of_dominated (fun x => (hf x).aestronglyMeasurable) hb (integrable_const _)
    (ae_of_all _ (fun _ => by fun_prop)), ?_, ?_⟩
  · intro x
    change 0 < (∫ t, f x t ∂ρ) ∧ _
    constructor
    · apply (integral_pos_iff_support_of_nonneg (fun t => (exp_pos _).le) (hf x)).mpr
      have he : Function.support (f x) = univ :=
        eq_univ_of_forall (fun t => (exp_pos _).ne')
      rw [he]
      exact pos_of_ne_zero (mt Measure.measure_univ_eq_zero.mp hρ)
    · simpa [profile, laplace, f] using
        (integral_mono_ae (hf x) (integrable_const (1:ℝ))
          ((hb x).mono (fun t ht => (le_abs_self (f x t)).trans ht)))
  · have h : Tendsto (profile ρ) atTop (𝓝 (∫ _t, (0:ℝ) ∂ρ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (F:=f) _
        (.of_forall fun x => (hf x).aestronglyMeasurable)
        (.of_forall hb) (integrable_const _) ?_
      filter_upwards [hp] with t ht
      have hx : Tendsto (fun x : ℝ => max x 0) atTop atTop :=
        tendsto_atTop_mono (fun x => le_max_left x 0) tendsto_id
      exact tendsto_exp_atBot.comp (hx.const_mul_atTop_of_neg (neg_lt_zero.mpr ht))
    simpa using h

def shifted (F : ℝ → ℝ) (k : P) (x : ℝ) := F (x + ‖k‖^2)
def fibre (F : ℝ → ℝ) (m : ℝ) (k : P) := covariance (shifted F k) (spatialHeatFrequency m k)
def form (F : ℝ → ℝ) (m : ℝ) (f : Fin 2 → ℝ → ℝ) (c : Fin 2 → ℝ) (k : P) :=
  ∑ i, ∑ j, c i * c j * reflectionPair (fibre F m k) (f i) (f j)

variable {m M : ℝ} {F : ℝ → ℝ}

theorem fibre_continuity (hm : 0 < m) (hc : Continuous F) (hb : ∀ x, |F x| ≤ M) :
    Continuous (fun z : P × ℝ => fibre F m z.1 z.2) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k u, ‖fibre F m k u‖ ≤ B := by
  let f (z : P × ℝ) := density (shifted F z.1) (spatialHeatFrequency m z.1) z.2
  let g (p : ℝ) := M/(p^2+m^2)
  have hM := (abs_nonneg _).trans (hb 0)
  have hg : Integrable g := by
    have hi := density_integrable hm (measurable_const (a:=M))
      (fun _ _ => le_of_eq (abs_of_nonneg hM)) 0
    convert hi using 1
    funext p
    simp [density,g]
  have hz (z : P × ℝ) (p : ℝ) : 0 < p^2 + spatialHeatFrequency m z.1 ^ 2 := by
    have := spatialHeatFrequency_pos hm z.1
    positivity
  have hfg (z : P × ℝ) (p : ℝ) : ‖f z p‖ ≤ g p := by
    unfold f density g
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hz z p), spatialHeatFrequency_sq]
    have hs := mul_le_mul (abs_cos_le_one (p*z.2)) (hb (p^2 + ‖z.1‖^2)) (abs_nonneg _) zero_le_one
    rw [one_mul] at hs
    exact div_le_div₀ hM hs (by positivity) (by linarith [sq_nonneg ‖z.1‖])
  constructor
  · refine Continuous.div_const (continuous_of_dominated (F:=f)
      (fun z => (density_integrable (spatialHeatFrequency_pos hm z.1)
        (hm := show Measurable (shifted F z.1) by unfold shifted; fun_prop)
        (fun _ _ => hb _) z.2).aestronglyMeasurable)
      (fun z => ae_of_all _ (hfg z)) hg ?_) _
    refine ae_of_all _ (fun p => Continuous.div ?_ ?_ (fun z => (hz z p).ne'))
    · unfold shifted; fun_prop
    · unfold spatialHeatFrequency; fun_prop
  · refine ⟨(∫ p, g p)/(2*π), div_nonneg (integral_nonneg fun p => ?_) (by positivity), ?_⟩
    · unfold g; positivity
    intro k u
    unfold fibre covariance
    rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
    exact div_le_div_of_nonneg_right (norm_integral_le_of_norm_le hg (ae_of_all _ (hfg (k,u))))
      (by positivity)

theorem negative_packet (hm : 0 < m) (hp : ∀ᵐ t ∂ρ, 0 < t) (hρ : ρ ≠ 0)
    (k₀ : P) {R : ℝ} (hR : 0 < R) :
    ∃ (f : Fin 2 → ℝ → ℝ) (c : Fin 2 → ℝ) (ψ : P → ℝ),
      (∀ i, IsSmoothPositiveTimeProbe (f i)) ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ ball k₀ R ∧
      Integrable (fun k => ψ k ^ 2) ∧ 0 < (∫ k, ψ k ^ 2) ∧
      Integrable (fun k => ψ k ^ 2 * form (profile ρ) m f c k) ∧
      (∫ k, ψ k ^ 2 * form (profile ρ) m f c k) < 0 := by
  classical
  obtain ⟨hc,hb,ht⟩ := profile_data hp hρ
  have bound (x) : |profile ρ x| ≤ ρ.real univ := by
    rw [abs_of_pos (hb x).1]
    exact (hb x).2
  have hshift : Continuous (shifted (profile ρ) k₀) := by unfold shifted; fun_prop
  have hfull : {p : ℝ | 0 < shifted (profile ρ) k₀ (p^2)} = univ :=
    eq_univ_of_forall (fun _ => (hb _).1)
  have hz : Tendsto (shifted (profile ρ) k₀) atTop (𝓝 0) :=
    ht.comp (tendsto_atTop_add_const_right _ (‖k₀‖^2) tendsto_id)
  obtain ⟨f,hf,_,_,hnot⟩ := smooth_obstruction (spatialHeatFrequency_pos hm k₀)
    hshift.measurable (fun _ _ => bound _) (fun _ _ => (hb _).1.le)
    (by rw [hfull]; simp) hz
  have hn : ¬ ∀ c : Fin 2 → ℝ, 0 ≤ star c ⬝ᵥ
      ((Matrix.of fun i j => reflectionPair (fibre (profile ρ) m k₀) (f i) (f j)) *ᵥ c) := by
    intro h
    exact hnot ⟨reflectionPairMatrix_isHermitian _ f, h⟩
  obtain ⟨c, hc'⟩ := not_forall.mp hn
  have hneg : form (profile ρ) m f c k₀ < 0 := by
    simpa [form, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_add, add_mul,
      mul_assoc, mul_comm, mul_left_comm] using lt_of_not_ge hc'
  obtain ⟨hK,B,hB,hbound⟩ := fibre_continuity hm hc bound
  have hQ : Continuous (form (profile ρ) m f c) := by
    unfold form
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    apply continuous_const.mul
    exact reflectionPair_parameter_continuous hK hB hbound
      (hf i).1.continuous (hf j).1.continuous (hf i).2.1 (hf j).2.1
  obtain ⟨ψ, hψ⟩ := smooth_spatial_packet_of_negative hQ hneg hR
  exact ⟨f,c,ψ,hf,hψ⟩


end UV.SlowDamping
