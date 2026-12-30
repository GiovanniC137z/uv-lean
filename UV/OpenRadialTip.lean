import UV.OpenSaddle

/-! Tilt by the full zero-photon determinant. Recover the tip exponent from the charged radial equation after normalization. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkGround
namespace UV.OpenRadial
variable {α p A m r z : ℝ}



abbrev unitBand : Set ℝ := Ioc 0 1
structure Tip (p A : ℝ) (w : ℝ → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ w r
  integrable : IntegrableOn w unitBand
  prob : (∫ r in unitBand, w r) = 1
  positive : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<w r
  limit : Tendsto (fun r => r^p*log (w r)) (𝓝[>] (0:ℝ)) (𝓝 (-A))

def normalize (f : ℝ → ℝ) (r : ℝ) := f r / ∫ t in unitBand, f t

theorem normalize_pos {f : ℝ → ℝ} (hi : IntegrableOn f unitBand)
    (h : ∀ r, 0≤f r) (hf : ∀ r ∈ Ioo (0:ℝ) 1, 0<f r) :
    0 < ∫ r in unitBand, f r := by
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall h) hi]
  apply lt_of_lt_of_le _ (measure_mono (show Ioo 0 1 ⊆ Function.support f from
    fun r hr => (hf r hr).ne'))
  rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left Ioo_subset_Ioc_self]
  simp

theorem squeeze_log (hp : 0<p) {d b a : ℝ} {P f : ℝ → ℝ}
    (ha : 0<a) (hb : 0<b) (hs : Tendsto (fun r => r^p*P r) (𝓝[>] (0:ℝ)) (𝓝 0))
    (ht : ∀ᶠ r in 𝓝[>] (0:ℝ),
      a*(r^d*exp (-A*r^(-p))) ≤ f r ∧ f r ≤ b*(r^d*exp (-A*r^(-p)))) {M : ℝ} (hm : 0<M) :
    Tendsto (fun r => r^p * log (f r*exp (P r)/M)) (𝓝[>] (0:ℝ)) (𝓝 (-A)) := by
  have h (c : ℝ) (hc : 0<c) :
      Tendsto (fun r : ℝ => r^p * log (c*(r^d*exp (-A*r^(-p)))*exp (P r)/M)) (𝓝[>] 0) (𝓝 (-A)) := by
    have hz : Tendsto (fun r : ℝ => r^p) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_rpow hp.ne'] using (continuous_rpow_const hp.le).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
    have H := (((hz.mul_const (log c-log M)).add
      ((tendsto_log_mul_rpow_nhdsGT_zero hp).const_mul d)).add hs).sub_const A
    simp only [zero_mul,mul_zero,add_zero,zero_sub] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0<r)
    rw [log_div (by positivity) hm.ne',log_mul (by positivity) (exp_pos _).ne',
      log_mul hc.ne' (by positivity), log_mul (by positivity) (exp_pos _).ne',log_exp,log_exp,
      log_rpow hr,rpow_neg hr.le]
    field_simp
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h a ha) (h b hb) ?_ ?_
  · filter_upwards [ht,self_mem_nhdsWithin] with r ht (hr : 0<r)
    gcongr
    exact ht.1
  filter_upwards [ht,self_mem_nhdsWithin] with r ht (hr : 0<r)
  have hfr := lt_of_lt_of_le (by positivity : 0<a*(r^d*exp (-A*r^(-p)))) ht.1
  gcongr
  exact ht.2

theorem ground_tip (b : NormalReciprocalBasis) {d q E : ℝ}
    (hm : 0<m) (ha : 0<α) (hq : 0<q) (h : 2*α<d-1) (u g : ℝ → ℝ)
    (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r ∈ Ioo 0 1, 0<u r)
    (hu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hg : ∀ r ∈ Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r) :
    Tip (d-1) (2*q/(d-1)) (normalize (tiltedDensity b m α 0 u)) := by
  have hd : 1<d := by linarith
  have hi := (free_normalization_threshold b hm ha hd hq u g huc hz hp hu hg).1.mpr h
  have hn (r : ℝ) : 0≤tiltedDensity b m α 0 u r := by unfold tiltedDensity; positivity
  have hv (r : ℝ) (hr : r ∈ Ioo 0 1) : 0<tiltedDensity b m α 0 u r :=
    mul_pos (pow_pos (hp r hr) _) (exp_pos _)
  have hm' := normalize_pos hi hn hv
  refine ⟨fun r => div_nonneg (hn r) hm'.le, hi.div_const _,?_,?_,?_⟩
  · unfold normalize
    rw [integral_div,div_self hm'.ne']
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr using div_pos (hv r hr) hm'
  obtain ⟨a,v,a0,v0,ht⟩ := angular_ground_density hd hq u g huc hz hp hu hg
  simpa only [normalize,tiltedDensity,zero_mul,sub_zero] using squeeze_log (sub_pos.mpr hd)
    a0 v0 (power_log_subcritical b hm ha h) (f := fun r => u r^2) ht hm'

end UV.OpenRadial
