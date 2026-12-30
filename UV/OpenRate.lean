import UV.OpenSaddleLower
import UV.OpenSaddleUpper

/-! The exact stretched-exponential rate along the whole positive interpolation, hence also every Fourier sequence escaping to infinity. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkGround
namespace UV.OpenRadial
variable {α p A m r z : ℝ}



variable {w : ℝ → ℝ}

theorem logarithmic (ha : 0<α) (hp : 0<p) (a b x : ℝ) :
    Tendsto (fun z : ℝ => (a+b*log z-scale α p z*x)/scale α p z) atTop (𝓝 (-x)) := by
  have h := (((tendsto_const_nhds (x:=a)).div_atTop (scale_increases ha hp)).add
    ((isLittleO_log_rpow_atTop (show 0<p/(p+α) by positivity)).tendsto_div_nhds_zero.const_mul b)).sub_const x
  simp only [mul_zero,add_zero,zero_sub] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  change a / scale α p z + b * (log z / scale α p z) - x = _
  field_simp [(scale_pos α p hz).ne']

theorem Tip.rate (hw : Tip p A w) (hm : 0<m) (ha : 0<α) (hp : 0<p) (hA : 0<A) :
    Tendsto (fun z => log (vector α m w z)/scale α p z) atTop (𝓝 (-cost α p A)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have HE : ContinuousAt (fun δ => -edge α p A δ) 0 := by
      unfold edge
      fun_prop (disch := norm_num)
    have e0 : edge α p A 0 = cost α p A := by simp [edge,cost]
    have T : Tendsto (fun δ => -edge α p A δ) (𝓝[>] 0) (𝓝 (-cost α p A)) :=
      e0 ▸ HE.continuousWithinAt
    obtain ⟨δ,hδ,hd⟩ := ((T.eventually_const_lt hl).and self_mem_nhdsWithin).exists
    have hd' : 0<δ := hd
    have H := (logarithmic ha hp (log δ+log ((p*A/α)^(1/(p+α)))-log (m^2+1))
      (-1/(p+α)-1) (edge α p A δ)).eventually_const_lt hδ
    filter_upwards [H,hw.lower hm ha hp hA hd',eventually_gt_atTop (0:ℝ)] with z hx h hz
    have ht := depth_pos ha hp hA hz
    have hb := log_le_log (by positivity) h
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (exp_pos _).ne',log_exp,
      log_mul hd'.ne' ht.ne',log_mul (by positivity) hz.ne',depth,
      log_mul (by positivity) (by positivity),log_rpow hz] at hb
    exact hx.trans_le (div_le_div_of_nonneg_right (by linarith only [hb]) (scale_pos α p hz).le)
  intro u hu
  have T : Tendsto (fun δ => -((1-δ)*cost α p A)) (𝓝[>] 0) (𝓝 (-cost α p A)) := by
    have H : ContinuousAt (fun δ => -((1-δ)*cost α p A)) 0 := by fun_prop
    simpa using (H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  obtain ⟨δ,hδ,hd⟩ := ((T.eventually_lt_const hu).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨C,hC,h⟩ := hw.upper hm ha hp hA hd.1 hd.2
  have H := (logarithmic ha hp (log C) 0 ((1-δ)*cost α p A)).eventually_lt_const hδ
  filter_upwards [H,eventually_gt_atTop (0:ℝ)] with z hx hz
  have hb := log_le_log (hw.vector_pos α hm hz.le) (h z hz)
  rw [log_mul hC.ne' (exp_pos _).ne',log_exp] at hb
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith only [hb]) (scale_pos α p hz).le) hx

theorem open_vector_rate (b : NormalReciprocalBasis) {d q E : ℝ}
    (hm : 0<m) (ha : 0<α) (hq : 0<q) (h : 2*α<d-1) (u g : ℝ → ℝ)
    (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r ∈ Ioo 0 1, 0<u r)
    (hu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hg : ∀ r ∈ Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r) :
    let p := d-1
    let A := 2*q/p
    Tendsto (fun z : ℝ => log (vector α m (normalize (tiltedDensity b m α 0 u)) z) /
      z^(p/(p+α))) atTop (𝓝 (-((1+α/p)*(p*A/α)^(α/(p+α))))) :=
  (ground_tip b hm ha hq h u g huc hz hp hu hg).rate hm ha (by linarith)
    (div_pos (by positivity) (by linarith))

end UV.OpenRadial
