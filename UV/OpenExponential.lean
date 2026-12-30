import UV.OpenRadialTip

/-! Individual Fourier multipliers and log-scale bounds on the normalized radial density. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkGround
namespace UV.OpenRadial
variable {α p A m r z : ℝ}



variable {w : ℝ → ℝ} {δ : ℝ}

theorem Tip.bounds (hw : Tip p A w) (hA : 0<A) (hd : 0<δ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      exp (-((1+δ)*A*r^(-p))) ≤ w r ∧ w r ≤ exp (-((1-δ)*A*r^(-p))) := by
  have h := hw.limit.eventually (Ioo_mem_nhds
      (show -((1+δ)*A)< -A from by nlinarith)
      (show -A < -((1-δ)*A) from by nlinarith))
  filter_upwards [h,hw.positive,self_mem_nhdsWithin] with r hh hw' (hr : 0<r)
  rw [←log_le_log_iff (exp_pos _) hw',←log_le_log_iff hw' (exp_pos _),
    log_exp,log_exp,rpow_neg hr.le,←neg_mul ((1+δ)*A),←neg_mul ((1-δ)*A),←div_eq_mul_inv,←div_eq_mul_inv]
  exact ⟨(div_le_iff₀' (rpow_pos_of_pos hr _)).mpr hh.1.le,
    (le_div_iff₀' (rpow_pos_of_pos hr _)).mpr hh.2.le⟩

def heat (α z r : ℝ) := exp (-(z*r^α))
def denom (α m z r : ℝ) := m^2+z*(heat α z r)^2
def marked (α m z r : ℝ) := heat α z r/denom α m z r
def vector (α m : ℝ) (w : ℝ → ℝ) (z : ℝ) :=
  ∫ r in unitBand, w r * marked α m z r

theorem heat_le (α : ℝ) (hz : 0≤z) (hr : 0<r) : heat α z r ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz (rpow_nonneg hr.le _)))

theorem denom_lower (α m r : ℝ) (hz : 0≤z) : m^2 ≤ denom α m z r :=
  le_add_of_nonneg_right (by positivity)

theorem marked_nonneg (α m r : ℝ) (hz : 0≤z) : 0 ≤ marked α m z r :=
  div_nonneg (exp_pos _).le ((sq_nonneg _).trans (denom_lower α m r hz))

theorem marked_le (α : ℝ) (hm : 0<m) (hz : 0≤z) (hr : 0<r) :
    marked α m z r ≤ 1/m^2 :=
  div_le_div₀ zero_le_one (heat_le α hz hr) (by positivity) (denom_lower α m r hz)

theorem Tip.integral (hw : Tip p A w) (α : ℝ) (hm : 0<m) (hz : 0≤z) :
    IntegrableOn (fun r => w r*marked α m z r) unitBand := by
  have he : Measurable (heat α z) := Real.measurable_exp.comp
    ((measurable_const (a := z)).mul (measurable_id.pow_const α)).neg
  have hmark : Measurable (marked α m z) :=
    he.div (measurable_const.add (measurable_const.mul (he.pow_const 2)))
  apply (hw.integrable.mul_const (1/m^2)).mono'
    (hw.integrable.aestronglyMeasurable.mul hmark.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with r hr
  rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (hw.nonneg r) (marked_nonneg _ _ _ hz))]
  exact mul_le_mul_of_nonneg_left (marked_le α hm hz hr.1) (hw.nonneg r)

theorem Tip.vector_pos (hw : Tip p A w) (α : ℝ) (hm : 0<m) (hz : 0≤z) :
    0 < vector α m w z := by
  have ht := hw.integral α hm hz
  have hn : 0 ≤ᶠ[ae (volume.restrict unitBand)] fun r => w r*marked α m z r :=
    Eventually.of_forall (fun r => mul_nonneg (hw.nonneg r) (marked_nonneg _ _ _ hz))
  apply (integral_pos_iff_support_of_nonneg_ae hn ht).mpr
  have H := (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hw.nonneg) hw.integrable).mp
    (show 0 < ∫ r in unitBand, w r by rw [hw.prob];norm_num)
  refine H.trans_le (measure_mono ?_)
  intro r hr
  exact mul_ne_zero hr (show marked α m z r ≠ 0 from by unfold marked denom heat; positivity)

end UV.OpenRadial
