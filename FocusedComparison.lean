import UV.MagneticRateBudget

/-! The fibre evolution is integrated over the continuous horizontal plane
and over every Landau level in the other plane. The free comparison uses
two continuous planes. The moment series is summed in operator norm
before any normal endpoint is contracted. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable (m : Medium) {t x b : ℝ}

def fibre (m : Medium) (x t : ℝ) : NOp :=
  ∑' n,poisson m.M t n x • ordered m.W n t

def bandHeat (m : Medium) (B : Band b) (t : ℝ) : NOp :=
  B.scale • ∫ x,fibre m x t ∂B.μ

def lossOp (m : Medium) (b t : ℝ) : NOp :=
  bandHeat m (horizontal 0) t - bandHeat m (horizontal b) t

theorem fibre_major (ht : 0<t) (hx : 0≤x) (n : ℕ) :
    ‖poisson m.M t n x • ordered m.W n t‖ ≤ m.D^n*poisson m.M t n x := by
  rw [norm_smul,Real.norm_of_nonneg (poisson_nn _ ht hx _),mul_comm (poisson m.M t n x)]
  have h := m.op_est ht n
  rw [one_mul] at h
  exact mul_le_mul_of_nonneg_right h (poisson_nn _ ht hx n)

theorem fibre_sum (ht : 0<t) (hx : 0≤x) :
    HasSum (fun n => poisson m.M t n x • ordered m.W n t) (fibre m x t) :=
  (Summable.of_norm_bounded (poisson_sum m.M t x m.D).summable (fibre_major m ht hx)).hasSum

theorem fibre_est (ht : 0<t) (hx : 0≤x) :
    ‖fibre m x t‖ ≤ exp (-(t*(m.M-m.D))*x) := by
  have hp := poisson_sum m.M t x m.D
  have h := hp.summable.of_nonneg_of_le (fun n => norm_nonneg _) (fibre_major m ht hx)
  exact (norm_tsum_le_tsum_norm h).trans
    ((h.tsum_le_tsum (fibre_major m ht hx) hp.summable).trans_eq hp.tsum_eq)

theorem fibre_integrable (B : Band b) (ht : 0<t) :
    Integrable (fun x => fibre m x t) B.μ := by
  letI : SecondCountableTopologyEither ℝ NOp := ⟨Or.inl inferInstance⟩
  refine (B.finite _ (mul_pos ht (sub_pos.mpr m.decay))).mono' ?_
    (B.support.mono fun _ hx => fibre_est m ht hx)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f:=fun N x => ∑ n∈Finset.range N,poisson m.M t n x • ordered m.W n t) ?_
    (B.support.mono fun _ hx => (fibre_sum m ht hx).tendsto_sum_nat)
  intro N
  exact (show Continuous (fun x => ∑ n∈Finset.range N,poisson m.M t n x • ordered m.W n t) by
    unfold poisson;fun_prop).aestronglyMeasurable

theorem band_sum (B : Band b) (ht : 0<t) :
    HasSum (fun n => moment B m.M t n • ordered m.W n t) (bandHeat m B t) := by
  letI : SecondCountableTopologyEither ℝ NOp := ⟨Or.inl inferInstance⟩
  have hh : HasSum
      (fun n => ∫ x,poisson m.M t n x • ordered m.W n t ∂B.μ)
      (∫ x,fibre m x t ∂B.μ) := by
    apply hasSum_integral_of_dominated_convergence (fun n x => m.D^n*poisson m.M t n x)
    · intro n
      exact (show Continuous (fun x => poisson m.M t n x • ordered m.W n t) by
        unfold poisson;fun_prop).aestronglyMeasurable
    · exact fun n => B.support.mono fun _ hx => fibre_major m ht hx n
    · exact .of_forall fun x => (poisson_sum m.M t x m.D).summable
    · simp_rw [(poisson_sum m.M t _ m.D).tsum_eq]
      exact B.finite _ (mul_pos ht (sub_pos.mpr m.decay))
    exact B.support.mono fun _ hx => fibre_sum m ht hx
  refine (hh.const_smul B.scale).congr_fun ?_
  intro n
  rw [moment,integral_smul_const,mul_smul]

theorem loss_sum_op (ht : 0<t) (b : ℝ) :
    HasSum (fun n => momentLoss b m.M t n • ordered m.W n t) (lossOp m b t) := by
  simp only [momentLoss,sub_smul,lossOp]
  exact (band_sum m (horizontal 0) ht).sub (band_sum m (horizontal b) ht)

theorem horizontal_quadratic (ht : 0<t) :
    Tendsto (fun b : ℝ => (b^2)⁻¹ • lossOp m b t)
      (𝓝[≠] 0) (𝓝 (scalarMagneticQuadratic • normalModeHeat t)) := by
  apply (moment_quadratic (A:=fun n => ordered m.W n t) ht m.pos m.decay
    (m.op_est ht)).congr'
  exact .of_forall fun b => congrArg ((b^2)⁻¹ • ·) (loss_sum_op m ht b).tsum_eq

theorem magnetic_series (ht : 0<t) (h : |b*(t*(m.M+m.D))|<analyticLoss.radius) :
    HasSum (fun k => b^(k+2) • ((analyticLoss.coeff k*t^k) •
      word m.M (fun n => ordered m.W n t) k)) (lossOp m b t) := by
  rw [←(loss_sum_op m ht b).tsum_eq]
  exact analyticLoss.lift ht m.pos m.decay (m.op_est ht) h

end UV.HorizontalField

end

/-! Normal traces of the magnetic series. The summability estimate is
on the Cartesian product of insertion orders and normal eigenvectors.
It justifies exchanging the two sums, including at nonzero field. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable {t b : ℝ} (m : Medium)

theorem moment_abs (ht : 0<t) (b : ℝ) :
    Summable (fun n => |momentLoss b m.M t n| * m.D^n) := by
  have hm := m.pos
  have h : |m.D|<m.M := (abs_of_pos hm).trans_lt m.decay
  have hs := (moment_sum (horizontal 0) ht h).summable.add
    (moment_sum (horizontal b) ht h).summable
  apply hs.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hm.le _))
  intro n
  dsimp only
  rw [mul_comm,←mul_add,momentLoss]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hm.le _)
  simpa only [abs_of_nonneg (moment_nn (horizontal 0) m.M ht n),
    abs_of_nonneg (moment_nn (horizontal b) m.M ht n)] using
    abs_sub (moment (horizontal 0) m.M t n) (moment (horizontal b) m.M t n)

theorem entry_series {P : ℕ → NOp} {A : NOp} (h : HasSum P A) (i : ModeIndex) :
    HasSum (fun n => entry (P n) i) (entry A i) := by
  exact ((ContinuousLinearMap.apply ℂ ModeSpace (modes i)).hasSum h).mapL
    (innerSL ℂ (modes i))

theorem trace_series {P : ℕ → NOp} {A : NOp} {B : ℕ → ℝ}
    (h : HasSum P A) (hs : Summable B) (hb : ∀ n,dominates (P n) (B n)) :
    Summable (fun i => ‖entry A i‖) ∧ HasSum (fun n => tr (P n)) (tr A) := by
  let f (n : ℕ) (i : ModeIndex) := entry (P n) i
  let d := fun p : ℕ × ModeIndex => ‖f p.1 p.2‖
  have hrow (n : ℕ) : Summable (fun i => d (n,i)) := (hb n).1
  have hsums : Summable (fun n => ∑' i,d (n,i)) :=
    hs.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun n => (hb n).2
  have hd : Summable d :=
    (summable_prod_of_nonneg (f:=d) (fun _ => norm_nonneg _)).2 ⟨hrow,hsums⟩
  have he (i) : (∑' n,f n i)=entry A i := (entry_series h i).tsum_eq
  have hc : Summable (fun i => ∑' n,d (n,i)) := hd.prod_symm.prod
  constructor
  · apply hc.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [←he i]
    exact norm_tsum_le_tsum_norm (hd.prod_symm.prod_factor i)
  have hh : Summable (Function.uncurry f) := hd.of_norm
  have ht : HasSum (fun n => tr (P n)) (∑' n,∑' i,f n i) := hh.prod.hasSum
  rw [←hh.tsum_comm] at ht
  simp_rw [he] at ht
  exact ht

theorem horizontal_trace (ht : 0<t) (b : ℝ) :
    Summable (fun i => ‖entry (lossOp m b t) i‖) ∧
      HasSum (fun n => momentLoss b m.M t n • tr (ordered m.W n t)) (tr (lossOp m b t)) := by
  obtain ⟨B,_,hb⟩ := trace_est m ht
  let a := momentLoss b m.M t
  have hd (n : ℕ) : dominates (a n • ordered m.W n t) (B/t*(|a n| * m.D^n)) := by
    have ⟨h,hb'⟩ := hb t ht le_rfl n
    unfold dominates
    simp only [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,
      norm_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [tsum_mul_left]
    exact ⟨h.mul_left _,(mul_le_mul_of_nonneg_left hb' (abs_nonneg (a n))).trans_eq (by ring)⟩
  have hr := trace_series (loss_sum_op m ht b) ((moment_abs m ht b).mul_left (B/t)) hd
  refine ⟨hr.1,hr.2.congr_fun ?_⟩
  intro n
  unfold tr
  rw [←tsum_const_smul'']
  apply tsum_congr
  intro i
  rw [entry,entry,ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,
    Complex.real_smul]

def traceWord (m : Medium) (k : ℕ) (t : ℝ) :=
  word m.M (fun n => tr (ordered m.W n t)) k

def traceCoefficient (m : Medium) (k : ℕ) (t : ℝ) :=
  (analyticLoss.coeff k*t^k) • traceWord m k t

theorem horizontal_series (ht : 0<t) (h : |b*(t*(m.M+m.D))|<analyticLoss.radius) :
    HasSum (fun k => b^(k+2) • traceCoefficient m k t) (tr (lossOp m b t)) := by
  obtain ⟨B,_,hb⟩ := trace_est m ht
  rw [←(horizontal_trace m ht b).2.tsum_eq]
  exact analyticLoss.lift (A:=fun n => tr (ordered m.W n t)) (C:=B/t)
    ht m.pos m.decay (fun n => (hb t ht le_rfl n).trace_le) h

theorem traceWord_zero (ht : 0<t) : traceWord m 0 t=(mult t:ℂ) := by
  simp [traceWord,word,shiftTerm,ordered,trace_zero ht]

theorem traceWord_bound {B : ℝ}
    (h : ∀ n,dominates (ordered m.W n t) (B/t*m.D^n)) (k : ℕ) :
    ‖traceWord m k t‖ ≤ B/t*(m.M+m.D)^k := by
  rw [traceWord,word,←shift_mass m.center.le m.pos.le,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun n _ => ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (h n).trace_le (abs_nonneg _)).trans_eq (by ring)

end UV.HorizontalField

end

/-! Dominated short-time limit for the actual heat trace and absolute
proper-time integrability of each higher magnetic coefficient. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable (m : Medium) {b B t : ℝ}

theorem ordered_tr_meas (n : ℕ) :
    AEStronglyMeasurable (fun t => tr (ordered m.W n t)) unitTime := by
  letI := mode_countable
  let f (s : Finset ModeIndex) (t : ℝ) := ∑ i∈s,entry (ordered m.W n t) i
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ModeIndex)) (f:=f)
  · intro s
    have h := (ordered_bounds m.norm_le n).1.mono
      (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from Ioo_subset_Ioi_self)
    have hc (i : ModeIndex) : Continuous (fun A : NOp => entry A i) := by
      unfold entry
      fun_prop
    have hh : ContinuousOn (f s) (Ioo 0 1) :=
      continuousOn_finset_sum _ fun i _ => (hc i).comp_continuousOn h
    exact hh.aestronglyMeasurable measurableSet_Ioo
  obtain ⟨_,_,hb⟩ := trace_est m zero_lt_one
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with t ht
  exact (hb t ht.1 ht.2.le n).1.of_norm.hasSum

theorem trace_meas (k : ℕ) :
    AEStronglyMeasurable (fun t => t⁻¹ • traceCoefficient m k t) unitTime := by
  have h : AEStronglyMeasurable (traceWord m k) unitTime := by
    unfold traceWord word
    exact Finset.aestronglyMeasurable_fun_sum _ fun n _ =>
      (ordered_tr_meas m n).const_smul _
  exact measurable_id.inv.aestronglyMeasurable.smul
    ((measurable_const.mul (measurable_id.pow_const k)).aestronglyMeasurable.smul h)

theorem coefficient_bound (ht : 0<t)
    (h : ∀ n,dominates (ordered m.W n t) (B/t*m.D^n)) (k : ℕ) :
    ‖traceCoefficient m k t‖ ≤ |analyticLoss.coeff k| * t^k * (B/t*(m.M+m.D)^k) := by
  rw [traceCoefficient,norm_smul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg
    (pow_nonneg ht.le k)]
  exact mul_le_mul_of_nonneg_left (traceWord_bound m h k) (by positivity)

theorem higher_integrable (k : ℕ) (hk : 2≤k) :
    IntegrableOn (fun t => t⁻¹ • traceCoefficient m k t) (Ioo 0 1) := by
  obtain ⟨C,hc,h⟩ := trace_est m zero_lt_one
  have hp := m.center
  have hd := m.pos
  apply (integrable_const (|analyticLoss.coeff k| * C*(m.M+m.D)^k) (μ:=unitTime)).mono'
    (trace_meas m k)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with t ht
  have ht' := ht.1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht'.le)]
  apply (mul_le_mul_of_nonneg_left (coefficient_bound m ht' (h t ht' ht.2.le) k)
    (inv_nonneg.mpr ht'.le)).trans
  have he := pow_le_pow_of_le_one ht'.le ht.2.le hk
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (abs_nonneg (analyticLoss.coeff k)))
    (by positivity : 0≤C/t*(m.M+m.D)^k)) (inv_nonneg.mpr ht'.le)).trans_eq (by field_simp)

def scaledTerm (m : Medium) (b t : ℝ) (k : ℕ) : ℂ :=
  t • (b^(k+2) • traceCoefficient m k t)

def fieldMajor (m : Medium) (b C t : ℝ) (k : ℕ) :=
  b^2*C*‖(|b| * (t*(m.M+m.D)))^k*analyticLoss.coeff k‖

theorem scaled_est (ht : 0<t)
    (h : ∀ n,dominates (ordered m.W n t) (B/t*m.D^n)) (b : ℝ) (k : ℕ) :
    ‖scaledTerm m b t k‖ ≤ fieldMajor m b B t k := by
  have hp := m.center
  have hd := m.pos
  rw [scaledTerm,norm_smul,norm_smul,Real.norm_of_nonneg ht.le,norm_pow,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (coefficient_bound m ht h k) (pow_nonneg (abs_nonneg b) _)) ht.le).trans_eq
  rw [fieldMajor,norm_mul,Real.norm_of_nonneg (by positivity :
    0≤(|b| * (t*(m.M+m.D)))^k),Real.norm_eq_abs,mul_pow,mul_pow,pow_add,sq_abs]
  field_simp <;> ring

theorem fieldMajor_mono (b : ℝ) (hB : 0<B) {s : ℝ} (hs : 0<s) (hst : s≤t) (k : ℕ) :
    fieldMajor m b B s k ≤ fieldMajor m b B t k := by
  have hp := m.center
  have hd := m.pos
  have ht := hs.trans_le hst
  unfold fieldMajor
  rw [norm_mul,norm_mul _ (analyticLoss.coeff k),
    Real.norm_of_nonneg (by positivity : 0≤(|b| * (s*(m.M+m.D)))^k),
    Real.norm_of_nonneg (by positivity : 0≤(|b| * (t*(m.M+m.D)))^k)]
  gcongr

theorem scaled_term_limit (b : ℝ) (k : ℕ) :
    Tendsto (fun t : ℝ => scaledTerm m b t k) (𝓝[>] 0)
      (𝓝 (if k=0 then ((b^2/(60*(4*π)^2):ℝ):ℂ) else 0)) := by
  by_cases hk : k=0
  · subst k
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((multiplicity shiftBasis).const_mul (b^2*scalarMagneticQuadratic))
    rw [if_pos rfl,show b^2/(60*(4*π)^2)=b^2*scalarMagneticQuadratic*(1/10) by
      unfold scalarMagneticQuadratic;ring]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [scaledTerm,traceCoefficient,traceWord_zero m ht,analyticLoss.leading,
      Function.comp_apply,pow_zero,mul_one,zero_add,Complex.real_smul,Complex.ofReal_mul,mult]
    ring
  rw [if_neg hk]
  obtain ⟨C,_,h⟩ := trace_est m zero_lt_one
  have hc : Continuous (fun t => fieldMajor m b C t k) := by unfold fieldMajor;fun_prop
  have hz : fieldMajor m b C 0 k=0 := by simp [fieldMajor,zero_pow hk]
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [hz] at hl
  apply squeeze_zero_norm' _ hl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact scaled_est m ht.1 (h t ht.1 ht.2.le) b k

theorem full_short_time (b : ℝ) :
    Tendsto (fun t : ℝ => t • tr (lossOp m b t)) (𝓝[>] 0)
      (𝓝 ((b^2/(60*(4*π)^2):ℝ):ℂ)) := by
  obtain ⟨C,hC,h⟩ := trace_est m zero_lt_one
  have hc : Continuous (fun t : ℝ => |b*(t*(m.M+m.D))|) := by fun_prop
  have hδ : ∀ᶠ t : ℝ in 𝓝[>] 0, |b*(t*(m.M+m.D))|<analyticLoss.radius :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using analyticLoss.pos))
  obtain ⟨τ,hτ,hb⟩ := ((self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)).and hδ).exists
  have hτ' : 0<τ := hτ
  have hb' : |(|b| * (τ*(m.M+m.D)))| < analyticLoss.radius := by
    rw [abs_mul,abs_abs]
    rwa [abs_mul] at hb
  have hs := (analyticLoss.series _ hb').summable.norm.mul_left (b^2*C)
  have hl : Tendsto (fun t => ∑' k,scaledTerm m b t k) (𝓝[>] 0)
      (𝓝 (∑' k : ℕ,if k=0 then ((b^2/(60*(4*π)^2):ℝ):ℂ) else 0)) := by
    apply tendsto_tsum_of_dominated_convergence hs (scaled_term_limit m b)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,Ioo_mem_nhdsGT hτ'] with t ht hu k
    exact (scaled_est m ht.1 (h t ht.1 ht.2.le) b k).trans
      (fieldMajor_mono m b hC ht.1 hu.2.le k)
  simp at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin,hδ] with t ht hbt
  exact ((horizontal_series m ht hbt).const_smul t).tsum_eq

end UV.HorizontalField

end

/-! Use arbitrary positive trace-class preparations, presented as
positive summable mixtures of unit vectors. The vectors need not be
normal eigenmodes. No dependence of the preparation on b is allowed. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


open private unit_entry from UV.MagneticPreparation

variable (m : Medium) {ι : Type*} {p : ι → ℝ} {v : ι → ModeSpace}

theorem read_quadratic {t : ℝ} (ht : 0<t) (hs : Summable p) (hv : ∀ i, ‖v i‖=1) :
    Tendsto (fun b : ℝ => prepared p v (lossOp m b t) / b^2) (𝓝[≠] 0)
      (𝓝 (scalarMagneticQuadratic * prepared p v (normalModeHeat t))) := by
  have smul (a : ℝ) (A : NOp) : prepared p v (a • A) = a * prepared p v A := by
    unfold prepared
    rw [←tsum_mul_left]
    apply tsum_congr
    intro i
    rw [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,
      Complex.re_ofReal_mul,mul_left_comm]
  have lim := horizontal_quadratic m ht
  let M := ‖scalarMagneticQuadratic • normalModeHeat t‖ + 1
  have h : Tendsto (fun b : ℝ => prepared p v ((b^2)⁻¹ • lossOp m b t)) (𝓝[≠] 0)
      (𝓝 (prepared p v (scalarMagneticQuadratic • normalModeHeat t))) := by
    apply tendsto_tsum_of_dominated_convergence (hs.norm.mul_right M)
    · intro i
      have he : Continuous (fun A : NOp => p i * (⟪v i,A (v i)⟫_ℂ).re) := by fun_prop
      exact he.continuousAt.tendsto.comp lim
    filter_upwards [lim.norm.eventually (gt_mem_nhds (lt_add_one _))] with b hb i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((unit_entry _ _ (hv i)).trans (le_of_lt hb)) (norm_nonneg _)
  simpa only [smul,div_eq_inv_mul] using h


theorem prepared_coefficient (hs : Summable p) (hp : ∀ i,0≤p i) (hn : ∃ i,0<p i)
    (hv : ∀ i, ‖v i‖=1) {T : ℝ} (hT : 0<T) :
    (∀ t : ℝ, 0<t → Tendsto (fun b => prepared p v (lossOp m b t)/b^2) (𝓝[≠] 0)
      (𝓝 (scalarMagneticQuadratic * prepared p v (normalModeHeat t)))) ∧
    ¬IntegrableOn (fun t => scalarMagneticQuadratic * prepared p v (normalModeHeat t)/t)
      (Ioc 0 T) := by
  exact ⟨fun _ ht => read_quadratic m ht hs hv,normalMode_divergence hs hp hn hv hT⟩

end UV.HorizontalField

end

/-! Remove the scalar damping exp(−t M x) on the horizontal spectral
fibre x. The resulting Volterra equation has bounded perturbation x W.
All products keep the order of the normal heat and the insertions. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable {x t T : ℝ} (m : Medium) (v : ModeSpace)

theorem contraction (u : ℝ) (v : ModeSpace) : ‖normalModeHeat u v‖≤‖v‖ :=
  ((normalModeHeat u).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _)
    (normalModeHeat_contracts _))

theorem joint_heat :
    Continuous (fun p : ℝ × ModeSpace => normalModeHeat p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hh : Tendsto (fun z : ℝ × ModeSpace => normalModeHeat z.1 p.2)
      (𝓝 p) (𝓝 (normalModeHeat p.1 p.2)) :=
    ((normalModeHeat_continuous p.2).comp continuous_fst).continuousAt
  have hz : Tendsto (fun z : ℝ × ModeSpace => ‖z.2-p.2‖) (𝓝 p) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℝ × ModeSpace => ‖z.2-p.2‖) by fun_prop).tendsto p
  have hd : Tendsto (fun z : ℝ × ModeSpace =>
      normalModeHeat z.1 z.2 - normalModeHeat z.1 p.2) (𝓝 p) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    exact .of_forall fun z => by rw [←map_sub];exact contraction _ _
  simpa only [sub_add_cancel,zero_add] using hd.add hh

def correction (m : Medium) (x : ℝ) (v : ModeSpace) (n : ℕ) (t : ℝ) :=
  ((t*x)^n/(n.factorial:ℝ)) • ordered m.W n t v

def evolved (m : Medium) (x : ℝ) (v : ModeSpace) (t : ℝ) :=
  ∑' n,correction m x v n t

def convolution (A : NOp) (z : ℝ → ModeSpace) (t s : ℝ) :=
  normalModeHeat (t-s) (A (z s))

theorem correction_zero (x : ℝ) (t : ℝ) :
    correction m x v 0 t=normalModeHeat t v := by
  simp [correction,ordered]

theorem correction_start (x : ℝ) (n : ℕ) : correction m x v (n+1) 0=0 := by
  simp [correction,zero_pow (Nat.succ_ne_zero _)]

theorem correction_bound (hx : 0≤x) (n : ℕ) (ht : 0≤t) :
    ‖correction m x v n t‖ ≤ (t*x*m.K)^n/(n.factorial:ℝ)*‖v‖ := by
  have hK := m.nn
  rcases ht.eq_or_lt with he|hp
  · subst t
    cases n with
    | zero => simp [correction_zero,heat_zero]
    | succ k => rw [correction_start,norm_zero];positivity
  rw [correction,norm_smul,Real.norm_of_nonneg (by positivity :
    0≤(t*x)^n/(n.factorial:ℝ)),mul_pow (t*x)]
  have h := ((ordered m.W n t).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((ordered_bounds m.norm_le n).2 t hp) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left h (by positivity :
    0≤(t*x)^n/(n.factorial:ℝ))).trans_eq (by ring)

theorem correction_cont (hx : 0≤x) (n : ℕ) :
    ContinuousOn (correction m x v n) (Ici 0) := by
  cases n with
  | zero =>
    simp_rw [show correction m x v 0=(fun t => normalModeHeat t v) from
      funext (correction_zero m v x)]
    exact (normalModeHeat_continuous v).continuousOn
  | succ n =>
    intro t ht
    rcases (show 0≤t from ht).eq_or_lt with h|hp
    · subst t
      rw [ContinuousWithinAt,correction_start]
      have hc : Continuous (fun t => (t*x*m.K)^(n+1)/((n+1).factorial:ℝ)*‖v‖) := by
        fun_prop
      have hz := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ici 0))
      simp only [zero_mul,zero_pow (Nat.succ_ne_zero _),zero_div] at hz
      apply squeeze_zero_norm' _ hz
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact correction_bound m v hx _ hs
    have hc := (ordered_bounds m.norm_le (n+1)).1.continuousAt (Ioi_mem_nhds hp)
    exact ((show ContinuousAt (fun s => (s*x)^(n+1)/((n+1).factorial:ℝ)) t by
      fun_prop).smul (hc.clm_apply continuousAt_const)).continuousWithinAt

theorem correction_majorant (hx : 0≤x) (n : ℕ) (ht : t ∈ Icc 0 T) :
    ‖correction m x v n t‖ ≤ (T*x*m.K)^n/(n.factorial:ℝ)*‖v‖ := by
  have hK := m.nn
  have h0 := ht.1
  apply (correction_bound m v hx n h0).trans
  gcongr
  exact ht.2

theorem correction_sum (hx : 0≤x) (ht : 0≤t) :
    HasSum (fun n => correction m x v n t) (evolved m x v t) :=
  (Summable.of_norm_bounded ((Real.summable_pow_div_factorial (t*x*m.K)).mul_right ‖v‖)
    (fun n => correction_bound m v hx n ht)).hasSum

theorem evolved_cont (hx : 0≤x) (T : ℝ) :
    ContinuousOn (evolved m x v) (Icc 0 T) :=
  continuousOn_tsum (fun n => (correction_cont m v hx n).mono Icc_subset_Ici_self)
    ((Real.summable_pow_div_factorial (T*x*m.K)).mul_right ‖v‖)
    (fun n _ ht => correction_majorant m v hx n ht)

theorem evolved_start (x : ℝ) : evolved m x v 0=v := by
  have hh : HasSum (fun n => correction m x v n 0) (correction m x v 0 0) := by
    simpa using (finite_row (k:=0) (f:=fun n => correction m x v n 0) (by
      intro n hn
      cases n with
      | zero => exact False.elim ((lt_irrefl 0) hn)
      | succ n => exact correction_start m v x n))
  simpa [correction_zero,heat_zero] using hh.tsum_eq

theorem fibre_evolved (hx : 0≤x) (ht : 0<t) :
    fibre m x t v=exp (-(t*m.M)*x) • evolved m x v t := by
  have h := (ContinuousLinearMap.apply ℂ ModeSpace v).hasSum (fibre_sum m ht hx)
  apply h.unique
  refine ((correction_sum m v hx ht.le).const_smul (exp (-(t*m.M)*x))).congr_fun ?_
  intro n
  simp only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,poisson,
    correction,mul_smul]

end UV.HorizontalField

end

/-! The insertion series solves the actual vector-valued Duhamel equation
on every finite interval. In particular it is determined by the normal
heat generator and the given rate, independently of a path law. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable (m : Medium) (v : ModeSpace) {x t T : ℝ}

def kick (m : Medium) (x : ℝ) : NOp := x • m.W

theorem convolution_cont {A : NOp} {z : ℝ → ModeSpace} {s : Set ℝ}
    (hc : ContinuousOn z s) (t : ℝ) : ContinuousOn (convolution A z t) s :=
  joint_heat.comp_continuousOn ((continuousOn_const.sub continuousOn_id').prodMk
    (A.continuous.comp_continuousOn hc))

theorem correction_succ (x : ℝ) (ht : 0<t) (n : ℕ) :
    correction m x v (n+1) t = ∫ s in (0:ℝ)..t,
      convolution (kick m x) (correction m x v n) t s := by
  let F := convolution (kick m x) (correction m x v n) t
  have he : t • (∫ u,F (t*u) ∂unitTime) = ∫ s in (0:ℝ)..t,F s := by
    rw [unitTime,setIntegral_congr_set Ioo_ae_eq_Ioc,
      ←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.smul_integral_comp_mul_left,
      mul_zero,mul_one]
  rw [←he,correction,ordered,ContinuousLinearMap.integral_apply (insert_int m.W n ht),
    ←integral_smul,←integral_smul]
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  simp only [F,convolution,kick,correction,insert,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,(normalModeHeat _).map_smul_of_tower,m.W.map_smul_of_tower,←mul_smul]
  congr 1
  rw [density,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,pow_succ,mul_pow,mul_pow]
  field_simp <;> ring

theorem convolution_majorant (hx : 0≤x) (_ht : 0<t) (n : ℕ) {s : ℝ} (hs : s ∈ Ioc 0 t) :
    ‖convolution (kick m x) (correction m x v n) t s‖ ≤
      ‖kick m x‖ * ((t*x*m.K)^n/(n.factorial:ℝ)*‖v‖) :=
  (contraction _ _).trans (((kick m x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (correction_majorant m v hx n ⟨hs.1.le,hs.2⟩) (norm_nonneg _)))

theorem convolution_sum (hx : 0≤x) (ht : 0<t) :
    HasSum (fun n => correction m x v (n+1) t)
      (∫ s in (0:ℝ)..t,convolution (kick m x) (evolved m x v) t s) := by
  simp_rw [correction_succ m v x ht,intervalIntegral.integral_of_le ht.le]
  have hs := ((Real.summable_pow_div_factorial (t*x*m.K)).mul_right ‖v‖).mul_left ‖kick m x‖
  apply hasSum_integral_of_dominated_convergence
    (fun n _ => ‖kick m x‖*((t*x*m.K)^n/(n.factorial:ℝ)*‖v‖))
  · intro n
    exact (convolution_cont (A:=kick m x) ((correction_cont m v hx n).mono
      (show Ioc (0:ℝ) t ⊆ Ici 0 from fun _ h => h.1.le)) t).aestronglyMeasurable
        measurableSet_Ioc
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=t))]
      with s hs'
    exact convolution_majorant m v hx ht n hs'
  · exact .of_forall fun _ => hs
  · exact integrable_const _
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=t))]
    with s hs'
  exact ((correction_sum m v hx hs'.1.le).mapL (kick m x)).mapL (normalModeHeat (t-s))

structure Mild (A : NOp) (v : ModeSpace) (z : ℝ → ModeSpace) : Prop where
  cont : ∀ T,ContinuousOn z (Icc 0 T)
  value : ∀ t,0≤t → z t=normalModeHeat t v+∫ s in (0:ℝ)..t,convolution A z t s

theorem evolved_mild (hx : 0≤x) : Mild (kick m x) v (evolved m x v) := by
  refine ⟨evolved_cont m v hx,?_⟩
  intro t ht
  rcases ht.eq_or_lt with he|hp
  · subst t
    simp [evolved_start,heat_zero]
  rw [evolved,(correction_sum m v hx ht).summable.tsum_eq_zero_add,correction_zero,
    (convolution_sum m v hx hp).tsum_eq]

end UV.HorizontalField

end

/-! Uniqueness of the bounded-perturbation evolution and its composition
law. The iteration works on an arbitrary finite interval and makes
no smallness assumption on the horizontal spectral variable. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable {A : NOp} {v : ModeSpace} {z w : ℝ → ModeSpace} {t r T : ℝ}

theorem Mild.int (h : Mild A v z) (ht : 0≤t) (r : ℝ) :
    IntervalIntegrable (convolution A z r) volume 0 t :=
  (convolution_cont (h.cont t) r).intervalIntegrable_of_Icc ht

theorem Mild.iterate (h : Mild A v z) (g : Mild A v w) {B : ℝ}
    (hb : ∀ t∈Icc 0 T,‖z t-w t‖≤B) (n : ℕ) :
    ∀ t∈Icc 0 T,‖z t-w t‖≤B*((‖A‖*t)^n/(n.factorial:ℝ)) := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    intro t ht
    let C := B*‖A‖^(n+1)/(n.factorial:ℝ)
    have hn (s : ℝ) (hs : s ∈ Ioc 0 t) :
        ‖convolution A z t s-convolution A w t s‖ ≤ C*s^n := by
      rw [convolution,convolution,←map_sub,←map_sub]
      refine (contraction _ _).trans (((A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (ih s ⟨hs.1.le,hs.2.trans ht.2⟩) (norm_nonneg _))).trans_eq ?_)
      dsimp only [C]
      rw [mul_pow,pow_succ]
      ring
    rw [h.value t ht.1,g.value t ht.1,add_sub_add_left_eq_sub,
      ←intervalIntegral.integral_sub (h.int ht.1 t) (g.int ht.1 t)]
    apply (intervalIntegral.norm_integral_le_of_norm_le ht.1 (.of_forall hn)
      ((show Continuous (fun s : ℝ => C*s^n) by fun_prop).intervalIntegrable _ _)).trans_eq
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,mul_pow]
    dsimp [C]
    field_simp

theorem Mild.unique (h : Mild A v z) (g : Mild A v w) (ht : 0≤t) : z t=w t := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (f:=fun s => ‖z s-w s‖) ((h.cont t).sub (g.cont t)).norm
  have hb (s : ℝ) (hs : s∈Icc 0 t) : ‖z s-w s‖≤B :=
    hB (mem_image_of_mem _ hs)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have hl := (Real.summable_pow_div_factorial (‖A‖*t)).tendsto_atTop_zero.const_mul B
  rw [mul_zero] at hl
  exact ge_of_tendsto' hl fun n => h.iterate g hb n t ⟨ht,le_rfl⟩

theorem Mild.restart (h : Mild A v z) (hr : 0≤r) :
    Mild A (z r) (fun t => z (t+r)) := by
  constructor
  · intro T
    exact (h.cont (T+r)).comp (by fun_prop : ContinuousOn (fun t => t+r) (Icc 0 T))
      (fun _ ht => ⟨add_nonneg ht.1 hr,by linarith [ht.2]⟩)
  intro t ht
  have hj : IntervalIntegrable (convolution A z (t+r)) volume r (t+r) :=
    ((convolution_cont (A:=A) (h.cont (t+r)) (t+r)).mono
      (Icc_subset_Icc hr le_rfl)).intervalIntegrable_of_Icc (le_add_of_nonneg_left ht)
  have h1 : (∫ s in (0:ℝ)..r,convolution A z (t+r) s) =
      normalModeHeat t (∫ s in (0:ℝ)..r,convolution A z r s) := by
    rw [←(normalModeHeat t).intervalIntegral_comp_comm (h.int hr r)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr] at hs
    simp only [convolution,add_sub_assoc,heat_add ht (sub_nonneg.mpr hs.2),
      ContinuousLinearMap.mul_apply]
  have h2 : (∫ s in (0:ℝ)..t,convolution A (fun u => z (u+r)) t s) =
      ∫ s in r..(t+r),convolution A z (t+r) s := by
    have he := intervalIntegral.integral_comp_add_right (a:=0) (b:=t)
      (convolution A z (t+r)) r
    rw [zero_add] at he
    rw [←he]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [convolution,add_sub_add_right_eq_sub]
  rw [h.value _ (add_nonneg ht hr),←intervalIntegral.integral_add_adjacent_intervals
    (h.int hr (t+r)) hj,h1,h2,h.value r hr,map_add,heat_add ht hr,
    ContinuousLinearMap.mul_apply,add_assoc]

theorem evolved_add (m : Medium) {x : ℝ} (hx : 0≤x) (v : ModeSpace)
    (ht : 0≤t) (hr : 0≤r) :
    evolved m x v (t+r)=evolved m x (evolved m x v r) t :=
  ((evolved_mild m v hx).restart hr).unique (evolved_mild m _ hx) ht

theorem fibre_zero (m : Medium) (x : ℝ) : fibre m x 0=1 := by
  have h : HasSum (fun n => poisson m.M 0 n x • ordered m.W n 0)
      (poisson m.M 0 0 x • ordered m.W 0 0) := by
    simpa using (finite_row (k:=0) (f:=fun n => poisson m.M 0 n x • ordered m.W n 0)
      fun n hn => by simp [poisson,zero_pow hn.ne'])
  simpa [poisson,ordered,heat_zero] using h.tsum_eq

theorem fibre_add (m : Medium) {x : ℝ} (hx : 0≤x) (ht : 0≤t) (hr : 0≤r) :
    fibre m x (t+r)=fibre m x t*fibre m x r := by
  rcases ht.eq_or_lt with h|ht
  · subst t;simp [fibre_zero]
  rcases hr.eq_or_lt with h|hr
  · subst r;simp [fibre_zero]
  apply ContinuousLinearMap.ext
  intro y
  rw [ContinuousLinearMap.mul_apply,fibre_evolved m y hx hr,
    (fibre m x t).map_smul_of_tower,fibre_evolved m _ hx ht,fibre_evolved m _ hx (add_pos ht hr),
    evolved_add m hx _ ht.le hr.le,←mul_smul,←exp_add]
  rw [show -((t+r)*m.M)*x= -(r*m.M)*x+ -(t*m.M)*x by ring]

end UV.HorizontalField

end

