import UV.MagneticRateTrace

/-! Uniform bounds after summing the entire normal spectrum. The linear
factor n+1 in the reciprocal of the longest gap can be absorbed in any
strictly larger radius below the free horizontal decay rate. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


/-- A bounded perturbation of the normal generator on a horizontal
spectral fibre. The diffusivity is M times the identity minus W. -/
structure Medium where
  M : ℝ
  K : ℝ
  D : ℝ
  W : NOp
  norm_le : ‖W‖≤K
  margin : K<D
  decay : D<M

variable (m : Medium) {t T : ℝ}

theorem Medium.nn : 0≤m.K := (norm_nonneg _).trans m.norm_le

theorem Medium.pos : 0<m.D := m.nn.trans_lt m.margin

theorem Medium.center : 0<m.M := m.pos.trans m.decay

theorem Medium.op_est (ht : 0<t) (n : ℕ) : ‖ordered m.W n t‖≤1*m.D^n := by
  rw [one_mul]
  exact ((ordered_bounds m.norm_le n).2 t ht).trans (pow_le_pow_left₀ m.nn m.margin.le n)

theorem enlarge {K D : ℝ} (hp : 0≤K) (h : K<D) (n : ℕ) :
    ((n:ℝ)+1)*K^n≤D/(D-K)*D^n := by
  have hn : 0<D-K := sub_pos.mpr h
  have h' : ((n:ℝ)+1)*K^n*(D-K)≤D^(n+1) := by
    have hb := Finset.single_le_sum
      (f:=fun i => (D-K)^i*K^(n+1-i)*((n+1).choose i:ℝ))
      (fun i (_ : i∈Finset.range (n+1+1)) => by positivity)
      (show 1∈Finset.range (n+1+1) from Finset.mem_range.mpr (by omega))
    dsimp only at hb
    rw [←add_pow,sub_add_cancel,pow_one,Nat.add_sub_cancel,Nat.choose_one_right,
      Nat.cast_add_one] at hb
    exact (by ring : ((n:ℝ)+1)*K^n*(D-K)=(D-K)*K^n*((n:ℝ)+1)).trans_le hb
  rw [div_mul_eq_mul_div,le_div_iff₀ hn,←pow_succ']
  exact h'

theorem multiplicity_local (hT : 0<T) :
    ∃ C : ℝ,0<C ∧ ∀ s,0<s → s≤T → s*mult s≤C := by
  obtain ⟨δ,hδ,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((multiplicity shiftBasis).eventually (gt_mem_nhds (by norm_num : (1:ℝ)/10<1)))
  refine ⟨max 1 (T*mult δ),lt_max_of_lt_left zero_lt_one,?_⟩
  intro s hs hsT
  rcases lt_or_ge s δ with h|h
  · exact (show s*mult s<1 from hu ⟨hs,h⟩).le.trans (le_max_left _ _)
  exact (mul_le_mul hsT (mult_antitone hδ h) (mult_nonneg hs) hT.le).trans (le_max_right _ _)

theorem gap_est {C : ℝ} (hc : 0<C) (h : ∀ s,0<s → s≤T → s*mult s≤C)
    (ht : 0<t) (htu : t≤T) (n : ℕ) :
    mult (gap n t)*m.K^n ≤ (C*(m.D/(m.D-m.K)))/t*m.D^n := by
  have hn : 0<(n:ℝ)+1 := by positivity
  have hg := gap_pos n ht
  have hu : gap n t ≤ t := div_le_self ht.le (by simp)
  have hb := (le_div_iff₀ hg).mpr ((mul_comm _ _).trans_le (h _ hg (hu.trans htu)))
  apply (mul_le_mul_of_nonneg_right hb (pow_nonneg m.nn n)).trans
  calc
    _ = C/t*(((n:ℝ)+1)*m.K^n) := by unfold gap;field_simp
    _ ≤ C/t*(m.D/(m.D-m.K)*m.D^n) :=
      mul_le_mul_of_nonneg_left (enlarge m.nn m.margin n) (by positivity)
    _ = _ := by ring

def entry (A : NOp) (i : ModeIndex) := ⟪modes i,A (modes i)⟫_ℂ

def tr (A : NOp) := ∑' i,entry A i

theorem trace_est (hT : 0<T) :
    ∃ B : ℝ,0<B ∧ ∀ t,0<t → t≤T → ∀ n,
      dominates (ordered m.W n t) (B/t*m.D^n) := by
  obtain ⟨C,hC,h⟩ := multiplicity_local hT
  have hp := m.pos
  have hd := sub_pos.mpr m.margin
  refine ⟨C*(m.D/(m.D-m.K)),by positivity,?_⟩
  intro t ht hT n
  apply ((ordered_cost m.norm_le n t ht).mono (gap_est m hC h ht hT n)).diagonal
  positivity

theorem dominates.trace_le {A : NOp} {c : ℝ} (h : dominates A c) : ‖tr A‖ ≤ c :=
  (norm_tsum_le_tsum_norm h.1).trans h.2

theorem trace_zero (ht : 0<t) :
    tr (normalModeHeat t)=(mult t : ℂ) := by
  have h (i : ModeIndex) : entry (normalModeHeat t) i=(exp (-t*modeRate i):ℂ) := by
    rw [entry,heat_on_mode ht,inner_smul_right,inner_self_eq_norm_sq_to_K,
      modes.orthonormal.norm_eq_one]
    simp
  simp_rw [tr,h]
  rw [←Complex.ofReal_tsum,(canonical_trace ht).tsum_eq]

end UV.HorizontalField

end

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
  have h := (fibre_sum m ht hx).summable.norm
  have hp := poisson_sum m.M t x m.D
  exact (norm_tsum_le_tsum_norm h).trans
    ((h.tsum_le_tsum (fibre_major m ht hx) hp.summable).trans_eq hp.tsum_eq)

theorem fibre_integrable (B : Band b) (ht : 0<t) :
    Integrable (fun x => fibre m x t) B.μ := by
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
    Summable (fun n => |momentLoss b m.M t n|*m.D^n) := by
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
  rw [hh.tsum_comm] at ht
  simp_rw [he] at ht
  exact ht

theorem horizontal_trace (ht : 0<t) (b : ℝ) :
    Summable (fun i => ‖entry (lossOp m b t) i‖) ∧
      HasSum (fun n => momentLoss b m.M t n • tr (ordered m.W n t)) (tr (lossOp m b t)) := by
  obtain ⟨B,_,hb⟩ := trace_est m ht
  let a := momentLoss b m.M t
  have hd (n : ℕ) : dominates (a n • ordered m.W n t) (B/t*(|a n|*m.D^n)) := by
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
  apply (integrable_const (|analyticLoss.coeff k|*C*(m.M+m.D)^k) (μ:=unitTime)).mono'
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
  b^2*C*‖(|b|*(t*(m.M+m.D)))^k*analyticLoss.coeff k‖

theorem scaled_est (ht : 0<t)
    (h : ∀ n,dominates (ordered m.W n t) (B/t*m.D^n)) (b : ℝ) (k : ℕ) :
    ‖scaledTerm m b t k‖ ≤ fieldMajor m b B t k := by
  have hp := m.center
  have hd := m.pos
  rw [scaledTerm,norm_smul,norm_smul,Real.norm_of_nonneg ht.le,norm_pow,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (coefficient_bound m ht h k) (pow_nonneg (abs_nonneg b) _)) ht.le).trans_eq
  rw [fieldMajor,norm_mul,Real.norm_of_nonneg (by positivity :
    0≤(|b|*(t*(m.M+m.D)))^k),Real.norm_eq_abs,mul_pow,mul_pow,pow_add,sq_abs]
  field_simp <;> ring

theorem fieldMajor_mono (b : ℝ) (hB : 0<B) {s : ℝ} (hs : 0<s) (hst : s≤t) (k : ℕ) :
    fieldMajor m b B s k ≤ fieldMajor m b B t k := by
  have hp := m.center
  have hd := m.pos
  have ht := hs.trans_le hst
  unfold fieldMajor
  rw [norm_mul,norm_mul _ (analyticLoss.coeff k),
    Real.norm_of_nonneg (by positivity : 0≤(|b|*(s*(m.M+m.D)))^k),
    Real.norm_of_nonneg (by positivity : 0≤(|b|*(t*(m.M+m.D)))^k)]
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
  have hb' : | |b|*(τ*(m.M+m.D)) | < analyticLoss.radius := by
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

