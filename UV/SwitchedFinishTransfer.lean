import UV.SelectionFinishWindow

/-! A contiguous interior block on the stationary neutral path, with both marks moving. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.OpticalCurrentCone UV.NeutralTipCharge UV.NeutralTipPair
open MeasureTheory Real Set Filter
open scoped Topology ComplexInnerProductSpace ENNReal
open private UV.SeamAngular.node UV.SeamAngular.node_mem UV.SeamAngular.node_diff UV.SeamAngular.mesh_zero from UV.ContinueSeamClockLimit
open private floor_block block_law from UV.NeutralFinishWindow
open private window_sum from UV.NeutralFinishQuadrature
open private readout meas_readout from UV.NeutralFinishGrid
open private terminal_pair from UV.SelectionFinishGrid

private abbrev node := UV.SeamAngular.node
private abbrev Op := RadialL2→L[ℂ]RadialL2
private abbrev P := neutralFriedrichsHeat
private abbrev u := neutralPreparedMode
private abbrev E := neutralFrequency^2
private abbrev base (r : ℝ) := r^2*neutralProfile r

variable (V : ℝ→ℝ) (mV : Measurable V) (pV : ∀ r,0≤V r)
    (H f : ℝ→ℝ) (mH : Measurable H) (mf : Measurable f)
    {D C : ℝ} (bH : ∀ r,H r∈Icc 0 D) (bf : ∀ r,f r∈Icc 0 C)

private def slideValue {T : ℝ} (n i₀ k : ℕ) (p : RadialHistory T) :=
  H (p.val (node T n (i₀+k))) *
    exp (∑ i ∈ Finset.range k,-(T/2^n)*V (p.val (node T n (i₀+i)))) *
    f (p.val (node T n i₀))

include mH mf bH bf mV pV in
private theorem slide_data {T : ℝ} (ht : 0<T) (n i₀ k : ℕ) :
    Measurable (@slideValue V H f T n i₀ k) ∧
    ∀ p : RadialHistory T,slideValue V H f n i₀ k p ∈ Icc 0 (D*C) := by
  constructor
  · unfold slideValue
    refine Measurable.mul ((mH.comp ((continuous_eval_const _).comp continuous_subtype_val).measurable).mul
      (Measurable.exp (Finset.measurable_fun_sum _ ?_)))
      (mf.comp ((continuous_eval_const _).comp continuous_subtype_val).measurable)
    exact fun i _ => measurable_const.mul (mV.comp ((continuous_eval_const _).comp continuous_subtype_val).measurable)
  intro p
  refine ⟨mul_nonneg (mul_nonneg (bH _).1 (exp_nonneg _)) (bf _).1,?_⟩
  refine mul_le_mul ((mul_le_of_le_one_right (bH _).1 ?_).trans (bH _).2) (bf _).2
    (bf _).1 ((bH 0).1.trans (bH 0).2)
  exact exp_le_one_iff.mpr (Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (pV _))

include mH mf bH bf in
private theorem slide_block {T : ℝ} (ht : 0<T) (v x : RadialL2)
    (hv : ∀ᵐ r ∂radialMeasure,v r=(H r:ℂ)*u r)
    (hx : ∀ᵐ r ∂radialMeasure,x r=((base r*f r:ℝ):ℂ))
    (n i₀ k : ℕ) (le : i₀+k≤2^n) :
    (↑(∫ p,slideValue V H f n i₀ k p ∂neutralContinuousRadialLaw ht):ℂ) =
      (exp (k*(T/2^n)*E):ℂ)*⟪v,((P (T/2^n)*selectionMultiplier V mV pV (T/2^n))^k) x⟫ := by
  let h := T/2^n
  have hh : 0<h := by unfold h; positivity
  let w := fun t r => -t*V r
  have mw (t) : Measurable (w t) := measurable_const.mul mV
  have q := terminal_pair w mw H mH bH hh
    (fun r => (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le) (pV r)).trans zero_le_one)
    _ (selection_multiplier_coe V mV pV hh) v hv k hx mf (fun r => (bf r).1) (fun r => (bf r).2)
  have mr := meas_readout w mw H mH h k mf
  have ms : Measurable (fun p : RadialHistory T => fun j => p.val (node T n (i₀+min j k))) :=
    measurable_pi_lambda _ fun _ => ((continuous_eval_const _).comp continuous_subtype_val).measurable
  rw [←block_law ht n i₀ k le,lintegral_map mr ms] at q
  obtain ⟨me,bd⟩ := slide_data V mV pV H f mH mf bH bf ht n i₀ k
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => (bd p).1) me.aestronglyMeasurable]
  refine Eq.trans ?_ q
  congr 2
  apply lintegral_congr
  intro p
  simp only [readout,min_self,zero_min,add_zero,slideValue]
  have eq : (∑ i ∈ Finset.range k,-(T/2^n)*V (p.val (node T n (i₀+i)))) =
      ∑ i ∈ Finset.range k,w h (p.val (node T n (i₀+min i k))) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [min_eq_left (Finset.mem_range.mp hj).le]
  rw [eq]


include mH mf bH bf in
/-- The stationary dyadic transfer rule on an arbitrary interior interval.
Both probes are continuous on the wall domain, but no boundedness of the
potential near the missing endpoint zero is used. -/
theorem switched_slab_transfer {T s t : ℝ} (hT : 0<T) (hs : 0<s) (hst : s<t) (ht : t<T)
    (cv : ContinuousOn V (Ioc 0 1)) (ch : ContinuousOn H (Ioc 0 1)) (cf : ContinuousOn f (Ioc 0 1))
    (v x : RadialL2) (hv : ∀ᵐ r ∂radialMeasure,v r=(H r:ℂ)*neutralPreparedMode r)
    (hx : ∀ᵐ r ∂radialMeasure,x r=((r^2*neutralProfile r*f r:ℝ):ℂ)) :
    ∃ k : ℕ→ℕ,(∀ n,k n≤2^n) ∧ Tendsto (fun n => (k n:ℝ)*(T/2^n)) atTop (𝓝 (t-s)) ∧
    Tendsto (fun n => (exp (k n*(T/2^n)*neutralFrequency^2):ℂ)*
      ⟪v,((neutralFriedrichsHeat (T/2^n)*selectionMultiplier V mV pV (T/2^n))^(k n)) x⟫) atTop
      (𝓝 (↑(∫ p,H (p.val s)*exp (-(∫ u in Ioc s t,V (p.val u)))*f (p.val t) ∂neutralContinuousRadialLaw hT):ℂ)) := by
  let μ := neutralContinuousRadialLaw hT
  letI : IsProbabilityMeasure μ := neutral_continuous_radial_probability hT
  obtain ⟨i,_,di⟩ := floor_block hT (sub_pos.mpr ht) (sub_le_self T (hs.trans hst).le)
  obtain ⟨k,kc,dk⟩ := floor_block hT (sub_pos.mpr hst) (by linarith)
  refine ⟨k,kc,dk,?_⟩
  let j := fun n => min (i n) (2^n-k n)
  have cap (n) : j n+k n≤2^n := by
    have := kc n
    unfold j
    omega
  have dj : Tendsto (fun n => (j n:ℝ)*(T/2^n)) atTop (𝓝 (T-t)) := by
    apply di.congr'
    filter_upwards [(di.add dk).eventually_lt_const (by linarith : T-t+(t-s)<T)] with n hn
    have hb : i n+k n≤2^n := by
      have h : ((i n+k n:ℕ):ℝ)*(T/2^n) ≤ (2:ℝ)^n*(T/2^n) := by
        rw [Nat.cast_add,add_mul,mul_div_cancel₀ _ (by positivity)]
        exact hn.le
      exact_mod_cast (mul_le_mul_iff_left₀ (by positivity : 0<T/2^n)).mp h
    simp only [j,min_eq_left (show i n≤2^n-k n by omega)]
  have ea : Tendsto (fun n => node T n (j n+k n)) atTop (𝓝 s) := by
    have a := (dj.add dk).const_sub T
    rw [show T-(T-t+(t-s))=s by ring] at a
    apply a.congr
    intro n
    rw [node,UV.SeamAngular.node,Nat.cast_add]
    ring
  have eb : Tendsto (fun n => node T n (j n)) atTop (𝓝 t) := by
    have a := dj.const_sub T
    rw [sub_sub_cancel] at a
    apply a.congr
    intro n
    rw [node,UV.SeamAngular.node]
    ring
  have lim : Tendsto (fun n => ∫ p,slideValue V H f n (j n) (k n) p ∂μ) atTop
      (𝓝 (∫ p,H (p.val s)*exp (-(∫ u in Ioc s t,V (p.val u)))*f (p.val t) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => D*C)
    · exact fun n => (slide_data V mV pV H f mH mf bH bf hT n (j n) (k n)).1.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact .of_forall fun p => by
        have q := (slide_data V mV pV H f mH mf bH bf hT n (j n) (k n)).2 p
        rw [Real.norm_of_nonneg q.1]
        exact q.2
    filter_upwards [neutral_continuous_radial_wall hT] with p wall
    have inside : MapsTo p.val (Icc 0 T) (Ioc 0 1) := fun t ht => ⟨p.property _ ht,wall t ht⟩
    have ck := ch.comp p.val.continuous.continuousOn inside
    have ep := (ck s ⟨hs.le,(hst.trans ht).le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ea,.of_forall fun n => UV.SeamAngular.node_mem hT (cap n)⟩)
    have ef := ((cf.comp p.val.continuous.continuousOn inside) t ⟨(hs.trans hst).le,ht.le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨eb,.of_forall fun n => UV.SeamAngular.node_mem hT
        ((Nat.le_add_right ..).trans (cap n))⟩)
    have ws := window_sum hT (cv.comp p.val.continuous.continuousOn inside)
      (fun n i => node T n (j n+i)) k kc (fun n i hi => UV.SeamAngular.node_mem hT ((Nat.add_le_add_left hi _).trans (cap n)))
      (fun n i => UV.SeamAngular.node_diff T n (j n+i)) ea eb
    rw [intervalIntegral.integral_of_le hst.le] at ws
    unfold slideValue
    simp_rw [neg_mul,Finset.sum_neg_distrib]
    exact (ep.mul (Real.continuous_exp.continuousAt.tendsto.comp ws.neg)).mul ef
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp lim).congr
  intro n
  exact slide_block V mV pV H f mH mf bH bf hT v x hv hx n (j n) (k n) (cap n)

end UV.OpticalPairVolume
