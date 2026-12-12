import UV.SelectionFinishGrid

/-! Transfer at a moving mark with independently prepared endpoint.
The measured law is always the same stationary neutral law. A positive
post-mark potential, possibly unbounded at zero, is inserted along
the actual continuous history. No additional path law is assumed. -/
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

/-- Radial factor on the interval after pair creation, including
the change of terminal ground preparation. -/
def selectionSlabWeight {T : ℝ} (V f : ℝ→ℝ) (s : ℝ) (p : RadialHistory T) : ℝ :=
  exp (-(∫ t in Ioc s T,V (p.val t))) * f (p.val T)

theorem selection_slab_data {T : ℝ} (V f : ℝ→ℝ) (mV : Measurable V) (pV : ∀ r,0≤V r)
    (mf : Measurable f) {C : ℝ} (bf : ∀ r,f r∈Icc 0 C) :
    Measurable (Function.uncurry (@selectionSlabWeight T V f)) ∧
    ∀ s,∀ p : RadialHistory T,selectionSlabWeight V f s p∈Icc 0 C := by
  constructor
  · let P := ℝ×RadialHistory T
    have ev : Continuous (fun q : RadialHistory T×ℝ => q.1.val q.2) :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    have m : Measurable (fun q : P×ℝ => V (q.1.2.val q.2)) :=
      mV.comp (ev.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have set : MeasurableSet {q : P×ℝ | q.2 ∈ Ioc q.1.1 T} :=
      (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have i := ((m.indicator set).stronglyMeasurable.integral_prod_right' (ν:=(volume:Measure ℝ))).measurable
    have q : Measurable (fun p : P => ∫ t in Ioc p.1 T, V (p.2.val t)) := by
      convert i using 1
      ext p
      rw [←integral_indicator measurableSet_Ioc]
      rfl
    exact q.neg.exp.mul (mf.comp (((continuous_eval_const T).comp continuous_subtype_val).measurable.comp measurable_snd))
  intro s p
  refine ⟨mul_nonneg (exp_nonneg _) (bf _).1,(mul_le_of_le_one_left (bf _).1 ?_).trans (bf _).2⟩
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg fun _ => pV _))

variable (V : ℝ→ℝ) (mV : Measurable V) (pV : ∀ r,0≤V r)
    (H f : ℝ→ℝ) (mH : Measurable H) (mf : Measurable f)
    {D C : ℝ} (bH : ∀ r,H r∈Icc 0 D) (bf : ∀ r,f r∈Icc 0 C)

private def blockValue {T : ℝ} (n k : ℕ) (p : RadialHistory T) :=
  H (p.val (node T n k)) *
    exp (∑ i ∈ Finset.range k,-(T/2^n)*V (p.val (node T n i))) *
    f (p.val T)

include mH mf bH bf mV pV in
private theorem value_data {T : ℝ} (ht : 0<T) (n k : ℕ) :
    Measurable (@blockValue V H f T n k) ∧
    ∀ p : RadialHistory T,blockValue V H f n k p ∈ Icc 0 (D*C) := by
  constructor
  · unfold blockValue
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
private theorem selection_block {T : ℝ} (ht : 0<T) (v x : RadialL2)
    (hv : ∀ᵐ r ∂radialMeasure,v r=(H r:ℂ)*u r)
    (hx : ∀ᵐ r ∂radialMeasure,x r=((base r*f r:ℝ):ℂ))
    (n k : ℕ) (le : k≤2^n) :
    (↑(∫ p,blockValue V H f n k p ∂neutralContinuousRadialLaw ht):ℂ) =
      (exp (k*(T/2^n)*E):ℂ)*⟪v,((P (T/2^n)*selectionMultiplier V mV pV (T/2^n))^k) x⟫ := by
  let h := T/2^n
  have hh : 0<h := by unfold h; positivity
  let w := fun t r => -t*V r
  have mw (t) : Measurable (w t) := measurable_const.mul mV
  have q := terminal_pair w mw H mH bH hh
    (fun r => (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le) (pV r)).trans zero_le_one)
    _ (selection_multiplier_coe V mV pV hh) v hv k hx mf (fun r => (bf r).1) (fun r => (bf r).2)
  have mr := meas_readout w mw H mH h k mf
  have ms : Measurable (fun p : RadialHistory T => fun j => p.val (node T n (0+min j k))) :=
    measurable_pi_lambda _ fun _ => ((continuous_eval_const _).comp continuous_subtype_val).measurable
  rw [←block_law ht n 0 k (by simpa using le),lintegral_map mr ms] at q
  obtain ⟨me,bd⟩ := value_data V mV pV H f mH mf bH bf ht n k
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => (bd p).1) me.aestronglyMeasurable]
  refine Eq.trans ?_ q
  congr 2
  apply lintegral_congr
  intro p
  have ez : node T n 0=T := by simp [node,UV.SeamAngular.node]
  simp only [readout,min_self,zero_min,zero_add,ez,blockValue]
  have eq : (∑ i ∈ Finset.range k,-(T/2^n)*V (p.val (node T n i))) =
      ∑ i ∈ Finset.range k,w h (p.val (node T n (min i k))) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [min_eq_left (Finset.mem_range.mp hj).le]
  rw [eq]

theorem selection_mesh {T s : ℝ} (hT : 0<T) (hs : s∈Ioo 0 T) :
    ∃ k : ℕ→ℕ,(∀ n,k n≤2^n) ∧ Tendsto (fun n => (k n:ℝ)*(T/2^n)) atTop (𝓝 (T-s)) :=
  floor_block hT (sub_pos.mpr hs.2) (sub_le_self T hs.1.le)

include mH mf bH bf in
/-- The slab expectation is a limit of matrix elements of true
Friedrichs heat steps alternated with the potential multiplier, on
the common dyadic mesh. Terminal data need only be bounded measurable. -/
theorem selection_slab_transfer {T s : ℝ} (hT : 0<T) (hs : s∈Ioo 0 T)
    (cv : ContinuousOn V (Ioc 0 1)) (ch : ContinuousOn H (Ioc 0 1))
    (v x : RadialL2) (hv : ∀ᵐ r ∂radialMeasure,v r=(H r:ℂ)*neutralPreparedMode r)
    (hx : ∀ᵐ r ∂radialMeasure,x r=((r^2*neutralProfile r*f r:ℝ):ℂ))
    (k : ℕ→ℕ) (cap : ∀ n,k n≤2^n) (dur : Tendsto (fun n => (k n:ℝ)*(T/2^n)) atTop (𝓝 (T-s))) :
    Tendsto (fun n => (exp (k n*(T/2^n)*neutralFrequency^2):ℂ)*
      ⟪v,((neutralFriedrichsHeat (T/2^n)*selectionMultiplier V mV pV (T/2^n))^(k n)) x⟫) atTop
      (𝓝 (↑(∫ p,H (p.val s)*selectionSlabWeight V f s p ∂neutralContinuousRadialLaw hT):ℂ)) := by
  let μ := neutralContinuousRadialLaw hT
  letI : IsProbabilityMeasure μ := neutral_continuous_radial_probability hT
  have ea : Tendsto (fun n => node T n (k n)) atTop (𝓝 s) := by
    have a := dur.const_sub T
    rw [sub_sub_cancel] at a
    apply a.congr
    intro n
    rw [node,UV.SeamAngular.node]
    ring
  have eb : Tendsto (fun n => node T n 0) atTop (𝓝 T) :=
    tendsto_const_nhds.congr fun n => by simp [node,UV.SeamAngular.node]
  have lim : Tendsto (fun n => ∫ p,blockValue V H f n (k n) p ∂μ) atTop
      (𝓝 (∫ p,H (p.val s)*selectionSlabWeight V f s p ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => D*C)
    · exact fun n => (value_data V mV pV H f mH mf bH bf hT n (k n)).1.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact .of_forall fun p => by
        have q := (value_data V mV pV H f mH mf bH bf hT n (k n)).2 p
        rw [Real.norm_of_nonneg q.1]
        exact q.2
    filter_upwards [neutral_continuous_radial_wall hT] with p wall
    have inside : MapsTo p.val (Icc 0 T) (Ioc 0 1) := fun t ht => ⟨p.property _ ht,wall t ht⟩
    have ck := ch.comp p.val.continuous.continuousOn inside
    have ep := (ck s ⟨hs.1.le,hs.2.le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ea,.of_forall fun n => UV.SeamAngular.node_mem hT (cap n)⟩)
    have ws := window_sum hT (cv.comp p.val.continuous.continuousOn inside)
      (node T) k cap (fun n i hi => UV.SeamAngular.node_mem hT (hi.trans (cap n)))
      (UV.SeamAngular.node_diff T) ea eb
    rw [intervalIntegral.integral_of_le hs.2.le] at ws
    unfold selectionSlabWeight blockValue
    simp_rw [neg_mul,Finset.sum_neg_distrib]
    rw [←mul_assoc]
    exact (ep.mul (Real.continuous_exp.continuousAt.tendsto.comp ws.neg)).mul_const _
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp lim).congr
  intro n
  exact selection_block V mV pV H f mH mf bH bf hT v x hv hx n (k n) (cap n)

end UV.OpticalPairVolume
