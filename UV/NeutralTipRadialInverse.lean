import UV.NeutralTipGreen
import UV.ContinueCollarGreenInverse

/-! The zero-energy inverse of the quartic neutral radial form. The
Volterra integral reconstructs r²ψ from the energy coordinate −r²ψ′.
Composing it with its adjoint gives the same Dirichlet Green kernel. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity MeasureTheory Set Real Filter
open scoped InnerProductSpace Topology ContDiff ENNReal
open private UV.OpticalPairVolume.outerSol from UV.NeutralTipGreen

private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

private def radialUnit : RealRadialL2 := (memLp_const 1).toLp (fun _ => 1)

private theorem radial_unit_coe : (radialUnit:ℝ→ℝ) =ᵐ[radialMeasure] fun _ => 1 :=
  MemLp.coeFn_toLp _

private def boundedRow (K : ℝ×ℝ→ℝ) (mK : Measurable K) {B : ℝ} (cap : ∀ r t,‖K (r,t)‖≤B) (r : ℝ) : RealRadialL2 :=
  (MemLp.of_bound (μ:=radialMeasure) (mK.comp measurable_prodMk_left).aestronglyMeasurable B
    (.of_forall fun t => cap r t)).toLp (fun t => K (r,t))

private theorem bounded_row_coe (K : ℝ×ℝ→ℝ) (mK : Measurable K) {B : ℝ}
    (cap : ∀ r t,‖K (r,t)‖≤B) (r : ℝ) :
    (boundedRow K mK cap r:ℝ→ℝ) =ᵐ[radialMeasure] (fun t => K (r,t)) :=
  MemLp.coeFn_toLp _

private theorem row_norm (K : ℝ×ℝ→ℝ) (mK : Measurable K) {B : ℝ}
    (cap : ∀ r t,‖K (r,t)‖≤B) (r : ℝ) : ‖boundedRow K mK cap r‖≤B*‖radialUnit‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [bounded_row_coe K mK cap r,radial_unit_coe] with t ht hone
  simpa only [ht,hone,norm_one,mul_one] using cap r t

private theorem row_read (K : ℝ×ℝ→ℝ) (mK : Measurable K) {B : ℝ}
    (cap : ∀ r t,‖K (r,t)‖≤B) (r : ℝ) (f : RealRadialL2) :
    ⟪boundedRow K mK cap r,f⟫_ℝ=∫ t,K (r,t)*f t ∂radialMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [bounded_row_coe K mK cap r] with t ht
  simp [ht,mul_comm]

private theorem response_mem (K : ℝ×ℝ→ℝ) (mK : Measurable K) {B : ℝ}
    (cap : ∀ r t,‖K (r,t)‖≤B) (f : RealRadialL2) :
    MemLp (fun r => ⟪boundedRow K mK cap r,f⟫_ℝ) 2 radialMeasure := by
  refine MemLp.of_bound ?_ (B*‖radialUnit‖*‖f‖) (.of_forall fun r =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (row_norm K mK cap r) (norm_nonneg _)))
  simp_rw [row_read]
  exact ((mK.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν:=radialMeasure)).aestronglyMeasurable

private def boundedLinear (K : ℝ×ℝ→ℝ) (mK : Measurable K) {B : ℝ}
    (cap : ∀ r t,‖K (r,t)‖≤B) : RealRadialL2 →ₗ[ℝ] RealRadialL2 where
  toFun f := (response_mem K mK cap f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(response_mem K mK cap (f+g)).coeFn_toLp,
      Lp.coeFn_add ((response_mem K mK cap f).toLp _) ((response_mem K mK cap g).toLp _),
      (response_mem K mK cap f).coeFn_toLp,(response_mem K mK cap g).coeFn_toLp] with r hr hfg hf hg
    rw [hr,hfg,Pi.add_apply,hf,hg,inner_add_right]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(response_mem K mK cap (a • f)).coeFn_toLp,
      Lp.coeFn_smul a ((response_mem K mK cap f).toLp _),(response_mem K mK cap f).coeFn_toLp] with r hr hmul hf
    rw [RingHom.id_apply,hr,hmul,Pi.smul_apply,hf,real_inner_smul_right,smul_eq_mul]

private def boundedRadialKernel (K : ℝ×ℝ→ℝ) (mK : Measurable K) {B : ℝ}
    (cap : ∀ r t,‖K (r,t)‖≤B) : RealRadialL2→L[ℝ] RealRadialL2 :=
  (boundedLinear K mK cap).mkContinuous (B*‖radialUnit‖^2) (fun f => by
    have bound : ‖boundedLinear K mK cap f‖≤(B*‖radialUnit‖*‖f‖)*‖radialUnit‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(response_mem K mK cap f).coeFn_toLp,radial_unit_coe] with r hr hone
      change ‖((response_mem K mK cap f).toLp _) r‖≤_
      rw [hr,hone,norm_one,mul_one]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (row_norm K mK cap r) (norm_nonneg _))
    convert bound using 1
    ring)

private theorem bounded_kernel_apply (K : ℝ×ℝ→ℝ) (mK : Measurable K) {B : ℝ}
    (cap : ∀ r t,‖K (r,t)‖≤B) (f : RealRadialL2) :
    (boundedRadialKernel K mK cap f:ℝ→ℝ) =ᵐ[radialMeasure] fun r => ∫ t,K (r,t)*f t ∂radialMeasure :=
  (response_mem K mK cap f).coeFn_toLp.mono fun r hr => hr.trans (row_read K mK cap r f)

def neutralPrimitive (r t : ℝ) :=
  if r∈Ioc (0:ℝ) 1 ∧ t∈Ioc (0:ℝ) 1 ∧ r≤t then r^2/t^2 else 0

theorem neutral_primitive_measurable : Measurable (fun q : ℝ×ℝ => neutralPrimitive q.1 q.2) := by
  unfold neutralPrimitive
  apply Measurable.ite ((measurableSet_Ioc.preimage measurable_fst).inter
    ((measurableSet_Ioc.preimage measurable_snd).inter (measurableSet_le measurable_fst measurable_snd))) _ measurable_const
  fun_prop

theorem neutral_primitive_bounds (r t : ℝ) : 0≤neutralPrimitive r t ∧ ‖neutralPrimitive r t‖≤1 := by
  unfold neutralPrimitive
  split
  · rename_i h
    have nn := div_nonneg (sq_nonneg r) (sq_nonneg t)
    exact ⟨nn,(Real.norm_of_nonneg nn).trans_le
      ((div_le_one (sq_pos_of_pos h.2.1.1)).mpr (pow_le_pow_left₀ h.1.1.le h.2.2 2))⟩
  · simp

def neutralVolterra : RealRadialL2 →L[ℝ] RealRadialL2 :=
  boundedRadialKernel _ neutral_primitive_measurable (fun r t => (neutral_primitive_bounds r t).2)

theorem neutral_volterra_apply (f : RealRadialL2) :
    (neutralVolterra f:ℝ→ℝ) =ᵐ[radialMeasure] fun r => ∫ t,neutralPrimitive r t*f t ∂radialMeasure :=
  bounded_kernel_apply _ neutral_primitive_measurable (fun r t => (neutral_primitive_bounds r t).2) f

/-- On a regular wall-vanishing wavefunction, the Volterra operator is
exactly the inverse of the weighted radial derivative. -/
theorem neutral_volterra_reconstruct {ψ ψ' : ℝ→ℝ} (d : ∀ r,HasDerivAt ψ (ψ' r) r)
    (cc : Continuous ψ') (wall : ψ 1=0) :
    neutralVolterra (regularRadial (fun t => -(t^2*ψ' t)) (by fun_prop)) =
      regularRadial (fun r => r^2*ψ r) (continuous_id.pow 2 |>.mul (continuous_iff_continuousAt.mpr fun r => (d r).continuousAt)) := by
  let f := regularRadial (fun t => -(t^2*ψ' t)) (by fun_prop)
  let u := regularRadial (fun r => r^2*ψ r) (continuous_id.pow 2 |>.mul (continuous_iff_continuousAt.mpr fun r => (d r).continuousAt))
  change neutralVolterra f=u
  apply Lp.ext
  filter_upwards [neutral_volterra_apply f,
    regularRadial_coe (fun r => r^2*ψ r) (continuous_id.pow 2 |>.mul (continuous_iff_continuousAt.mpr fun r => (d r).continuousAt)),
    ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hv hu hr
  rw [hv,show u r=r^2*ψ r from hu]
  have q : (∫ t,neutralPrimitive r t*f t ∂radialMeasure) =
      ∫ t in Ioc r 1,-(r^2)*ψ' t := by
    calc
      _ = ∫ t, (Ioi r).indicator (fun t => -(r^2)*ψ' t) t ∂radialMeasure := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)),
          (show ∀ᵐ t ∂radialMeasure,t≠r from (ae_iff.mpr (by simp [radialMeasure]))),
          regularRadial_coe (fun t => -(t^2*ψ' t)) (by fun_prop)] with t ht h hft
        by_cases ht' : r<t
        · rw [neutralPrimitive,if_pos ⟨hr,ht,ht'.le⟩,indicator_of_mem (show t∈Ioi r from ht'),show f t=-(t^2*ψ' t) from hft]
          field_simp [ht.1.ne']
        · rw [neutralPrimitive,if_neg (fun h' => ht' (lt_of_le_of_ne h'.2.2 (Ne.symm h))),
            indicator_of_notMem (show t∉Ioi r from ht'),zero_mul]
      _ = _ := by
        rw [radialMeasure,setIntegral_indicator measurableSet_Ioi]
        rw [show Ioc (0:ℝ) 1 ∩ Ioi r = Ioc r 1 from Set.ext fun t =>
          ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hr.1.trans h.1,h.2⟩,h.1⟩⟩]
  rw [q,←intervalIntegral.integral_of_le hr.2,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (cc.intervalIntegrable ..),wall]
  ring


private def transposeVolterra : RealRadialL2 →L[ℝ] RealRadialL2 :=
  boundedRadialKernel _ (neutral_primitive_measurable.comp measurable_swap)
    (fun r t => (neutral_primitive_bounds t r).2)

private theorem transpose_read (f : RealRadialL2) :
    (transposeVolterra f:ℝ→ℝ) =ᵐ[radialMeasure] fun r => ∫ t,neutralPrimitive t r*f t ∂radialMeasure :=
  bounded_kernel_apply _ (neutral_primitive_measurable.comp measurable_swap) (fun r t => (neutral_primitive_bounds t r).2) f

private theorem transpose_is_adjoint : transposeVolterra=neutralVolterra.adjoint := by
  ext1 g
  apply ext_inner_left ℝ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  have fg : Integrable (fun q : ℝ×ℝ => g q.1*f q.2*neutralPrimitive q.1 q.2) (radialMeasure.prod radialMeasure) := by
    have mf := (Lp.stronglyMeasurable f).measurable
    have mg := (Lp.stronglyMeasurable g).measurable
    have ints (h : RealRadialL2) := ((Lp.memLp h).integrable (by norm_num : 1≤(2:ℝ≥0∞))).norm
    apply ((ints g).mul_prod (ints f)).mono' (((mg.comp measurable_fst).mul (mf.comp measurable_snd)).mul
      neutral_primitive_measurable).aestronglyMeasurable
    exact ae_of_all _ fun q => by
      rw [norm_mul,norm_mul]
      exact mul_le_of_le_one_right (by positivity) (neutral_primitive_bounds ..).2
  calc
    _ = ∫ t,∫ r,g r*f t*neutralPrimitive r t ∂radialMeasure ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [transpose_read g] with t ht
      rw [RCLike.inner_apply,conj_trivial,ht,←integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by ring
    _ = ∫ r,∫ t,g r*f t*neutralPrimitive r t ∂radialMeasure ∂radialMeasure :=
      integral_integral_swap (by exact fg.swap)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [neutral_volterra_apply f] with r hr
      rw [RCLike.inner_apply,conj_trivial,hr,←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by ring

private theorem gram_kernel {r s : ℝ} (hr : r∈Ioc (0:ℝ) 1) (hs : s∈Ioc (0:ℝ) 1) :
    (∫ t,neutralPrimitive r t*neutralPrimitive s t ∂radialMeasure)=neutralGreen r s := by
  let a := max r s
  have a0 : 0<a := hr.1.trans_le (le_max_left ..)
  have a1 : a≤1 := max_le hr.2 hs.2
  have eqn : (∫ t,neutralPrimitive r t*neutralPrimitive s t ∂radialMeasure)=
      ∫ t in Ioc a 1,(r^2*s^2)*t⁻¹^4 := by
    calc
      _ = ∫ t,(Ioi a).indicator (fun t => (r^2*s^2)*t⁻¹^4) t ∂radialMeasure := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)),
          (show ∀ᵐ t ∂radialMeasure,t≠a from ae_iff.mpr (by simp [radialMeasure]))] with t ht ne
        by_cases h : t∈Ioi a
        · have ha : a≤t := le_of_lt h
          rw [neutralPrimitive,neutralPrimitive,if_pos ⟨hr,ht,(le_max_left ..).trans ha⟩,
            if_pos ⟨hs,ht,(le_max_right ..).trans ha⟩,indicator_of_mem h,inv_pow]
          ring
        · have nc : ¬(r≤t ∧ s≤t) := fun p => h (lt_of_le_of_ne (max_le p.1 p.2) ne.symm)
          rw [indicator_of_notMem h]
          by_cases ht' : r≤t
          · rw [show neutralPrimitive s t=0 from if_neg (fun q => nc ⟨ht',q.2.2⟩),mul_zero]
          · rw [show neutralPrimitive r t=0 from if_neg (fun q => ht' q.2.2),zero_mul]
      _ = _ := by
        rw [radialMeasure,setIntegral_indicator measurableSet_Ioi]
        rw [show Ioc (0:ℝ) 1 ∩ Ioi a=Ioc a 1 from Set.ext fun t =>
          ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨a0.trans h.1,h.2⟩,h.1⟩⟩]
  rw [eqn,←intervalIntegral.integral_of_le a1,intervalIntegral.integral_const_mul]
  let F := fun t : ℝ => -(t⁻¹)^3/3
  have deriv (t : ℝ) (ht : t∈Icc a 1) : HasDerivAt F (t⁻¹^4) t := by
    have tp := a0.trans_le ht.1
    convert ((((hasDerivAt_id t).inv tp.ne').pow 3).neg.div_const 3) using 1
    simp only [id_eq,Pi.inv_apply,show (3:ℕ)-1=2 by decide]
    field_simp [tp.ne']
    ring
  have ci : IntervalIntegrable (fun t => t⁻¹^4) volume a 1 :=
    (((continuousOn_id.inv₀ (fun t ht => (a0.trans_le ht.1).ne')).pow 4)).intervalIntegrable_of_Icc a1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => deriv t (uIcc_of_le a1 ▸ ht)) ci]
  by_cases e : r≤s
  · rw [neutralGreen,min_eq_left e,max_eq_right e]
    simp only [F,a,max_eq_right e,inv_one,one_pow]
    unfold UV.OpticalPairVolume.outerSol
    field_simp [hs.1.ne']
    ring
  · have sr := le_of_not_ge e
    rw [neutralGreen,min_eq_right sr,max_eq_left sr]
    simp only [F,a,max_eq_left sr,inv_one,one_pow]
    unfold UV.OpticalPairVolume.outerSol
    field_simp [hr.1.ne']
    ring

/-- Bounded, positive zero-energy Green operator in the coordinate r²ψ.
Its quadratic form is the squared norm of the adjoint Volterra response. -/
def neutralRadialGreenOperator : RealRadialL2 →L[ℝ] RealRadialL2 :=
  neutralVolterra ∘L neutralVolterra.adjoint

/-- The operator inverse obtained from the energy coordinates has exactly
the same Green kernel as the regular solution at the neutral tip. -/
theorem radial_green_operator_apply (f : RealRadialL2) :
    (neutralRadialGreenOperator f:ℝ→ℝ) =ᵐ[radialMeasure] fun r => ∫ s,neutralGreen r s*f s ∂radialMeasure := by
  rw [neutralRadialGreenOperator,←transpose_is_adjoint]
  filter_upwards [neutral_volterra_apply (transposeVolterra f),
    ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r h hr
  change neutralVolterra (transposeVolterra f) r=_
  rw [h]
  let g := fun (t s : ℝ) => neutralPrimitive r t*(neutralPrimitive s t*f s)
  have hi : Integrable (Function.uncurry g) (radialMeasure.prod radialMeasure) := by
    apply ((integrable_const (1:ℝ)).mul_prod ((Lp.memLp f).integrable (by norm_num : 1≤(2:ℝ≥0∞))).norm).mono'
    · have h1 : Measurable (fun q : ℝ×ℝ => neutralPrimitive r q.1) :=
        neutral_primitive_measurable.comp (measurable_const.prodMk measurable_fst)
      exact (h1.mul ((neutral_primitive_measurable.comp measurable_swap).mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd))).aestronglyMeasurable
    · exact ae_of_all _ fun q => by
        have c1 := (neutral_primitive_bounds r q.1).2
        have c2 := (neutral_primitive_bounds q.2 q.1).2
        simp only [Function.uncurry,g,norm_mul,one_mul]
        exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) c1).trans (mul_le_of_le_one_left (norm_nonneg _) c2)
  calc
    _ = ∫ t,∫ s,g t s ∂radialMeasure ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [transpose_read f] with t ht
      rw [ht,integral_const_mul]
    _ = ∫ s,∫ t,g t s ∂radialMeasure ∂radialMeasure := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with s hs
      simp only [g,←mul_assoc,integral_mul_const,gram_kernel hr hs]

/-- Weak inverse on the graph of the weighted energy coordinate. The
identity pairs with arbitrary L² energy data and therefore covers closure
in the graph norm. -/
theorem neutral_radial_weak_inverse (u f : RealRadialL2) :
    (∃ w : RealRadialL2, neutralVolterra w=u ∧
      ∀ z : RealRadialL2,⟪w,z⟫_ℝ=⟪f,neutralVolterra z⟫_ℝ) ↔
    u=neutralRadialGreenOperator f := by
  constructor
  · rintro ⟨w,rfl,eqn⟩
    have e : w=neutralVolterra.adjoint f :=
      ext_inner_right ℝ fun z => (eqn z).trans (neutralVolterra.adjoint_inner_left z f).symm
    rw [e]
    rfl
  · rintro rfl
    exact ⟨neutralVolterra.adjoint f,rfl,fun z => neutralVolterra.adjoint_inner_left z f⟩

end UV.OpticalPairVolume
