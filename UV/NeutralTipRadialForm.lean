import UV.NeutralTipRadialInverse
import UV.ChargedRadialCutoff

/-! Closure of the exact quartic neutral form at the tip and the outer
Dirichlet wall. The test graph uses the derivative coordinate −r²ψ′. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge MeasureTheory Set Filter Real
open scoped InnerProductSpace Topology ContDiff ENNReal

private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

private theorem compact_div_sq_smooth {f : ℝ→ℝ} (h : ContDiff ℝ ∞ f) (supp : tsupport f⊆Ioo 0 1) :
    ContDiff ℝ ∞ (fun r => f r/r^2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases e : r=0
  · subst r
    have n : (0:ℝ)∉tsupport f := fun h => (lt_irrefl _ (supp h).1)
    have flat := notMem_tsupport_iff_eventuallyEq.mp n
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [flat] with t ht
    change f t=0 at ht
    simp [ht]
  · exact h.contDiffAt.div (contDiffAt_id.pow 2) (pow_ne_zero 2 e)

private theorem radial_orthogonal_tests {f : RealRadialL2}
    (h : ∀ v : ℝ→ℝ, ∀ hv : ContDiff ℝ ∞ v, tsupport v⊆Ioo 0 1 →
      ⟪regularRadial v hv.continuous,f⟫_ℝ=0) : f=0 := by
  have fi := (Lp.memLp f).integrable (by norm_num : 1≤(2:ℝ≥0∞))
  have z := (isOpen_Ioo (a:=(0:ℝ)) (b:=1)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ:=radialMeasure) (fi.locallyIntegrable.locallyIntegrableOn _)
    (fun u hu _ hs => by
      have step := h u hu hs
      rw [L2.inner_def] at step
      apply (integral_congr_ae ?_).trans step
      filter_upwards [regularRadial_coe u hu.continuous] with r hr
      simp [hr,mul_comm])
  apply Lp.ext
  have za : ∀ᵐ r ∂radialMeasure,r∈Ioo (0:ℝ) 1 := radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo
  filter_upwards [z,za,Lp.coeFn_zero ℝ 2 radialMeasure] with r hr h hc
  exact (hr h).trans hc.symm

open private UV.OpticalPairVolume.transposeVolterra UV.OpticalPairVolume.transpose_read UV.OpticalPairVolume.transpose_is_adjoint from UV.NeutralTipRadialInverse

private theorem adjoint_on_compact_test (f : ℝ→ℝ) (cf : ContDiff ℝ ∞ f) (supp : tsupport f⊆Ioo 0 1) :
    let v := fun r : ℝ => r^2*f r
    let g := fun r => deriv v r/r^2
    ∃ hg : Continuous g, neutralVolterra.adjoint (regularRadial g hg)=regularRadial f cf.continuous := by
  intro v g
  have cv : ContDiff ℝ ∞ v := (contDiff_id.pow 2).mul cf
  have vd := (contDiff_infty_iff_deriv.mp cv).2
  have ss : tsupport (deriv v)⊆Ioo 0 1 :=
    (closure_minimal (support_deriv_subset (f:=v)) (isClosed_tsupport v)).trans (tsupport_mul_subset_right.trans supp)
  have hg := (compact_div_sq_smooth vd ss).continuous
  refine ⟨hg,?_⟩
  rw [←UV.OpticalPairVolume.transpose_is_adjoint]
  let w := regularRadial g hg
  apply Lp.ext
  filter_upwards [UV.OpticalPairVolume.transpose_read w,regularRadial_coe f cf.continuous,
    ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht he h
  change UV.OpticalPairVolume.transposeVolterra w t=regularRadial f cf.continuous t
  rw [ht,show regularRadial f cf.continuous t=f t from he]
  have e : (∫ r,neutralPrimitive r t*w r ∂radialMeasure)=(t^2)⁻¹*(∫ r in (0:ℝ)..t,deriv v r) := by
    rw [intervalIntegral.integral_of_le h.1.le,←integral_const_mul]
    calc
      _ = ∫ r,(Iic t).indicator (fun r => (t^2)⁻¹*deriv v r) r ∂radialMeasure := by
        apply integral_congr_ae
        filter_upwards [regularRadial_coe g hg,ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hg' hr
        by_cases hr' : r∈Iic t
        · rw [indicator_of_mem hr',neutralPrimitive,if_pos ⟨hr,h,hr'⟩,show w r=g r from hg']
          dsimp [g]
          field_simp [hr.1.ne']
        · rw [indicator_of_notMem hr',neutralPrimitive,if_neg (fun h => hr' h.2.2),zero_mul]
      _ = _ := by
        rw [radialMeasure,setIntegral_indicator measurableSet_Iic]
        rw [show Ioc (0:ℝ) 1∩Iic t=Ioc 0 t from Set.ext fun r =>
          ⟨fun hp => ⟨hp.1.1,hp.2⟩,fun hp => ⟨⟨hp.1,hp.2.trans h.2⟩,hp.2⟩⟩]
  rw [e,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => (cv.differentiable (by simp) r).hasDerivAt) (vd.continuous.intervalIntegrable ..)]
  simp only [v,zero_pow (by decide : 2≠0),zero_mul,sub_zero,←mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 h.1.ne'),one_mul]

/-- The Volterra coordinate is injective. Every smooth compact test
appears in the range of its adjoint by a single integration by parts. -/
theorem neutral_volterra_injective : Function.Injective neutralVolterra := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply radial_orthogonal_tests
  intro v cv sv
  obtain ⟨h,e⟩ := adjoint_on_compact_test v cv sv
  rw [←e,neutralVolterra.adjoint_inner_left,hf,inner_zero_right]

/-- The norm of the closed form coordinate gives the unshifted quartic
radial energy on the smooth original test domain. -/
def neutralEnergyCoordinate (ψ : ℝ→ℝ) (hψ : ContDiff ℝ ∞ ψ) : RealRadialL2 :=
  regularRadial (fun r => -(r^2*deriv ψ r)) (by
    have h := ((contDiff_infty_iff_deriv.mp hψ).2).continuous
    fun_prop)

theorem neutral_energy_coordinate_norm (ψ : ℝ→ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ‖neutralEnergyCoordinate ψ hψ‖^2=∫ r in Ioc (0:ℝ) 1,r^4*(deriv ψ r)^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [regularRadial_coe (fun r => -(r^2*deriv ψ r)) (by
    have h := ((contDiff_infty_iff_deriv.mp hψ).2).continuous
    fun_prop)] with r hr
  rw [show neutralEnergyCoordinate ψ hψ r=-(r^2*deriv ψ r) from hr]
  simp [RCLike.inner_apply]
  ring

private def neutralSmoothEnergy : Set RealRadialL2 :=
  {x | ∃ ψ : ℝ→ℝ, ∃ h : ContDiff ℝ ∞ ψ, tsupport ψ⊆Ioo 0 1 ∧ x=neutralEnergyCoordinate ψ h}

open private UV.ChargedBridge.cutoff_eventual from UV.ChargedRadialCutoff

private theorem cutoff_energy_approx (f : ℝ→ℝ) (cf : ContDiff ℝ ∞ f) (supp : tsupport f⊆Ioo 0 1) :
    regularRadial f cf.continuous ∈ closure neutralSmoothEnergy := by
  let g := fun r : ℝ => -(f r/r^2)
  have cg : ContDiff ℝ ∞ g := (compact_div_sq_smooth cf supp).neg
  let ψ := fun r : ℝ => ∫ t in (1:ℝ)..r,g t
  have hd (r : ℝ) : HasDerivAt ψ (g r) r :=
    (cg.continuous.integral_hasStrictDerivAt 1 r).hasDerivAt
  have ψs : ContDiff ℝ ∞ ψ :=
    contDiff_infty_iff_deriv.mpr ⟨fun r => (hd r).differentiableAt,by
      rw [show deriv ψ=g from funext fun r => (hd r).deriv]
      exact cg⟩
  let Q := fun n => radialCutoff n
  let p := fun n r => Q n r*ψ r
  have ps n : ContDiff ℝ ∞ (p n) := (radial_cutoff_smooth n).mul ψs
  let a := fun n => neutralEnergyCoordinate (p n) (ps n)
  have aa : ∀ n,a n∈neutralSmoothEnergy :=
    fun n => ⟨p n,ps n,(tsupport_mul_subset_left (f:=Q n) (g:=ψ)).trans (radial_cutoff_support n),rfl⟩
  have lim : Tendsto a atTop (𝓝 (regularRadial f cf.continuous)) := by
    have hμ : ∀ᵐ r ∂radialMeasure,r∈Ioo (0:ℝ) 1 := radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo
    have wall : ψ 1=0 := intervalIntegral.integral_same
    let w := fun r => r^2*ψ r
    have dc : Continuous (deriv w) := (contDiff_infty_iff_deriv.mp ((contDiff_id.pow 2).mul ψs)).2.continuous
    obtain ⟨M,derivCap⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn dc.continuousOn
    have m0 : 0≤M := (norm_nonneg _).trans (derivCap 0 (by simp))
    have tent (r : ℝ) (hr : r∈Icc (0:ℝ) 1) : |w r|≤(2*M)*(r*(1-r)) := by
      have d r := (((contDiff_id.pow 2).mul ψs).differentiable (by simp) r).hasDerivAt
      have lip (r s : ℝ) (a : r∈Icc (0:ℝ) 1) (b : s∈Icc (0:ℝ) 1) :=
        (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r _ => (d r).hasDerivWithinAt) derivCap a b
      have norm0 := lip 0 r (by simp) hr
      have norm1 := lip 1 r (by simp) hr
      have w0 : w 0=0 := by simp [w]
      have w1 : w 1=0 := by simp [w,wall]
      change ‖w r-w 0‖≤M*‖r-0‖ at norm0
      change ‖w r-w 1‖≤M*‖r-1‖ at norm1
      rw [w0,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg hr.1] at norm0
      rw [w1,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hr.2)] at norm1
      rcases le_total r (1/2) with h|h
      · exact norm0.trans (by nlinarith only [mul_nonneg (mul_nonneg m0 hr.1) (show 0≤1-2*r by linarith)])
      · exact norm1.trans (by nlinarith only [mul_nonneg (mul_nonneg m0 (sub_nonneg.mpr hr.2)) (show 0≤2*r-1 by linarith)])
    obtain ⟨B,b0,dCap⟩ := cutoff_gradient_bound_of_tent (u:=w) (show 0≤2*M by positivity) tent
    let F := fun n r => -(r^2*deriv (p n) r)
    have cF (n : ℕ) : Continuous (F n) := by
      have cg := ((contDiff_infty_iff_deriv.mp (ps n)).2).continuous
      dsimp [F]
      fun_prop
    have point (n r) (hr : r∈Ioo (0:ℝ) 1) :
        F n r-f r=(Q n r-1)*f r-deriv (Q n) r*w r := by
      have prod := (((radial_cutoff_smooth n).differentiable (by simp) r).hasDerivAt.mul (hd r)).deriv
      change deriv (p n) r=_ at prod
      dsimp only [F,w]
      rw [prod]
      dsimp only [g]
      field_simp [hr.1.ne']
      ring
    have dom : Tendsto (fun n => ∫ r,(F n r-f r)^2 ∂radialMeasure) atTop (𝓝 0) := by
      rw [←integral_zero ℝ]
      apply tendsto_integral_of_dominated_convergence (bound:=fun r => (|f r|+B)^2)
      · exact fun n => ((cF n).sub cf.continuous).aestronglyMeasurable.pow 2
      · exact (((cf.continuous.abs.add (continuous_const : Continuous (fun _ : ℝ => B))).pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      · intro n
        filter_upwards [hμ] with r hr
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have lq : |Q n r-1|≤1 := abs_le.mpr ⟨by dsimp [Q,radialCutoff]; linarith [smoothTransition.nonneg ((n:ℝ)*(r*(1-r))-1)],
          by dsimp [Q,radialCutoff]; linarith [smoothTransition.le_one ((n:ℝ)*(r*(1-r))-1)]⟩
        rw [←sq_abs,point n r hr]
        apply pow_le_pow_left₀ (abs_nonneg _) _ 2
        calc
          _ ≤ |(Q n r-1)*f r|+|deriv (Q n) r*w r| := abs_sub ..
          _ ≤ _ := by
            rw [abs_mul]
            exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) lq) (dCap n r hr)
      · filter_upwards [hμ] with r hr
        exact tendsto_const_nhds.congr' ((UV.ChargedBridge.cutoff_eventual hr).mono fun n h => by simp [point n r hr,h.1,h.2,Q])
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have lim := continuous_sqrt.continuousAt.tendsto.comp dom
    simp only [sqrt_zero] at lim
    apply lim.congr
    intro n
    have norm_eq := radial_norm (a n-regularRadial f cf.continuous) (fun r => F n r-f r)
      (by
        filter_upwards [Lp.coeFn_sub (a n) (regularRadial f cf.continuous),regularRadial_coe _ (cF n),
          regularRadial_coe f cf.continuous] with r hs ha hf
        rw [hs,Pi.sub_apply,show a n r=F n r from ha,hf])
    change (∫ r,(F n r-f r)^2 ∂radialMeasure) = ‖a n-regularRadial f cf.continuous‖^2 at norm_eq
    change sqrt (∫ r,(F n r-f r)^2 ∂radialMeasure)=_
    rw [norm_eq,sqrt_sq (norm_nonneg _)]
  exact isClosed_closure.mem_of_tendsto lim (.of_forall fun n => subset_closure (aa n))


private def smoothEnergySubmodule : Submodule ℝ RealRadialL2 where
  carrier := neutralSmoothEnergy
  zero_mem' := by
    refine ⟨fun _ => 0,contDiff_const,by simp [tsupport],?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_zero ℝ 2 radialMeasure,
      regularRadial_coe (fun r : ℝ => -(r^2*deriv (fun _ : ℝ => (0:ℝ)) r)) (by simp; fun_prop)] with r h1 h2
    change (neutralEnergyCoordinate (fun _ : ℝ => (0:ℝ)) contDiff_const) r= _ at h2
    rw [h1,h2,deriv_const,mul_zero,neg_zero,Pi.zero_apply]
  add_mem' := by
    rintro _ _ ⟨ψ,cp,sp,rfl⟩ ⟨φ,cq,sq,rfl⟩
    have supp : tsupport (ψ+φ)⊆Ioo 0 1 :=
      (tsupport_add (f:=ψ) (g:=φ)).trans (union_subset sp sq)
    refine ⟨ψ+φ,cp.add cq,supp,?_⟩
    apply Lp.ext
    have hψ := ((contDiff_infty_iff_deriv.mp cp).2).continuous
    have hφ := ((contDiff_infty_iff_deriv.mp cq).2).continuous
    have hsum := ((contDiff_infty_iff_deriv.mp (cp.add cq)).2).continuous
    filter_upwards [Lp.coeFn_add (neutralEnergyCoordinate ψ cp) (neutralEnergyCoordinate φ cq),
      regularRadial_coe (fun r => -(r^2*deriv ψ r)) (by fun_prop),regularRadial_coe (fun r => -(r^2*deriv φ r)) (by fun_prop),
      regularRadial_coe (fun r => -(r^2*deriv (ψ+φ) r)) (by fun_prop)] with r h0 hp hq hsum'
    rw [h0,Pi.add_apply,show neutralEnergyCoordinate ψ cp r= _ from hp,show neutralEnergyCoordinate φ cq r=_ from hq,
      show neutralEnergyCoordinate (ψ+φ) (cp.add cq) r=_ from hsum']
    rw [deriv_add (cp.differentiable (by simp) r) (cq.differentiable (by simp) r)]
    ring
  smul_mem' := by
    rintro t _ ⟨ψ,h,s,rfl⟩
    have c : ContDiff ℝ ∞ (fun r => t*ψ r) := contDiff_const.mul h
    have sc : tsupport (fun r => t*ψ r) ⊆ Ioo 0 1 := (tsupport_mul_subset_right (f:=fun _ => t)).trans s
    refine ⟨_,c,sc,?_⟩
    apply Lp.ext
    have hp := ((contDiff_infty_iff_deriv.mp h).2).continuous
    have htp := ((contDiff_infty_iff_deriv.mp c).2).continuous
    filter_upwards [Lp.coeFn_smul t (neutralEnergyCoordinate ψ h),
      regularRadial_coe (fun r => -(r^2*deriv ψ r)) (by fun_prop),
      regularRadial_coe (fun r => -(r^2*deriv (fun s => t*ψ s) r)) (by fun_prop)] with r h1 h2 h3
    rw [h1,Pi.smul_apply,smul_eq_mul,show neutralEnergyCoordinate ψ h r=_ from h2,
      show neutralEnergyCoordinate _ c r=_ from h3]
    rw [deriv_const_mul _ (h.differentiable (by simp) r)]
    ring

private theorem dense_neutral_energy : Dense neutralSmoothEnergy := by
  let V := smoothEnergySubmodule.topologicalClosure
  haveI : CompleteSpace V := (Submodule.isClosed_topologicalClosure smoothEnergySubmodule).completeSpace_coe
  have zero : Vᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro f hf
    change f=0
    apply radial_orthogonal_tests
    intro ψ h s
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).mp hf _ (cutoff_energy_approx ψ h s)
  have top : V=⊤ := Submodule.orthogonal_eq_bot_iff.mp zero
  rw [dense_iff_closure_eq]
  exact congrArg (fun p : Submodule ℝ RealRadialL2 => (p : Set RealRadialL2)) top

/-- The completion of the physical neutral kinetic form is precisely
the Volterra graph. The first coordinate is the conjugated radial state
and the second is its weighted derivative with the sign fixed above. -/
theorem neutral_friedrichs_form_graph :
    closure {v : RealRadialL2×RealRadialL2 | ∃ ψ : ℝ→ℝ, ∃ h : ContDiff ℝ ∞ ψ,
      tsupport ψ⊆Ioo 0 1 ∧
      v=(regularRadial (fun r => r^2*ψ r) (continuous_id.pow 2 |>.mul h.continuous),neutralEnergyCoordinate ψ h)} =
    range (fun w : RealRadialL2 => (neutralVolterra w,w)) := by
  let F := fun w : RealRadialL2 => (neutralVolterra w,w)
  have con : Continuous F := neutralVolterra.continuous.prodMk continuous_id
  have graph : range F = {v : RealRadialL2×RealRadialL2 | neutralVolterra v.2=v.1} := by
    ext v
    exact ⟨fun ⟨w,e⟩ => e ▸ rfl,fun e => ⟨v.2,Prod.ext e rfl⟩⟩
  have test (ψ : ℝ→ℝ) (h : ContDiff ℝ ∞ ψ) (sp : tsupport ψ⊆Ioo 0 1) :
      F (neutralEnergyCoordinate ψ h) =
        (regularRadial (fun r => r^2*ψ r) (continuous_id.pow 2 |>.mul h.continuous),neutralEnergyCoordinate ψ h) := by
    change (neutralVolterra (neutralEnergyCoordinate ψ h),neutralEnergyCoordinate ψ h) = _
    refine Prod.ext ?_ rfl
    have wall : ψ 1=0 := image_eq_zero_of_notMem_tsupport (fun hx => (lt_irrefl _ (sp hx).2))
    exact neutral_volterra_reconstruct (fun r => (h.differentiable (by simp) r).hasDerivAt)
      ((contDiff_infty_iff_deriv.mp h).2.continuous) wall
  have e : F '' neutralSmoothEnergy = {v : RealRadialL2×RealRadialL2 | ∃ ψ : ℝ→ℝ, ∃ h : ContDiff ℝ ∞ ψ,
      tsupport ψ⊆Ioo 0 1 ∧
      v=(regularRadial (fun r => r^2*ψ r) (continuous_id.pow 2 |>.mul h.continuous),neutralEnergyCoordinate ψ h)} := by
    ext v
    constructor
    · rintro ⟨_,⟨ψ,h,sp,rfl⟩,rfl⟩
      exact ⟨ψ,h,sp,test ψ h sp⟩
    · rintro ⟨ψ,h,sp,rfl⟩
      exact ⟨neutralEnergyCoordinate ψ h,⟨ψ,h,sp,rfl⟩,test ψ h sp⟩
  rw [←e]
  apply le_antisymm (closure_minimal (image_subset_range _ _) (graph ▸ ?_ : IsClosed (range F))) ?_
  · exact isClosed_eq (neutralVolterra.continuous.comp continuous_snd) continuous_fst
  · have h := image_closure_subset_closure_image (s:=neutralSmoothEnergy) con
    rwa [dense_neutral_energy.closure_eq,image_univ] at h

end UV.OpticalPairVolume
