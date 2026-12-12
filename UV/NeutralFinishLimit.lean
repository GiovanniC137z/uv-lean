import UV.NeutralFinishProduct

/-! Strong convergence on the prepared mode and the bounded cell potential. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Topology
open private heat_norm heat_smooth from UV.NeutralFinishProduct
open private groundNormalizer from UV.NeutralTipComplexTransfer
private abbrev Op := RadialL2→L[ℂ]RadialL2
private abbrev G := complexNeutralGreen
private abbrev P := neutralFriedrichsHeat
private abbrev u := neutralPreparedMode
private local instance : Nontrivial RadialL2 := ⟨⟨neutralPreparedMode,0,fun h => by
  have h1 := neutral_prepared_mode_unit
  rw [h,norm_zero] at h1
  norm_num at h1⟩⟩

private theorem core_closure {R M : Op} (hr : 0 ≤ R) (rel : G*(1-M*R)=R) :
    u ∈ closure (Set.range (R*R : Op)) := by
  change u ∈ (LinearMap.range (R*R : Op).toLinearMap).topologicalClosure
  rw [←Submodule.orthogonal_orthogonal_eq_closure]
  erw [(R*R).orthogonal_range]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro x hx
  have ar : R.adjoint = R := (IsSelfAdjoint.of_nonneg hr).star_eq
  have rrx : R (R x)=0 := by
    change (R*R).adjoint x=0 at hx
    simpa only [ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp,ar,ContinuousLinearMap.comp_apply] using hx
  have rx : R x=0 := by
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    rw [←R.adjoint_inner_left,ar,rrx,inner_zero_left]
  have gx : G x = 0 := by
    have h := congrArg (fun A : Op => A x) rel
    change G (x-M (R x))=R x at h
    simpa [rx] using h
  let v := radialComplexLift neutralRegularMode
  let k := neutralFrequency^2
  have kp : 0<k := sq_pos_of_pos (pi_pos.trans neutral_first_regular_mode.1.1)
  have gv : G v=k⁻¹ • v := by
    unfold G v k
    rw [complex_neutral_green_lift,neutral_radial_ground_inverse,map_smul]
  have ag : G.adjoint=G := complex_neutral_green_isPositive.isSelfAdjoint.star_eq
  have eq : ⟪x,G v⟫=0 := by rw [←G.adjoint_inner_left,ag,gx,inner_zero_left]
  rw [gv,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right] at eq
  change ⟪x,(groundNormalizer⁻¹ : ℝ) • v⟫ = 0
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,
    (mul_eq_zero.mp eq).resolve_left (Complex.ofReal_ne_zero.mpr (inv_pos.mpr kp).ne'),mul_zero]

/-- Prepared-state product limit, requiring no injectivity or density
postulate for the Green operator. -/
theorem neutral_radial_split_vacuum {R M : RadialL2→L[ℂ]RadialL2} {t : ℝ} (ht : 0<t)
    (hr : 0 ≤ R) (rel : complexNeutralGreen*(1-M*R)=R)
    (hc : ∀ᶠ n : ℕ in atTop, ‖(1-(t/n) • M)*neutralFriedrichsHeat (t/n)‖≤1) :
    Tendsto (fun n : ℕ => (neutralFriedrichsHeat (t/n)*((1-(t/n) • M)*neutralFriedrichsHeat (t/n))^n) neutralPreparedMode) atTop
      (𝓝 (cfc (inverseHeat t) R neutralPreparedMode)) := by
  let Q : Op := cfc (inverseHeat t) R
  let S := fun n : ℕ => ((1-(t/n) • M)*neutralFriedrichsHeat (t/n))^n
  let A := fun n : ℕ => P (t/n)*S n
  have lim' := neutral_radial_split_core ht hr rel hc
  have pg := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr complex_neutral_green_isPositive
  have hp : ∀ᶠ n : ℕ in atTop, ‖P (t/n)‖≤1 :=
    (eventually_gt_atTop (0:ℕ)).mono fun n hn => heat_norm (div_pos ht (Nat.cast_pos.mpr hn)) pg
  have lim : Tendsto (fun n => A n*(R*R)) atTop (𝓝 ((R*R)*Q)) := by
    have hs : Tendsto (fun n : ℕ => (1-P (t/n))*G) atTop (𝓝 (0:Op)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero]
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (tendsto_const_div_atTop_nhds_zero_nat t)
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have c := cfc_commute_cfc (fun x : ℝ => x) (inverseHeat (t/n)) G
      rw [cfc_id' ℝ G complex_neutral_green_isPositive.isSelfAdjoint] at c
      erw [←((Commute.one_right G).sub_right c).eq]
      exact (heat_smooth (div_pos ht (Nat.cast_pos.mpr hn)) pg).1
    have near : Tendsto (fun n : ℕ => P (t/n)*(S n*(R*R)-(R*R)*Q)) atTop (𝓝 (0:Op)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero]
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (tendsto_iff_norm_sub_tendsto_zero.mp lim')
      filter_upwards [hp] with n h
      exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) h)
    have l := (near.sub (((hs.mul_const (1-M*R)).mul_const R).mul_const Q)).add_const ((R*R)*Q)
    simp only [zero_mul,sub_zero,zero_add] at l
    apply l.congr
    intro n
    change _=P (t/n)*S n*(R*R)
    rw [mul_assoc _ G,rel]
    noncomm_ring
  have com : Commute R Q := by
    have h := cfc_commute_cfc (fun x : ℝ => x) (inverseHeat t) R
    rwa [cfc_id' ℝ R (IsSelfAdjoint.of_nonneg hr)] at h
  rw [(com.mul_left com).eq] at lim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp (core_closure hr rel) (ε/3) (by positivity)
  let w := (R*R) v
  have lv : Tendsto (fun n => A n w) atTop (𝓝 (Q w)) :=
    (ContinuousLinearMap.apply ℂ RadialL2 v).continuous.continuousAt.tendsto.comp lim
  have ctr (L : Op) (hl : ‖L‖≤1) : dist (L u) (L w) < ε/3 := by
    rw [dist_eq_norm,←map_sub]
    exact ((L.le_of_opNorm_le hl _).trans (one_mul _).le).trans_lt (dist_eq_norm u w ▸ hv)
  filter_upwards [hc,hp,Metric.tendsto_nhds.mp lv (ε/3) (by positivity)] with n hc' hp' hn
  change dist (A n u) (Q u)<_
  exact (dist_triangle4_right _ _ (A n w) (Q w)).trans_lt (by
    linarith [ctr Q (heat_norm ht hr),ctr (A n) ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hp').trans
      ((norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) hc'))))])

open private radialMultiplier multiplied_memLp from UV.NeutralTipRadialResolvent
open private extension_real_apply from UV.NeutralTipComplexTransfer
open private radialFormInverse cell_capped_form_positive cell_gauss_potential_measurable
  cell_gauss_potential_envelope from UV.NeutralTipCellCoulombForm
open private UV.SeamResummed.positive_one_add_unit from UV.NeutralTipCappedTransfer

private theorem complex_multiplier {V : ℝ→ℝ} (mV : Measurable V) {C : ℝ}
    (cap : ∀ᵐ r ∂radialMeasure, ‖V r‖≤C) :
    ∃ M : Op, ∀ f : RadialL2, ∀ᵐ r ∂radialMeasure,M f r=(V r:ℂ)*f r := by
  let A := radialMultiplier V mV cap
  refine ⟨neutralComplexExtension A,fun f => ?_⟩
  let x := radialRealPart f
  let y := radialImagPart f
  let a := radialComplexLift (A x)
  let b := radialComplexLift (A y)
  rw [show neutralComplexExtension A f=a+Complex.I • b from extension_real_apply A f]
  filter_upwards [Lp.coeFn_add a (Complex.I • b),Lp.coeFn_smul Complex.I b,
    Complex.ofRealCLM.coeFn_compLpL (A x),Complex.ofRealCLM.coeFn_compLpL (A y),
    (multiplied_memLp V mV cap x).coeFn_toLp,(multiplied_memLp V mV cap y).coeFn_toLp,
    Complex.reCLM.coeFn_compLpL f, Complex.imCLM.coeFn_compLpL f] with r h1 h2 h3 h4 h5 h6 h7 h8
  change a r=(A x r:ℂ) at h3
  change b r=(A y r:ℂ) at h4
  change A x r=V r*x r at h5
  change A y r=V r*y r at h6
  change x r=(f r).re at h7
  change y r=(f r).im at h8
  rw [h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul,h3,h4,h5,h6,h7,h8,Complex.ofReal_mul,Complex.ofReal_mul]
  linear_combination (V r:ℂ) * Complex.re_add_im (f r)

private theorem step_mul {V : ℝ→ℝ} {M : Op}
    (rep : ∀ f : RadialL2, ∀ᵐ r ∂radialMeasure,M f r=(V r:ℂ)*f r) (h : ℝ) (f : RadialL2) :
    ∀ᵐ r ∂radialMeasure,(1-h • M : Op) f r=((1-h*V r:ℝ):ℂ)*f r := by
  filter_upwards [Lp.coeFn_sub f (h • M f),Lp.coeFn_smul h (M f),rep f] with r h1 h2 h3
  change (f-h • M f) r=_
  rw [h1,Pi.sub_apply,h2,Pi.smul_apply,Complex.real_smul,h3,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul]
  ring

private theorem step_ctr {V : ℝ→ℝ} {M : Op}
    (rep : ∀ f : RadialL2, ∀ᵐ r ∂radialMeasure,M f r=(V r:ℂ)*f r) {h : ℝ} (hh : 0<h)
    (hc : ∀ᵐ r ∂radialMeasure, h*V r ∈ Icc (0:ℝ) 1) :
    ‖(1-h • M)*P h‖≤1 := by
  have free : ‖P h‖≤1 := heat_norm hh ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr complex_neutral_green_isPositive)
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) free).trans ?_)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [step_mul rep h f,hc] with r he hb
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hb.2)]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ hb.1) (norm_nonneg _)

private theorem cap_transfer (b : CellBasis) (z : Spatial) (e : ℝ) (N : ℕ) :
    ∃ M : Op, (∀ f : RadialL2, ∀ᵐ r ∂radialMeasure,
      M f r=((e^2*min (neutralCellGaussPotential b z r) N:ℝ):ℂ)*f r) ∧
      0 ≤ radialFormInverse (neutralCellCappedCoulombForm b z N) e ∧
      G*(1-M*radialFormInverse (neutralCellCappedCoulombForm b z N) e) =
        radialFormInverse (neutralCellCappedCoulombForm b z N) e := by
  let V := fun r => e^2*min (neutralCellGaussPotential b z r) N
  have m : Measurable V := ((cell_gauss_potential_measurable b z).min measurable_const).const_mul _
  have cap : ∀ᵐ r ∂radialMeasure,‖V r‖≤e^2*N := by
    filter_upwards [cell_gauss_potential_envelope b z] with r hr
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg e) (le_min hr.1 (Nat.cast_nonneg _)))]
    exact mul_le_mul_of_nonneg_left (min_le_right ..) (sq_nonneg e)
  obtain ⟨M,rep⟩ := complex_multiplier m cap
  let B := complexNeutralVolterra
  let D := neutralCellCappedCoulombForm b z N
  let A : Op := 1+e^2 • D
  have nd : 0≤ e^2 • D := smul_nonneg (sq_nonneg _)
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr (cell_capped_form_positive b z N))
  have unit : IsUnit A := UV.SeamResummed.positive_one_add_unit _ nd
  have pos : 0≤A := add_nonneg zero_le_one nd
  have invpos : 0≤Ring.inverse A := by
    have q := conjugate_nonneg pos (Ring.inverse A)
    rwa [←Ring.inverse_star,(IsSelfAdjoint.of_nonneg pos).star_eq,Ring.inverse_mul_cancel _ unit,one_mul] at q
  refine ⟨M,rep,conjugate_nonneg' invpos B,?_⟩
  have row : star B*M*B=e^2 • D := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    change ⟪B.adjoint (M (B x)),y⟫=⟪(e^2:ℝ) • D x,y⟫
    rw [B.adjoint_inner_left,L2.inner_def,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_left]
    change _=conj ((e^2:ℝ):ℂ)*⟪neutralCellCappedCoulombForm b z N x,y⟫
    rw [Complex.conj_ofReal,neutral_cell_capped_coulomb_form_pair,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [rep (B x)] with r h
    rw [RCLike.inner_apply,h,map_mul]
    unfold V neutralCellGaussPotential
    rw [Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  have id : B*A*Ring.inverse A*star B=B*star B := by
    rw [mul_assoc B,Ring.mul_inverse_cancel _ unit,mul_one]
  rw [show G=B*star B from rfl]
  change B*star B*(1-M*(B*Ring.inverse A*star B))=B*Ring.inverse A*star B
  calc
    _ = B*A*Ring.inverse A*star B - (B*star B)*(M*(B*Ring.inverse A*star B)) := by rw [id,mul_sub,mul_one]
    _ = _ := by
      have eqn : B*A=B*(1+star B*M*B) := by rw [row]
      rw [eqn]
      noncomm_ring

end UV.OpticalPairVolume
