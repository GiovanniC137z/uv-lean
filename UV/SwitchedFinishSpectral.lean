import UV.SwitchedFinishTransfer
import UV.SwitchedFinishWindow
import UV.SelectionFinishMarginal
/-! Interior switching is the full nonzero-angular Friedrichs heat
between the neutral preparations. The proof uses every radial eigenmode,
then passes to general endpoints by the contraction estimate. -/
noncomputable section
namespace UV.ClosedReturn
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.OpticalPairVolume
open UV.OpticalCurrentCone UV.NeutralTipCharge UV.NeutralTipPair UV.SeamResummed UV.SeamAngular
open MeasureTheory Real Set Filter
open scoped Topology ComplexInnerProductSpace ENNReal
open private UV.SeamAngular.mesh_zero from UV.ContinueSeamClockLimit
open private UV.OpticalPairVolume.step_norm from UV.SelectionFinishProduct
open private UV.SeamAngular.paired_radial_test from UV.SelectionFinishMarginal
open private UV.ChargedBridge.scale_mode from UV.ChargedRadialBasis

private theorem sum_limit {ι:Type} (B : HilbertBasis ι ℂ RadialL2) (x v : RadialL2)
    (U : ℕ→RadialL2→L[ℂ]RadialL2) (hn:∀ n,‖U n‖≤1) (z:ℕ→ℂ) (a L:ℂ) (coeff:ι→ℝ)
    (hz:Tendsto z atTop (𝓝 a))
    (h:Tendsto (fun n=> z n*⟪v,U n x⟫) atTop (𝓝 L))
    (hl:∀ i,Tendsto (fun n=> U n (B i)) atTop (𝓝 (coeff i • B i))) :
    HasSum (fun i => a*(B.repr x i*⟪v,coeff i • B i⟫)) L := by
  classical
  let W (s:Finset ι) := ∑ i∈s,B.repr x i • B i
  have wt : Tendsto W atTop (𝓝 x) := B.hasSum_repr x
  let F (i:ι) := a*(B.repr x i*⟪v,coeff i • B i⟫)
  have l (s:Finset ι) : Tendsto (fun n=> z n*⟪v,U n (W s)⟫) atTop (𝓝 (∑ i∈s,F i)) := by
    simp only [W,map_sum,map_smul,inner_sum,inner_smul_right,Finset.mul_sum]
    exact tendsto_finset_sum _ fun i _=>hz.mul
      (((tendsto_const_nhds (x:=v)).inner (𝕜:=ℂ) (hl i)).const_mul _)
  have e := (tendsto_iff_norm_sub_tendsto_zero.mp wt).const_mul (‖a‖*‖v‖)
  rw [mul_zero] at e
  change Tendsto (fun s:Finset ι=> ∑ i∈s,F i) atTop (𝓝 L)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _=>norm_nonneg _) _ e
  intro s
  apply le_of_tendsto_of_tendsto (((l s).sub h).norm)
    ((hz.norm.mul_const ‖v‖).mul_const ‖W s-x‖)
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [←mul_sub,←inner_sub_right,←map_sub,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
    (((U n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hn n))) (norm_nonneg _))

set_option maxHeartbeats 1700000 in
theorem switched_friedrichs (J:AngularCharge) {T s t : ℝ}
    (hT : 0<T) (hs : 0<s) (hst : s<t) (ht : t≤T)
    (H f : ℝ→ℝ) (mH : Measurable H) (mf : Measurable f)
    {D C : ℝ} (bH : ∀ r,H r∈Icc 0 D) (bf : ∀ r,f r∈Icc 0 C)
    (ch : ContinuousOn H (Ioc 0 1)) (cf : ContinuousOn f (Ioc 0 1)) :
    let b := chargedBasis J
    ∃ (B : HilbertBasis b.index ℂ RadialL2) (v x:RadialL2),
      (∀ i, B i=radialComplexLift (b.basis i)) ∧
      (∀ᵐ r ∂radialMeasure, v r=(H r:ℂ)*neutralPreparedMode r) ∧
      (∀ᵐ r ∂radialMeasure, x r=(f r:ℂ)*neutralPreparedMode r) ∧
      HasSum (fun i=>(exp ((t-s)*neutralFrequency^2):ℂ)*
        (B.repr x i*⟪v,exp (-(t-s)*b.energy i) • B i⟫))
        (↑(∫ p,H (p.val s)*exp (-(((J:ℤ):ℝ)^2*switchAction s t p))*f (p.val t)
          ∂neutralContinuousRadialLaw hT):ℂ) := by
  intro b
  obtain ⟨B,bB⟩ := charged_complex_basis J b
  obtain ⟨v,hv⟩ := UV.SeamAngular.paired_radial_test mH bH
  obtain ⟨x,hx⟩ := UV.SeamAngular.paired_radial_test mf bf
  refine ⟨B,v,x,bB,hv,hx,?_⟩
  let V := fun r:ℝ=>((J:ℤ):ℝ)^2*r⁻¹^8
  have m : Measurable V := by unfold V;fun_prop
  have p (r): 0≤V r := by unfold V;positivity
  have c : ContinuousOn V (Ioc 0 1) := continuousOn_const.mul
    ((continuousOn_id.inv₀ (fun _ h=>h.1.ne')).pow _)
  have hx' : ∀ᵐ r ∂radialMeasure,x r=((r^2*neutralProfile r*f r:ℝ):ℂ) := by
    filter_upwards [hx,neutral_prepared_mode_coe] with r eq hu
    rw [eq,hu]
    push_cast; ring
  have transfer :
      ∃ k : ℕ→ℕ,(∀ n,k n≤2^n) ∧ Tendsto (fun n => (k n:ℝ)*(T/2^n)) atTop (𝓝 (t-s)) ∧
      Tendsto (fun n => (exp (k n*(T/2^n)*neutralFrequency^2):ℂ)*
        ⟪v,((neutralFriedrichsHeat (T/2^n)*selectionMultiplier V m p (T/2^n))^(k n)) x⟫) atTop
        (𝓝 (↑(∫ p,H (p.val s)*exp (-(∫ u in Ioc s t,V (p.val u)))*f (p.val t) ∂neutralContinuousRadialLaw hT):ℂ)) := by
    rcases ht.eq_or_lt with rfl|early
    · obtain ⟨k,kc,dur⟩ := selection_mesh hT ⟨hs,hst⟩
      have fin := selection_slab_transfer V m p H f mH mf bH bf hT ⟨hs,hst⟩ c ch v x hv hx' k kc dur
      simp only [selectionSlabWeight,←mul_assoc] at fin
      exact ⟨k,kc,dur,fin⟩
    · exact switched_slab_transfer V m p H f mH mf bH bf hT hs hst early c ch cf v x hv hx'
  obtain ⟨k,_,dur,lim⟩ := transfer
  unfold V at lim
  simp only [integral_const_mul] at lim
  let h (n:ℕ) := T/2^n
  let U (n:ℕ) := ((neutralFriedrichsHeat (h n)*selectionMultiplier V m p (h n))^(k n))
  haveI : Nontrivial RadialL2 := ⟨⟨neutralPreparedMode,0,fun h0 => by
    have h1 := neutral_prepared_mode_unit
    simp [h0] at h1⟩⟩
  have hn (n) : ‖U n‖≤1 := (norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _)
    (UV.OpticalPairVolume.step_norm V m p (show 0<h n by unfold h;positivity)))
  have hz := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (dur.mul_const (neutralFrequency^2)).rexp
  refine sum_limit B x v U hn (fun n=>(exp ((k n:ℝ)*(T/2^n)*neutralFrequency^2):ℂ)) _ _
    (fun i=>exp (-(t-s)*b.energy i)) hz lim ?_
  intro i
  have pos : 0<3*angularScale J := mul_pos (by norm_num) (angularScale_pos J)
  obtain ⟨g,hg,hb⟩ := selection_charge_green pos (UV.ChargedBridge.scale_mode.mpr (b.classicalMode i))
  have eq : complexNeutralGreen (radialComplexLift g)=B i := by
    rw [bB i]
    apply Lp.ext
    filter_upwards [hb,b.represents i,Complex.ofRealCLM.coeFn_compLpL (b.basis i)] with r hr hu hz'
    change radialComplexLift (b.basis i) r = ((b.basis i r:ℝ):ℂ) at hz'
    rw [hz',hu]
    exact hr
  have he : 0≤b.energy i := (by positivity : 0≤2+((J:ℤ):ℝ)^2).trans (b.classicalMode i).energy_floor.le
  have gen : ∀ᵐ r ∂radialMeasure,radialComplexLift g r=
      ((b.energy i-V r:ℝ):ℂ)*complexNeutralGreen (radialComplexLift g) r := by
    filter_upwards [hg,hb] with r a e
    change radialComplexLift g r=(((b.energy i-(3*angularScale J)^2/r^8)*b.u i r:ℝ):ℂ) at a
    change complexNeutralGreen (radialComplexLift g) r=(b.u i r:ℂ) at e
    rw [a,e,Complex.ofReal_mul,show (3*angularScale J)^2/r^8=V r by
      unfold V angularScale;rw [show 3*(|((J:ℤ):ℝ)|/3)=|((J:ℤ):ℝ)| by ring,sq_abs,
        div_eq_mul_inv,inv_pow]]
  rw [←eq]
  exact selection_product_limit V m p h (fun _=>by unfold h;positivity) (UV.SeamAngular.mesh_zero T) k dur g he gen


/-- Endpoint preparation by r² times the neutral vector on the last slice.
The displayed radial weight is relative to the stationary law, before
the fixed normalization of the terminal vector. -/
theorem switched_boundary_weight (J:AngularCharge) {T s:ℝ}
    (hT:0<T) (hs:s∈Ioo 0 T) (H:ℝ→ℝ) (mH:Measurable H)
    {D:ℝ} (bH:∀ r,H r∈Icc 0 D) (ch:ContinuousOn H (Ioc 0 1)) :
    let b := chargedBasis J
    ∃ (B : HilbertBasis b.index ℂ RadialL2) (v x:RadialL2),
      (∀ i,B i=radialComplexLift (b.basis i)) ∧
      (∀ᵐ r ∂radialMeasure,v r=(H r:ℂ)*neutralPreparedMode r) ∧
      (∀ᵐ r ∂radialMeasure,x r=((r^2:ℝ):ℂ)*neutralPreparedMode r) ∧
      HasSum (fun i=>(exp ((T-s)*neutralFrequency^2):ℂ)*
        (B.repr x i*⟪v,exp (-(T-s)*b.energy i) • B i⟫))
        (↑(∫ p,H (p.val s)*(p.val T)^2*exp (-(((J:ℤ):ℝ)^2*switchAction s T p))
          ∂neutralContinuousRadialLaw hT):ℂ) := by
  let f (r:ℝ) := min (r^2) 1
  have eq (r:ℝ) (hr:r∈Ioc (0:ℝ) 1) : f r=r^2 :=
    min_eq_left (pow_le_one₀ hr.1.le hr.2)
  have bound (r:ℝ) : f r∈Icc (0:ℝ) 1 :=
    ⟨le_min (sq_nonneg _) zero_le_one,min_le_right _ _⟩
  obtain ⟨B,v,x,hb,hv,hx,sm⟩ := switched_friedrichs J hT hs.1 hs.2 le_rfl H f mH
    (by unfold f;fun_prop) bH bound ch (by unfold f;fun_prop)
  refine ⟨B,v,x,hb,hv,?_,?_⟩
  · filter_upwards [hx,ae_restrict_mem measurableSet_Ioc] with r hr a
    rw [hr,eq r a]
  · suffices h : (∫ p,H (p.val s)*(p.val T)^2*exp (-(((J:ℤ):ℝ)^2*switchAction s T p))
        ∂neutralContinuousRadialLaw hT) =
        ∫ p,H (p.val s)*exp (-(((J:ℤ):ℝ)^2*switchAction s T p))*f (p.val T)
          ∂neutralContinuousRadialLaw hT by rw [h];exact sm
    apply integral_congr_ae
    filter_upwards [neutral_continuous_radial_wall hT] with p wall
    have h : T∈Icc (0:ℝ) T := ⟨hT.le,le_rfl⟩
    rw [eq _ ⟨p.property _ h,wall _ h⟩]
    ring

end UV.ClosedReturn
