import UV.NeutralTipSlabVariation
import UV.ThermalDuhamelIdentity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral

/-! The first vacuum-to-pair variation as the integral of the genuine
zero-hopping heat operator after the charged insertion. -/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory Real Set Filter
open scoped Topology ComplexInnerProductSpace
open private split_column heat_diff slope_cont from UV.NeutralTipSlabVariation

private abbrev Op (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

theorem inverseHeat_positive_energy {x T : ℝ} (hx : 0<x) (ht : 0<T) :
    inverseHeat T x = exp (-T/x) := by
  simp only [inverseHeat,expNegInvGlue,if_neg (not_le_of_gt (div_pos hx ht))]
  congr 1; field_simp

private theorem heat_slope_same {a T : ℝ} (ha : 0<a) (ht : 0<T) :
    dslope (inverseHeat T) a a = exp (-T/a)*(T/a^2) := by
  rw [dslope_same]
  have h := (((hasDerivAt_id a).inv ha.ne').const_mul (-T)).exp
  have d : HasDerivAt (inverseHeat T) (exp (-T/a)*(T/a^2)) a := by
    have hd : HasDerivAt (fun x : ℝ => exp (-T*x⁻¹)) (exp (-T/a)*(T/a^2)) a := by
      simpa [div_eq_mul_inv] using h
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ha] with x hx
    rw [inverseHeat_positive_energy hx ht,div_eq_mul_inv]
  exact d.deriv

private def insertedHeat (T a s x : ℝ) : ℝ := exp (-s/a)*inverseHeat (T-s) x

private theorem integrated_multiplier {T a x : ℝ} (ht : 0<T) (ha : 0<a) (hx : 0≤x) :
    (∫ s in Ioo (0:ℝ) T,insertedHeat T a s x) = a*x*dslope (inverseHeat T) a x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [insertedHeat,inverseHeat]
  have agree : (∫ s in Ioo (0:ℝ) T,insertedHeat T a s x)=
      ∫ s in (0:ℝ)..T, exp (-(T-s)*x⁻¹)*exp (-s*a⁻¹) := by
    rw [intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    change insertedHeat T a s x = _
    simp only [insertedHeat,inverseHeat_positive_energy hpos (sub_pos.mpr hs.2),div_eq_mul_inv]
    ring
  rw [agree]
  by_cases eqn : x=a
  · subst x
    simp_rw [←exp_add,show ∀ s : ℝ,-(T-s)*a⁻¹ + -s*a⁻¹ = -T*a⁻¹ by intro s; ring]
    rw [intervalIntegral.integral_const,heat_slope_same ha ht,sub_zero,smul_eq_mul,div_eq_mul_inv]
    field_simp
  · have h := UV.ThermalPair.Duhamel.mixed_heat_energy_integral x⁻¹ a⁻¹ T
    simp_rw [mul_assoc] at h
    rw [intervalIntegral.integral_const_mul] at h
    rw [dslope_of_ne _ eqn,slope_def_module,smul_eq_mul,inverseHeat_positive_energy hpos ht,inverseHeat_positive_energy ha ht]
    simp only [div_eq_mul_inv]
    have hn : x⁻¹-a⁻¹≠0 := sub_ne_zero.mpr (inv_injective.ne eqn)
    rw [(eq_div_iff hn).mpr ((mul_comm _ _).trans h)]
    rw [show x⁻¹-a⁻¹=(a-x)/(a*x) by field_simp,div_div_eq_mul_div]
    field_simp [sub_ne_zero.mpr eqn,sub_ne_zero.mpr (Ne.symm eqn)]
    ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem inserted_continuous (R : Op H) (T a : ℝ) : ContinuousOn (Function.uncurry (insertedHeat T a)) (Ioo 0 T ×ˢ spectrum ℝ R) := by
  change ContinuousOn (fun z : ℝ×ℝ => exp (-z.1/a)*expNegInvGlue (z.2/(T-z.1))) _
  apply ContinuousOn.mul (by fun_prop)
  apply (expNegInvGlue.contDiff (n:=1)).continuous.comp_continuousOn
  apply continuous_snd.continuousOn.div (continuous_const.sub continuous_fst).continuousOn
  exact fun x hx => (sub_pos.mpr hx.1.2).ne'

private theorem inserted_bound {T a : ℝ} (ha : 0<a) : ∀ s∈Ioo (0:ℝ) T, ∀ x : ℝ, ‖insertedHeat T a s x‖≤1 := by
  intro s hs x
  have h₁ : exp (-s/a)≤1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1.le) ha.le)
  rw [insertedHeat,norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (show 0 ≤ inverseHeat (T-s) x from expNegInvGlue.nonneg _)]
  apply mul_le_one₀ h₁ (expNegInvGlue.nonneg _) _
  unfold expNegInvGlue; split
  · norm_num
  · rename_i hp; exact exp_le_one_iff.mpr (by exact neg_nonpos.mpr (inv_nonneg.mpr (lt_of_not_ge hp).le))

private theorem integrated_operator {T a : ℝ} (ht : 0<T) (ha : 0<a) (R : Op H) (sa : IsSelfAdjoint R)
    (spec : ∀ x∈spectrum ℝ R,0≤x) :
    (∫ s in Ioo (0:ℝ) T,cfc (insertedHeat T a s) R) = a • (cfc (dslope (inverseHeat T) a) R * R) := by
  letI : SecondCountableTopologyEither ℝ C(spectrum ℝ R, ℝ) := ⟨Or.inl inferInstance⟩
  rw [←cfc_setIntegral measurableSet_Ioo (insertedHeat T a) (fun _ => (1:ℝ)) R (inserted_continuous R T a)
    ((ae_restrict_mem measurableSet_Ioo).mono (fun s hs x _ => inserted_bound ha s hs x)) (integrableOn_const (measure_Ioo_lt_top ..).ne).hasFiniteIntegral sa]
  calc
    _ = cfc (fun x => a*(dslope (inverseHeat T) a x*x)) R :=
      cfc_congr (fun x hx => (integrated_multiplier ht ha (spec x hx)).trans (by ring))
    _ = _ := by
      rw [cfc_const_mul a (fun x => dslope (inverseHeat T) a x*x) R ((slope_cont (heat_diff T) a).mul continuous_id).continuousOn,cfc_mul (dslope (inverseHeat T) a) (fun x => x) R
        (slope_cont (heat_diff T) a).continuousOn continuousOn_id,cfc_id' ℝ R sa]

/-- Unperturbed propagation of the one-hop vector after insertion at s,
including the vacuum propagation before s. The open time interval has
the same Lebesgue integral as the closed slab. -/
def oneHopTransfer (R : Op H) (T a : ℝ) : Op H :=
  ∫ s in Ioo (0:ℝ) T, exp (-s/a) • cfc (inverseHeat (T-s)) R

/-- A scalar matrix element of the transfer is the integral of its
single-time matrix elements, including on infinite-dimensional spaces. -/
theorem one_hop_transfer_pairing {T a : ℝ} (ha : 0<a) (R : Op H) (sa : IsSelfAdjoint R)
    (pair w : H) :
    ⟪pair,oneHopTransfer R T a w⟫ =
      ∫ s in Ioo (0:ℝ) T, (exp (-s/a):ℂ)*⟪pair,cfc (inverseHeat (T-s)) R w⟫ := by
  letI : SecondCountableTopologyEither ℝ C(spectrum ℝ R, ℝ) := ⟨Or.inl inferInstance⟩
  have hi := integrableOn_cfc (μ:=volume) measurableSet_Ioo (insertedHeat T a) (fun _ => (1:ℝ)) R
    (inserted_continuous R T a) ((ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs x _ => inserted_bound ha s hs x)) (integrableOn_const (measure_Ioo_lt_top ..).ne).hasFiniteIntegral sa
  have idF (s : ℝ) : cfc (insertedHeat T a s) R = exp (-s/a) • cfc (inverseHeat (T-s)) R :=
    cfc_const_mul _ _ _ (heat_diff _).continuous.continuousOn
  simp_rw [idF] at hi
  let L := (innerSL ℂ pair).comp (ContinuousLinearMap.apply ℂ H w)
  have eqn := L.integral_comp_comm hi
  change L (∫ s in Ioo (0:ℝ) T, _) = _
  rw [←eqn]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  change ⟪pair,(exp (-s/a):ℂ) • (cfc (inverseHeat (T-s)) R w)⟫=_
  rw [inner_smul_right]

private theorem transfer_eq {T a : ℝ} (ht : 0<T) (ha : 0<a) (U : Op H) (sa : IsSelfAdjoint U) :
    oneHopTransfer (U*U) T a = a • (cfc (dslope (inverseHeat T) a) (U*U) * (U*U)) := by
  let R := U*U
  have pos : ∀ x∈spectrum ℝ R,0≤x := by
    simpa only [R,sa.star_eq] using (spectrum_star_mul_self_nonneg (b:=U))
  rw [←integrated_operator ht ha R ((show IsSelfAdjoint (U*U) by change star (U*U)=_; simp only [star_mul,sa.star_eq])) pos]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  exact (cfc_const_mul (exp (-s/a)) (inverseHeat (T-s)) R (heat_diff _).continuous.continuousOn).symm

variable [Nontrivial H]

/-- The full vector first derivative of the slab. The hopping form has
energy-coordinate representative B, and w is its action on the prepared
vacuum. The form-column condition is imposed before heat propagation. -/
theorem form_slab_duhamel_column {U B : Op H} (hU : IsSelfAdjoint U) (hB : IsSelfAdjoint B)
    {T a : ℝ} (ht : 0<T) (ha : 0<a) (v w : H) (eigen : (U*U) v=a • v)
    (hop : B (U v)=a • U w) :
    HasDerivAt (fun g => cfc (inverseHeat T) (formResolvent U B g) v)
      (-(oneHopTransfer (U*U) T a w)) 0 := by
  have eqn : (U*B*U) v=a • ((U*U) w) := by
    simp only [ContinuousLinearMap.mul_apply,hop]
    exact (U.restrictScalars ℝ).map_smul _ _
  simpa only [transfer_eq ht ha U hU,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.neg_apply,map_neg,←ContinuousLinearMap.mul_apply,eqn,
    show ∀ z : H, cfc (dslope (inverseHeat T) a) (U*U) (a • z)=a • (cfc (dslope (inverseHeat T) a) (U*U) z) from
      fun z => ((cfc (dslope (inverseHeat T) a) (U*U)).restrictScalars ℝ).map_smul _ _] using
    form_slab_vacuum_variation hU hB T a v eigen

/-- Divide the vacuum-to-pair amplitude by the vacuum-to-vacuum amplitude
of the very same form sum. Orthogonality kills the denominator variation. -/
theorem normalized_slab_duhamel_column {U B : Op H} (hU : IsSelfAdjoint U) (hB : IsSelfAdjoint B)
    {T a : ℝ} (ht : 0<T) (ha : 0<a) (v pair w : H) (unit : ‖v‖=1) (orth : ⟪pair,v⟫=0)
    (eigen : (U*U) v=a • v) (hop : B (U v)=a • U w) :
    let V := fun g => cfc (inverseHeat T) (formResolvent U B g) v
    HasDerivAt (fun g => ⟪pair,V g⟫ / ⟪v,V g⟫)
      (-⟪pair,oneHopTransfer (U*U) T a w⟫ / (exp (-T/a):ℂ)) 0 := by
  intro V
  have D := form_slab_duhamel_column hU hB ht ha v w eigen hop
  have eval (z : H) := ((innerSL ℂ z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 D
  have val : V 0=inverseHeat T a • v := by
    have h := split_column (U*U) (show IsSelfAdjoint (U*U) by change star (U*U)=_; simp only [star_mul,hU.star_eq]) (heat_diff T) a v
    simpa only [V,formResolvent,zero_smul,add_zero,Ring.inverse_one,mul_one] using
      (sub_eq_zero.mp (by simpa only [eigen,sub_self,map_zero] using h))
  have val' : V 0=(exp (-T/a):ℂ) • v := by rw [val,inverseHeat_positive_energy ha ht]; rfl
  have num : ⟪pair,V 0⟫=0 := by rw [val',inner_smul_right,orth,mul_zero]
  have den : ⟪v,V 0⟫=(exp (-T/a):ℂ) := by
    rw [val',inner_smul_right,inner_self_eq_norm_sq_to_K,unit]
    simp
  have nz : (exp (-T/a):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  have q := (eval pair).div (eval v) (by change ⟪v,V 0⟫≠0; rwa [den])
  change HasDerivAt _ ((⟪pair,-(oneHopTransfer (U*U) T a w)⟫*⟪v,V 0⟫-
    ⟪pair,V 0⟫*⟪v,-(oneHopTransfer (U*U) T a w)⟫)/⟪v,V 0⟫^2) 0 at q
  rw [num,den,zero_mul,sub_zero,inner_neg_right] at q
  convert q using 1
  field_simp

/-- For a prepared final pair with energy gap 2m, the free-charge
readout is fixed by its eigenvalue and the vacuum-hop overlap. No
radial path representation is needed for this normalization check. -/
theorem free_pair_slab_mass {U B : Op H} (hU : IsSelfAdjoint U) (hB : IsSelfAdjoint B)
    {T a b m : ℝ} (ht : 0<T) (ha : 0<a) (hb : 0<b) (hm : 0<m) (gap : b⁻¹=a⁻¹+2*m)
    (v pair w : H) (unit : ‖v‖=1) (orth : ⟪pair,v⟫=0) (eigen : (U*U) v=a • v)
    (outEnergy : (U*U) pair=b • pair) (hop : B (U v)=a • U w) :
    let V := fun g => cfc (inverseHeat T) (formResolvent U B g) v
    HasDerivAt (fun g => ⟪pair,V g⟫ / ⟪v,V g⟫) (-(slabMass m T:ℂ)*⟪pair,w⟫) 0 := by
  intro V
  have sa : IsSelfAdjoint (U*U) := by change star (U*U)=_; simp only [star_mul,hU.star_eq]
  have slice (s : ℝ) (hs : s∈Ioo 0 T) :
      ⟪pair,cfc (inverseHeat (T-s)) (U*U) w⟫ = (exp (-(T-s)/b):ℂ)*⟪pair,w⟫ := by
    let C := cfc (inverseHeat (T-s)) (U*U)
    have hc : C pair=(exp (-(T-s)/b):ℂ) • pair := by
      have eqn := split_column (U*U) sa (heat_diff (T-s)) b pair
      rw [outEnergy,sub_self,map_zero,sub_eq_zero,inverseHeat_positive_energy hb (sub_pos.mpr hs.2)] at eqn
      exact eqn
    have adj := C.adjoint_inner_left w pair
    rw [←ContinuousLinearMap.star_eq_adjoint,(show IsSelfAdjoint C from IsSelfAdjoint.cfc).star_eq,hc,
      inner_smul_left] at adj
    simpa only [Complex.conj_ofReal] using adj.symm
  have transfer : ⟪pair,oneHopTransfer (U*U) T a w⟫ =
      ((exp (-T/a)*slabMass m T:ℝ):ℂ)*⟪pair,w⟫ := by
    rw [one_hop_transfer_pairing ha _ sa,←slab_weight_integral hm,intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo,←integral_const_mul,←integral_complex_ofReal,←integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    rw [slice s hs,←mul_assoc,←Complex.ofReal_mul,slabWeight,←exp_add,←exp_add]
    rw [show -s/a + -(T-s)/b = -T/a + -(2*m*(T-s)) by simp only [div_eq_mul_inv,gap]; ring]
  have D := normalized_slab_duhamel_column hU hB ht ha v pair w unit orth eigen hop
  dsimp only at D
  rw [transfer,Complex.ofReal_mul] at D
  convert D using 1
  field_simp [(Complex.ofReal_ne_zero.mpr (exp_pos (-T/a)).ne')]

end UV.SeamResummed
