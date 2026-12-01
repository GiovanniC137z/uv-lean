import UV.NeutralTipRadialModulus
import UV.NeutralTipLatticePath
import UV.NeutralTipReciprocalCell
import Mathlib.Analysis.Normed.Operator.Banach

/-! Positive bounded-potential resolvents of the closed neutral
Friedrichs form, including each physical Coulomb cap. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.NeutralTipMaxwell UV.NeutralTipPair UV.SeamResummed UV.SectorPlane
open MeasureTheory Real Set
open scoped InnerProductSpace ENNReal

private theorem multiplied_memLp (V : ℝ→ℝ) (mV : Measurable V) {C : ℝ}
    (bound : ∀ᵐ r ∂radialMeasure, ‖V r‖≤C) (f : RealRadialL2) :
    MemLp (fun r => V r*f r) 2 radialMeasure :=
  (Lp.memLp f).mul' (memLp_top_of_bound mV.aestronglyMeasurable C bound)

private def radialMultLinear (V : ℝ→ℝ) (mV : Measurable V) {C : ℝ}
    (cap : ∀ᵐ r ∂radialMeasure,‖V r‖≤C) : RealRadialL2→ₗ[ℝ]RealRadialL2 where
  toFun f := (multiplied_memLp V mV cap f).toLp _
  map_add' a b := by
    apply Lp.ext
    filter_upwards [(multiplied_memLp V mV cap (a+b)).coeFn_toLp,Lp.coeFn_add a b,
      Lp.coeFn_add ((multiplied_memLp V mV cap a).toLp _) ((multiplied_memLp V mV cap b).toLp _),
      (multiplied_memLp V mV cap a).coeFn_toLp,(multiplied_memLp V mV cap b).coeFn_toLp] with r h1 h2 h3 h4 h5
    rw [h1,h2,h3,Pi.add_apply,Pi.add_apply,h4,h5,mul_add]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [(multiplied_memLp V mV cap (c • a)).coeFn_toLp,Lp.coeFn_smul c a,
      Lp.coeFn_smul c ((multiplied_memLp V mV cap a).toLp _),
      (multiplied_memLp V mV cap a).coeFn_toLp] with r h1 h2 h3 h4
    rw [RingHom.id_apply,h1,h2,h3,Pi.smul_apply,Pi.smul_apply,h4,smul_eq_mul,smul_eq_mul]
    ring

private def radialMultiplier (V : ℝ→ℝ) (mV : Measurable V) {C : ℝ}
    (cap : ∀ᵐ r ∂radialMeasure,‖V r‖≤C) : RealRadialL2→L[ℝ]RealRadialL2 :=
  (radialMultLinear V mV cap).mkContinuous C (fun f => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(multiplied_memLp V mV cap f).coeFn_toLp,cap] with r h1 h2
    rw [show radialMultLinear V mV cap f r=V r*f r from h1,norm_mul]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

private theorem radial_multiplier_pair (V : ℝ→ℝ) (mV : Measurable V) {C : ℝ}
    (cap : ∀ᵐ r ∂radialMeasure,‖V r‖≤C) (x y : RealRadialL2) :
    ⟪radialMultiplier V mV cap x,y⟫_ℝ=∫ r,V r*x r*y r ∂radialMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(multiplied_memLp V mV cap x).coeFn_toLp] with r h
  rw [show radialMultiplier V mV cap x r=V r*x r from h,RCLike.inner_apply,conj_trivial]
  ring

private theorem coercive_symmetric_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : E→L[ℝ]E) (symm : A.toLinearMap.IsSymmetric) (bd : ∀ x : E,‖x‖≤‖A x‖) :
    IsUnit A := by
  have anti : AntilipschitzWith 1 A := AntilipschitzWith.of_le_mul_dist (fun x y => by
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul,map_sub] using bd (x-y))
  let R := LinearMap.range A.toLinearMap
  have cls : IsClosed (R : Set E) := anti.isClosed_range A.uniformContinuous
  haveI : CompleteSpace R := cls.completeSpace_coe
  have hp : Rᗮ=⊥ := by
    apply le_antisymm _ bot_le
    intro w hw
    change w=0
    have az : A w=0 := by
      apply ext_inner_left ℝ
      intro y
      rw [inner_zero_right,←show ⟪A y,w⟫_ℝ=⟪y,A w⟫_ℝ from symm y w]
      exact (Submodule.mem_orthogonal R w).mp hw _ (LinearMap.mem_range_self _ y)
    exact anti.injective (az.trans A.map_zero.symm)
  have top : R=⊤ := Submodule.orthogonal_eq_bot_iff.mp hp
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨anti.injective,LinearMap.range_eq_top.mp top⟩

/-- The bounded nonnegative potential has a unique variational solution
on the actual closed neutral form. Nonnegative forcing gives a
nonnegative wave in the radial position representation. -/
theorem neutral_bounded_potential_resolvent (V : ℝ→ℝ) (mV : Measurable V) {C : ℝ}
    (cap : ∀ᵐ r ∂radialMeasure,‖V r‖≤C) (nonneg : 0≤ᵐ[radialMeasure] V)
    (f : RealRadialL2) (hf : 0≤ᵐ[radialMeasure] (f:ℝ→ℝ)) :
    ∃! w : RealRadialL2,
      (∀ z : RealRadialL2, ⟪w,z⟫_ℝ+(∫ r,V r*neutralVolterra w r*neutralVolterra z r ∂radialMeasure) =
        ⟪f,neutralVolterra z⟫_ℝ) ∧ 0≤ᵐ[radialMeasure] (neutralVolterra w:ℝ→ℝ) := by
  let U := neutralVolterra
  let M := radialMultiplier V mV cap
  let B : RealRadialL2→L[ℝ]RealRadialL2 := 1+U.adjoint ∘L M ∘L U
  have pair (w z : RealRadialL2) :
      ⟪B w,z⟫_ℝ=⟪w,z⟫_ℝ+(∫ r,V r*U w r*U z r ∂radialMeasure) := by
    change ⟪w+U.adjoint (M (U w)),z⟫_ℝ=_
    rw [inner_add_left,U.adjoint_inner_left,radial_multiplier_pair]
  have symm : B.toLinearMap.IsSymmetric := by
    intro w z
    change ⟪B w,z⟫_ℝ=⟪w,B z⟫_ℝ
    rw [show ⟪w,B z⟫_ℝ=⟪B z,w⟫_ℝ from real_inner_comm (B z) w,pair,pair,real_inner_comm w z]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun r => by ring
  have lower (w : RealRadialL2) : ‖w‖≤‖B w‖ := by
    by_cases h : w=0
    · simp [h]
    have nn : 0≤∫ r,V r*U w r*U w r ∂radialMeasure := by
      apply integral_nonneg_of_ae
      filter_upwards [nonneg] with r hr
      change 0≤V r*U w r*U w r
      rw [mul_assoc,←pow_two]
      exact mul_nonneg hr (sq_nonneg _)
    have eq := pair w w
    rw [real_inner_self_eq_norm_sq] at eq
    have cs := norm_inner_le_norm (𝕜:=ℝ) (B w) w
    have bound : ‖w‖^2≤‖B w‖*‖w‖ := (le_add_of_nonneg_right nn).trans (eq.symm.trans_le
      ((le_abs_self _).trans cs))
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using bound) (norm_pos_iff.mpr h)
  have unit := coercive_symmetric_unit B symm lower
  let w := Ring.inverse B (U.adjoint f)
  have base : B w=U.adjoint f := by
    change (B*Ring.inverse B) (U.adjoint f)=_
    rw [Ring.mul_inverse_cancel B unit,ContinuousLinearMap.one_apply]
  have weak (z : RealRadialL2) :
      ⟪w,z⟫_ℝ + (∫ r,V r*U w r*U z r ∂radialMeasure)=⟪f,U z⟫_ℝ := by
    rw [←pair,base,U.adjoint_inner_left]
  refine ⟨w,⟨weak,neutral_weak_resolvent_nonnegative w f V nonneg hf weak⟩,?_⟩
  intro v hv
  have eq : B v=U.adjoint f := by
    apply ext_inner_right ℝ
    intro z
    rw [pair,U.adjoint_inner_left]
    exact hv.1 z
  have inj := (ContinuousLinearMap.isUnit_iff_bijective.mp unit).1
  exact inj (eq.trans base.symm)

/-- The variational resolvent for every positive cap of the actual
post-hop Gauss potential, with a nonnegative energy shift. -/
theorem neutral_cell_capped_coulomb_resolvent (b : CellBasis) (z : Spatial) {N shift : ℝ}
    (hN : 0≤N) (hshift : 0≤shift) (e : ℝ)
    (f : RealRadialL2) (hf : 0≤ᵐ[radialMeasure] (f:ℝ→ℝ)) :
    let V := fun r => shift+e^2*min (latticeCoulomb (reciprocalCell b) (boxVolume b) r z) N
    ∃! w : RealRadialL2,
      (∀ a : RealRadialL2, ⟪w,a⟫_ℝ+(∫ r,V r*neutralVolterra w r*neutralVolterra a r ∂radialMeasure) =
        ⟪f,neutralVolterra a⟫_ℝ) ∧ 0≤ᵐ[radialMeasure] (neutralVolterra w:ℝ→ℝ) := by
  intro V
  have meas : Measurable V := by
    have mc := (measurable_lattice_gauss_cost (reciprocalCell b) (boxVolume b)).comp
      (measurable_id.prodMk (measurable_const (a:=z)))
    exact measurable_const.add (measurable_const.mul (mc.min measurable_const))
  obtain ⟨_,_,bd⟩ := lattice_coulomb_bound (reciprocalCell b) (box_volume_pos b)
  have nn : 0≤ᵐ[radialMeasure] V := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
    exact add_nonneg hshift (mul_nonneg (sq_nonneg e) (le_min (bd hr.1 z).2.1 hN))
  have cap : ∀ᵐ r ∂radialMeasure,‖V r‖≤shift+e^2*N := by
    filter_upwards [nn] with r hr
    rw [Real.norm_of_nonneg hr]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (min_le_right ..) (sq_nonneg e)) shift
  exact neutral_bounded_potential_resolvent V meas cap nn f hf

end UV.OpticalPairVolume
