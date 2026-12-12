import UV.NeutralFinishSlab
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The Gaussian square-root lifting gives a square integrable
representative of both the pair test and the endpoint column. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge UV.OpticalCurrentCone
open MeasureTheory Real Set Filter TopologicalSpace
open scoped ComplexInnerProductSpace ENNReal Topology Classical
open private UV.NeutralTipCharge.density UV.NeutralTipCharge.heatMass
  UV.NeutralTipCharge.heatMass_pos from UV.NeutralTipChargeTail
open private UV.NeutralTipPair.heat_mass_dilation from UV.NeutralTipGroundHop
open private UV.NeutralTipPair.heat_mass UV.NeutralTipPair.heat_nonneg from UV.NeutralTipPairEndpoint
private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

private theorem radial_basis_countable {I : Type} (d : HilbertBasis I ℂ RadialL2) : Countable I := by
  classical
  letI : Fact ((2:ℝ≥0∞)≠∞) := ⟨by norm_num⟩
  letI : SecondCountableTopology RadialL2 := inferInstanceAs (SecondCountableTopology (Lp ℂ 2 radialMeasure))
  let B := fun i => Metric.ball (d i) (1/2)
  have h : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hnorm := norm_sub_sq (𝕜 := ℂ) (d i) (d j)
    rw [d.orthonormal.norm_eq_one i,d.orthonormal.norm_eq_one j,d.orthonormal.2 hij] at hnorm
    rw [dist_eq_norm]
    norm_num at hnorm
    nlinarith [norm_nonneg (d i-d j)]
  exact h.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.mpr (by norm_num))


private theorem endpoint_strongly_measurable (b : CellBasis) {κ : ℝ} (hk : 0<κ) (e : ℝ) :
    AEStronglyMeasurable (neutralEndpointColumn b κ e) volume := by
  have zero : ∀ᵐ z : Spatial ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,Set.setOf_eq_eq_singleton] using (measure_singleton (μ:=volume) (0:Spatial))
  have weak (v : RadialL2) :
      AEStronglyMeasurable (fun z => ⟪v,neutralEndpointColumn b κ e z⟫) volume := by
    let g := fun x : Spatial × ℝ => ⟪v x.2,(neutralEndpointWeight b κ e x.1 x.2:ℂ)*neutralPreparedMode x.2⟫
    have m : StronglyMeasurable g := ((Lp.stronglyMeasurable v).comp_measurable measurable_snd).inner
      (((Complex.measurable_ofReal.comp ((neutral_endpoint_measurable b hk e).comp measurable_swap)).stronglyMeasurable).mul
        ((Lp.stronglyMeasurable neutralPreparedMode).comp_measurable measurable_snd))
    apply (m.integral_prod_right' (ν:=radialMeasure)).aestronglyMeasurable.congr
    filter_upwards [zero] with z hz
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [neutral_endpoint_column_ae b hk e hz] with r hr
    simp only [g,hr]
  obtain ⟨w,d,_⟩ := exists_hilbertBasis ℂ RadialL2
  letI := radial_basis_countable d
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset w))
    (f:=fun s z => ∑ i∈s,⟪d i,neutralEndpointColumn b κ e z⟫ • d i)
  · exact fun s => Finset.aestronglyMeasurable_fun_sum s fun i _ =>
      (weak (d i)).smul aestronglyMeasurable_const
  exact .of_forall fun z => by
    simpa only [HasSum,HilbertBasis.repr_apply_apply] using (d.hasSum_repr (neutralEndpointColumn b κ e z))

private theorem gaussian_domination {κ : ℝ} (hk : 0<κ) {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) (z : Spatial) :
    r^2*heatDensity (κ*r) z ≤ heatDensity κ z := by
  let a := sqrt r
  have ha : 0<a := sqrt_pos.mpr hr.1
  have a2 : a^2=r := sq_sqrt hr.1.le
  have ht := mul_pos hk hr.1
  have dom (z : Spatial) : heatDensity (κ*r) z≤(a^3)⁻¹*heatDensity κ z := by
    have smaller : UV.NeutralTipCharge.density (κ*r) z ≤ UV.NeutralTipCharge.density κ z := by
      apply exp_le_exp.mpr (neg_le_neg _)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left hr.2 hk.le])
    unfold heatDensity
    rw [UV.NeutralTipPair.heat_mass_dilation hk hr.1]
    change _/(a^3*_)≤_
    calc
      _ ≤ UV.NeutralTipCharge.density κ z/(a^3*UV.NeutralTipCharge.heatMass κ) :=
        div_le_div_of_nonneg_right smaller (mul_nonneg (pow_nonneg ha.le _) (UV.NeutralTipCharge.heatMass_pos hk).le)
      _ = _ := by ring

  refine (mul_le_mul_of_nonneg_left (dom z) (sq_nonneg _)).trans ?_
  rw [←mul_assoc,←a2,show (a^2)^2*(a^3)⁻¹=a by field_simp]
  exact mul_le_of_le_one_left (UV.NeutralTipPair.heat_nonneg hk z) (sqrt_le_one.mpr hr.2)

private theorem endpoint_envelope_bound (b : CellBasis) {κ : ℝ} (hk : 0<κ) (e : ℝ) :
    ∃ D : ℝ, 0≤D ∧ ∀ z : Spatial,z≠0 →
      ‖neutralEndpointColumn b κ e z‖≤D * heatDensity κ z := by
  obtain ⟨_,_,_,⟨D,hD,capD⟩,_⟩ := neutral_density_data
  refine ⟨sqrt D,sqrt_nonneg _,fun z hz => ?_⟩
  let w := neutralEndpointColumn b κ e z
  have nn := UV.NeutralTipPair.heat_nonneg hk z
  have bd : ∀ᵐ r ∂radialMeasure, ‖w r‖≤sqrt D * heatDensity κ z := by
    filter_upwards [neutral_endpoint_column_ae b hk e hz,neutral_prepared_mode_coe,
      ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hw hp hr
    have prof : |neutralProfile r|≤sqrt D := by
      have q := capD r hr.1
      simp only [neutralChargeDensity,physicalTipDensity,indicator_of_mem hr,Complex.norm_real,
        Real.norm_eq_abs,sq_abs] at q
      rw [abs_of_nonneg (sq_nonneg (neutralProfile r))] at q
      exact (le_sqrt (abs_nonneg _) hD).mpr ((sq_abs _).trans_le q)
    have pos := UV.NeutralTipPair.heat_nonneg (mul_pos hk hr.1) z
    have ex := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg e) (neutral_wilson_cost_nonneg b z r)))
    unfold w
    rw [hw,hp,neutralEndpointWeight,if_pos hr,norm_mul,Complex.norm_real,Complex.norm_real,norm_mul (r^2) (neutralProfile r),
      Real.norm_of_nonneg (mul_nonneg pos (exp_pos _).le),Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
    rw [←mul_assoc,mul_comm _ |neutralProfile r|]
    refine mul_le_mul prof ?_ (by positivity) (sqrt_nonneg _)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right pos ex) (sq_nonneg _)).trans (gaussian_domination hk hr z)
  have sq : ‖w‖^2≤(sqrt D*heatDensity κ z)^2 := by
    rw [radial_l2_norm_sq_integral]
    have i := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
    have le := integral_mono_ae i (integrable_const ((sqrt D*heatDensity κ z)^2))
      (bd.mono fun r h => pow_le_pow_left₀ (norm_nonneg _) h 2)
    simpa [integral_const,measureReal_def,radialMeasure] using le
  exact le_of_sq_le_sq sq (by positivity)

/-- The lifting may be chosen independently of charge and lattice shape.
No hypothesis on square integrability of the lifted test and source
is required. The lift factors cancel in the integrated pairing. -/
theorem neutral_gaussian_lifting (b : CellBasis) {κ : ℝ} (hk : 0<κ) :
    let L := fun z : Spatial => sqrt (heatDensity κ z)
    (∀ z,0<L z) ∧ MemLp L 2 volume ∧
    MemLp (fun z => L z • neutralPreparedMode) 2 volume ∧
    ∀ e : ℝ, MemLp (fun z => (L z)⁻¹ • neutralEndpointColumn b κ e z) 2 volume := by
  intro L
  have pos (z : Spatial) : 0<L z :=
    sqrt_pos.mpr (div_pos (exp_pos _) (UV.NeutralTipCharge.heatMass_pos hk))
  have m : Measurable L := by unfold L heatDensity UV.NeutralTipCharge.density;fun_prop
  have ml : MemLp L 2 volume := by
    apply (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr
    have eq : (fun z => L z^2) = heatDensity κ := funext fun z => sq_sqrt (UV.NeutralTipPair.heat_nonneg hk z)
    rw [eq]
    exact (UV.NeutralTipPair.heat_mass hk).1
  refine ⟨pos,ml,?_,fun e => ?_⟩
  · apply ml.mono' (m.aestronglyMeasurable.smul aestronglyMeasurable_const)
    exact .of_forall fun z => by rw [norm_smul,neutral_prepared_mode_unit,mul_one,Real.norm_of_nonneg (pos z).le]
  obtain ⟨D,hD,bd⟩ := endpoint_envelope_bound b hk e
  have zero : ∀ᵐ z : Spatial ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not,Set.setOf_eq_eq_singleton] using (measure_singleton (μ:=volume) (0:Spatial))
  apply (ml.const_mul D).mono' (m.inv.aestronglyMeasurable.smul (endpoint_strongly_measurable b hk e))
  filter_upwards [zero] with z hz
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pos z)).le]
  apply (inv_mul_le_iff₀ (pos z)).mpr
  refine (bd z hz).trans (le_of_eq ?_)
  rw [mul_left_comm,←sq,show L z^2=heatDensity κ z from sq_sqrt (UV.NeutralTipPair.heat_nonneg hk z)]

/-- For the Gaussian lift the weak vacuum-to-pair column exists as
a vector for every bounded projection. The equality is absolutely
integrable and remains valid when restricting to any invariant
zero-photon pair subspace. -/
theorem neutral_gaussian_creation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] Lp RadialL2 2 (volume : Measure Spatial))
    (b : CellBasis) {κ : ℝ} (hk : 0<κ) (e : ℝ) :
    ∃ w : H, ∀ v : H,
      Integrable (fun z => ⟪(sqrt (heatDensity κ z))⁻¹ • P v z,neutralEndpointColumn b κ e z⟫) ∧
      ⟪v,w⟫ = ∫ z,⟪(sqrt (heatDensity κ z))⁻¹ • P v z,neutralEndpointColumn b κ e z⟫ := by
  let F := fun z => (sqrt (heatDensity κ z))⁻¹ • neutralEndpointColumn b κ e z
  have h : MemLp F 2 volume := (neutral_gaussian_lifting b hk).2.2.2 e
  let x := h.toLp F
  refine ⟨P.adjoint x,fun v => ?_⟩
  have eq : (fun z => ⟪P v z,x z⟫) =ᵐ[volume]
      fun z => ⟪(sqrt (heatDensity κ z))⁻¹ • P v z,neutralEndpointColumn b κ e z⟫ := by
    filter_upwards [h.coeFn_toLp] with z hz
    rw [show x z=F z from hz]
    unfold F
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),
      inner_smul_left,inner_smul_right]
    exact congrArg (· * ⟪P v z,neutralEndpointColumn b κ e z⟫) (Complex.conj_ofReal _).symm
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) (P v) x).congr eq,?_⟩
  rw [P.adjoint_inner_right,L2.inner_def]
  exact integral_congr_ae eq

end UV.OpticalPairVolume
