import UV.NeutralTipPositiveHeat

/-! The full post-hop Coulomb form on the closed quartic radial energy
space. The cap estimates are uniform in the lifted separation. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Topology

open private UV.OpticalPairVolume.boundedRow UV.OpticalPairVolume.row_read
  UV.OpticalPairVolume.bounded_row_coe UV.OpticalPairVolume.gram_kernel from UV.NeutralTipRadialInverse
open private UV.OpticalPairVolume.extension_real_apply from UV.NeutralTipComplexTransfer
open private UV.OpticalPairVolume.outerSol from UV.NeutralTipGreen

private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

private theorem neutral_volterra_tip_bound (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure, ‖neutralVolterra f r‖≤sqrt r*‖f‖ := by
  let cap := fun r t => (neutral_primitive_bounds r t).2
  let K := fun r => UV.OpticalPairVolume.boundedRow (fun p => neutralPrimitive p.1 p.2) neutral_primitive_measurable cap r
  filter_upwards [neutral_volterra_apply f,ae_restrict_mem (μ:=volume)
    (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r h hr
  have sq : ‖K r‖^2=neutralGreen r r := by
    rw [←real_inner_self_eq_norm_sq,UV.OpticalPairVolume.row_read,←UV.OpticalPairVolume.gram_kernel hr hr]
    apply integral_congr_ae
    filter_upwards [UV.OpticalPairVolume.bounded_row_coe _ neutral_primitive_measurable cap r] with t ht
    rw [show K r t=neutralPrimitive r t from ht]
  have g : neutralGreen r r≤r := by
    unfold neutralGreen UV.OpticalPairVolume.outerSol
    rw [min_self,max_self]
    have e : r^2*(r⁻¹-r^2)/3=(r-r^4)/3 := by field_simp [hr.1.ne']
    rw [←mul_div_assoc,e]
    nlinarith only [hr.1, pow_nonneg hr.1.le 4]
  have n : ‖K r‖≤sqrt r := by
    rw [←Real.sqrt_sq (norm_nonneg (K r))]
    exact Real.sqrt_le_sqrt (sq.symm ▸ g)
  rw [h,←UV.OpticalPairVolume.row_read _ neutral_primitive_measurable cap]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right n (norm_nonneg _))

def complexNeutralVolterra : RadialL2→L[ℂ]RadialL2 :=
  neutralComplexExtension neutralVolterra

private theorem radial_real_norm (f : RadialL2) : ‖radialRealPart f‖≤‖f‖ := by
  rw [←one_mul ‖f‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Complex.reCLM.coeFn_compLpL f] with r h
  change radialRealPart f r=(f r).re at h
  rw [h,one_mul]
  exact Complex.abs_re_le_norm _

private theorem radial_imag_norm (f : RadialL2) : ‖radialImagPart f‖≤‖f‖ := by
  rw [←one_mul ‖f‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Complex.imCLM.coeFn_compLpL f] with r h
  change radialImagPart f r=(f r).im at h
  rw [h,one_mul]
  exact Complex.abs_im_le_norm _

/-- The reconstructed half-density is O(sqrt r) uniformly on the unit
ball of the closed radial energy coordinate. -/
theorem complex_neutral_volterra_tip_bound (f : RadialL2) :
    ∀ᵐ r ∂radialMeasure, ‖complexNeutralVolterra f r‖≤2*sqrt r*‖f‖ := by
  let u := neutralVolterra (radialRealPart f)
  let v := neutralVolterra (radialImagPart f)
  let U := radialComplexLift u
  let V := radialComplexLift v
  have eq : complexNeutralVolterra f=U+Complex.I • V := UV.OpticalPairVolume.extension_real_apply neutralVolterra f
  filter_upwards [Lp.coeFn_add U (Complex.I • V),Lp.coeFn_smul Complex.I V,
    Complex.ofRealCLM.coeFn_compLpL u,Complex.ofRealCLM.coeFn_compLpL v,
    neutral_volterra_tip_bound (radialRealPart f),neutral_volterra_tip_bound (radialImagPart f)] with r h hs hu hv h1 h2
  change U r=(u r:ℂ) at hu
  change V r=(v r:ℂ) at hv
  rw [eq,h,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,hu,hv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real]
  calc
    _ ≤ sqrt r*‖radialRealPart f‖+sqrt r*‖radialImagPart f‖ := add_le_add h1 h2
    _ ≤ sqrt r*‖f‖+sqrt r*‖f‖ := add_le_add
      (mul_le_mul_of_nonneg_left (radial_real_norm f) (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (radial_imag_norm f) (sqrt_nonneg _))
    _ = _ := by ring

private abbrev Op := RadialL2→L[ℂ]RadialL2

private def energyProduct (V : ℝ→ℝ) (x y : RadialL2) (r : ℝ) : ℂ :=
  (V r:ℂ)*conj (complexNeutralVolterra x r)*complexNeutralVolterra y r

private theorem energy_product_measurable {V : ℝ→ℝ} (mV : Measurable V) (x y : RadialL2) :
    Measurable (energyProduct V x y) :=
  ((Complex.measurable_ofReal.comp mV).mul
    (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable (complexNeutralVolterra x)).measurable)).mul
    (Lp.stronglyMeasurable (complexNeutralVolterra y)).measurable

private theorem energy_product_bound {V : ℝ→ℝ} {C : ℝ}
    (bd : ∀ᵐ r ∂radialMeasure,0≤V r ∧ V r≤C*r⁻¹) (x y : RadialL2) :
    ∀ᵐ r ∂radialMeasure,‖energyProduct V x y r‖≤(4*C)*‖x‖*‖y‖ := by
  filter_upwards [bd,complex_neutral_volterra_tip_bound x,complex_neutral_volterra_tip_bound y,
    ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r h hx hy hr
  unfold energyProduct
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg h.1]
  calc
    _ ≤ (C*r⁻¹)*(2*sqrt r*‖x‖)*(2*sqrt r*‖y‖) := by
      have hp := h.1.trans h.2
      gcongr
      exact h.2
    _ = _ := by
      have eq : r⁻¹*(sqrt r*sqrt r)=1 := by rw [mul_self_sqrt hr.1.le,inv_mul_cancel₀ hr.1.ne']
      calc
        _ = ((4*C)*‖x‖*‖y‖)*(r⁻¹*(sqrt r*sqrt r)) := by ring
        _ = _ := by rw [eq,mul_one]

private theorem energy_product_integrable {V : ℝ→ℝ} (mV : Measurable V) {C : ℝ}
    (bd : ∀ᵐ r ∂radialMeasure,0≤V r ∧ V r≤C*r⁻¹) (x y : RadialL2) :
    Integrable (energyProduct V x y) radialMeasure :=
  Integrable.of_bound (energy_product_measurable mV x y).aestronglyMeasurable _ (energy_product_bound bd x y)

private theorem radial_const_integral (c : ℝ) : (∫ _ : ℝ,c ∂radialMeasure)=c := by
  rw [integral_const]
  simp [radialMeasure,measureReal_def]

private def energyFunctional {V : ℝ→ℝ} (mV : Measurable V) {C : ℝ}
    (bd : ∀ᵐ r ∂radialMeasure,0≤V r ∧ V r≤C*r⁻¹) (x : RadialL2) :
    RadialL2→L[ℂ]ℂ := by
  let L : RadialL2→ₗ[ℂ]ℂ :=
    { toFun := fun y => ∫ r,energyProduct V x y r ∂radialMeasure
      map_add' := fun y z => by
        rw [←integral_add (energy_product_integrable mV bd x y) (energy_product_integrable mV bd x z)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add (complexNeutralVolterra y) (complexNeutralVolterra z)] with r hr
        have e : complexNeutralVolterra (y+z) r=complexNeutralVolterra y r+complexNeutralVolterra z r := by rw [map_add]; exact hr
        simp only [energyProduct,e,mul_add]
      map_smul' := fun c y => by
        rw [RingHom.id_apply,←integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c (complexNeutralVolterra y)] with r hr
        have e : complexNeutralVolterra (c • y) r=c*complexNeutralVolterra y r := by rw [map_smul]; exact hr
        simp only [energyProduct,e,smul_eq_mul]
        ring }
  exact L.mkContinuous (4*C*‖x‖) (fun y => by
    change ‖∫ r,energyProduct V x y r ∂radialMeasure‖≤_
    exact (norm_integral_le_of_norm_le (integrable_const _) (energy_product_bound bd x y)).trans_eq (radial_const_integral _))

private def energyVector {V : ℝ→ℝ} (mV : Measurable V) {C : ℝ}
    (bd : ∀ᵐ r ∂radialMeasure,0≤V r ∧ V r≤C*r⁻¹) (x : RadialL2) : RadialL2 :=
  (InnerProductSpace.toDual ℂ RadialL2).symm (energyFunctional mV bd x)

private theorem energy_vector_pair {V : ℝ→ℝ} (mV : Measurable V) {C : ℝ}
    (bd : ∀ᵐ r ∂radialMeasure,0≤V r ∧ V r≤C*r⁻¹) (x y : RadialL2) :
    ⟪energyVector mV bd x,y⟫=∫ r,energyProduct V x y r ∂radialMeasure := by
  rw [←InnerProductSpace.toDual_apply,energyVector,LinearIsometryEquiv.apply_symm_apply]
  rfl

private def radialPotentialForm {V : ℝ→ℝ} (mV : Measurable V) {C : ℝ} (hC : 0≤C)
    (bd : ∀ᵐ r ∂radialMeasure,0≤V r ∧ V r≤C*r⁻¹) : Op := by
  let L : RadialL2→ₗ[ℂ]RadialL2 :=
    { toFun := energyVector mV bd
      map_add' := fun x y => by
        apply ext_inner_right ℂ
        intro z
        rw [inner_add_left,energy_vector_pair,energy_vector_pair,energy_vector_pair,
          ←integral_add (energy_product_integrable mV bd x z) (energy_product_integrable mV bd y z)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add (complexNeutralVolterra x) (complexNeutralVolterra y)] with r hr
        simp only [energyProduct,hr,Pi.add_apply,map_add,mul_add,add_mul]
      map_smul' := fun c x => by
        apply ext_inner_right ℂ
        intro y
        rw [RingHom.id_apply,inner_smul_left,energy_vector_pair,energy_vector_pair,←integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c (complexNeutralVolterra x)] with r hr
        have e : complexNeutralVolterra (c • x) r=c*complexNeutralVolterra x r := by rw [map_smul]; exact hr
        simp only [energyProduct,e,map_mul]
        ring }
  exact L.mkContinuous (4*C) (fun x => by
    change ‖energyVector mV bd x‖≤_
    rw [energyVector,LinearIsometryEquiv.norm_map]
    exact (energyFunctional mV bd x).opNorm_le_bound (by positivity) fun y =>
      (norm_integral_le_of_norm_le (integrable_const _) (energy_product_bound bd x y)).trans_eq (radial_const_integral _))

private theorem radial_potential_form_pair {V : ℝ→ℝ} (mV : Measurable V) {C : ℝ} (hC : 0≤C)
    (bd : ∀ᵐ r ∂radialMeasure,0≤V r ∧ V r≤C*r⁻¹) (x y : RadialL2) :
    ⟪radialPotentialForm mV hC bd x,y⟫=∫ r,energyProduct V x y r ∂radialMeasure :=
  energy_vector_pair mV bd x y

open scoped ComplexOrder in
private theorem radial_potential_form_positive {V : ℝ→ℝ} (mV : Measurable V) {C : ℝ} (hC : 0≤C)
    (bd : ∀ᵐ r ∂radialMeasure,0≤V r ∧ V r≤C*r⁻¹) : (radialPotentialForm mV hC bd).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff _).2
  constructor
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    change ⟪radialPotentialForm mV hC bd x,y⟫=⟪x,radialPotentialForm mV hC bd y⟫
    rw [←inner_conj_symm x (radialPotentialForm mV hC bd y),radial_potential_form_pair,
      radial_potential_form_pair,←integral_conj]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      simp only [energyProduct,map_mul,Complex.conj_ofReal,Complex.conj_conj]
      ring
  · intro x
    rw [radial_potential_form_pair]
    have eq : (∫ r,energyProduct V x x r ∂radialMeasure)=
        Complex.ofReal (∫ r,V r*‖complexNeutralVolterra x r‖^2 ∂radialMeasure) := by
      rw [←integral_complex_ofReal]
      apply integral_congr_ae
      exact ae_of_all _ fun r => by
        dsimp only
        rw [Complex.ofReal_mul,Complex.sq_norm,←Complex.mul_conj,energyProduct,mul_assoc,mul_comm (conj (complexNeutralVolterra x r))]
    rw [eq,Complex.zero_le_real]
    exact integral_nonneg_of_ae (bd.mono fun r h => mul_nonneg h.1 (sq_nonneg _))

private theorem radial_potential_cap_envelope {V : ℝ→ℝ} {C N : ℝ} (hN : 0≤N)
    (bd : ∀ᵐ r ∂radialMeasure,0≤V r ∧ V r≤C*r⁻¹) :
    ∀ᵐ r ∂radialMeasure,0≤min (V r) N ∧ min (V r) N≤C*r⁻¹ :=
  bd.mono fun _ hr => ⟨le_min hr.1 hN,(min_le_left ..).trans hr.2⟩

private theorem radial_potential_cap_norm {V : ℝ→ℝ} (mV : Measurable V) {C N : ℝ} (hC : 0≤C)
    (bd : ∀ᵐ r ∂radialMeasure,0≤V r ∧ V r≤C*r⁻¹) (hN : 0<N) :
    ‖radialPotentialForm mV hC bd -
      radialPotentialForm (mV.min (measurable_const (a:=N))) hC (radial_potential_cap_envelope hN.le bd)‖≤4*C^2/N := by
  let W := fun r => min (V r) N
  let d := fun r => V r-W r
  let mW := mV.min (measurable_const (a:=N))
  let wd := radial_potential_cap_envelope hN.le bd
  let bd' : ∀ᵐ r ∂radialMeasure,0≤d r ∧ d r≤C*r⁻¹ :=
    bd.mono fun r hr => ⟨sub_nonneg.mpr (min_le_left ..),
      (sub_le_self _ (le_min hr.1 hN.le)).trans hr.2⟩
  let A := radialPotentialForm mV hC bd-radialPotentialForm mW hC wd
  change ‖A‖≤4*C^2/N
  apply A.opNorm_le_bound (by positivity)
  intro x
  rw [←innerSL_apply_norm ℂ (A x)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  change ‖⟪A x,y⟫‖≤_
  have eq : ⟪A x,y⟫=∫ r,energyProduct d x y r ∂radialMeasure := by
    change ⟪radialPotentialForm mV hC bd x-radialPotentialForm mW hC wd x,y⟫=_
    rw [inner_sub_left,radial_potential_form_pair,radial_potential_form_pair,
      ←integral_sub (energy_product_integrable mV bd x y) (energy_product_integrable mW wd x y)]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by simp only [energyProduct,d,Complex.ofReal_sub]; ring
  let k := (4*C)*‖x‖*‖y‖
  let S := Ioc (0:ℝ) (C/N)
  have mS : MeasurableSet S := measurableSet_Ioc
  have dom : ∀ᵐ r ∂radialMeasure,‖energyProduct d x y r‖≤S.indicator (fun _ => k) r := by
    filter_upwards [energy_product_bound bd' x y,bd,ae_restrict_mem (μ:=volume)
      (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hn hb hr
    by_cases e : r∈S
    · simpa only [indicator_of_mem e] using hn
    · have rbig : C/N<r := lt_of_not_ge fun h => e ⟨hr.1,h⟩
      have v : V r≤N := hb.2.trans ((mul_inv_le_iff₀ hr.1).2 (by simpa only [mul_comm N r] using (div_le_iff₀ hN).1 rbig.le))
      rw [indicator_of_notMem e]
      simp [energyProduct,d,W,min_eq_left v]
  have mass : radialMeasure.real S≤C/N := by
    rw [measureReal_def,radialMeasure,Measure.restrict_apply mS]
    change (volume (S∩Ioc (0:ℝ) 1)).toReal≤C/N
    have v : volume S=ENNReal.ofReal (C/N) := by simp [S,Real.volume_Ioc]
    have hle : volume (S∩Ioc (0:ℝ) 1)≤volume S := measure_mono inter_subset_left
    have le := ENNReal.toReal_mono (v ▸ ENNReal.ofReal_ne_top) hle
    rw [v,ENNReal.toReal_ofReal (by positivity)] at le
    exact le
  rw [eq]
  calc
    _ ≤ ∫ r,S.indicator (fun _ => k) r ∂radialMeasure :=
      norm_integral_le_of_norm_le ((integrable_const _).indicator mS) dom
    _ = radialMeasure.real S*k := integral_indicator_const k mS
    _ ≤ (C/N)*k := mul_le_mul_of_nonneg_right mass (by dsimp [k]; positivity)
    _ = _ := by dsimp [k]; ring

def neutralCellGaussPotential (b : CellBasis) (z : Spatial) (r : ℝ) :=
  latticeCoulomb (reciprocalCell b) (boxVolume b) r z

private theorem cell_gauss_potential_measurable (b : CellBasis) (z : Spatial) :
    Measurable (neutralCellGaussPotential b z) := by
  have mc := (measurable_lattice_gauss_cost (reciprocalCell b) (boxVolume b)).comp
    (measurable_id.prodMk (measurable_const (a:=z)))
  exact mc

private def cellGaussConstant (b : CellBasis) :=
  (lattice_coulomb_bound (reciprocalCell b) (box_volume_pos b)).choose

private theorem cell_gauss_constant_pos (b : CellBasis) : 0<cellGaussConstant b :=
  (lattice_coulomb_bound (reciprocalCell b) (box_volume_pos b)).choose_spec.1

private theorem cell_gauss_potential_envelope (b : CellBasis) (z : Spatial) :
    ∀ᵐ r ∂radialMeasure,0≤neutralCellGaussPotential b z r ∧ neutralCellGaussPotential b z r≤cellGaussConstant b*r⁻¹ := by
  filter_upwards [ae_restrict_mem (μ:=volume)
    (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
  exact ((lattice_coulomb_bound (reciprocalCell b) (box_volume_pos b)).choose_spec.2 hr.1 z).2

/-- The full Coulomb-energy form acting on the actual complex
derivative coordinate. The position wave is the Volterra reconstruction. -/
def neutralCellCoulombForm (b : CellBasis) (z : Spatial) : Op :=
  radialPotentialForm (cell_gauss_potential_measurable b z) (cell_gauss_constant_pos b).le
    (cell_gauss_potential_envelope b z)

def neutralCellCappedCoulombForm (b : CellBasis) (z : Spatial) (N : ℕ) : Op :=
  radialPotentialForm ((cell_gauss_potential_measurable b z).min (measurable_const (a:=(N:ℝ))))
    (cell_gauss_constant_pos b).le (radial_potential_cap_envelope (Nat.cast_nonneg N)
      (cell_gauss_potential_envelope b z))

theorem neutral_cell_coulomb_form_pair (b : CellBasis) (z : Spatial) (x y : RadialL2) :
    ⟪neutralCellCoulombForm b z x,y⟫=∫ r,
      (latticeCoulomb (reciprocalCell b) (boxVolume b) r z:ℂ) *
        conj (complexNeutralVolterra x r) * complexNeutralVolterra y r ∂radialMeasure :=
  radial_potential_form_pair (cell_gauss_potential_measurable b z) (cell_gauss_constant_pos b).le
    (cell_gauss_potential_envelope b z) x y

theorem neutral_cell_capped_coulomb_form_pair (b : CellBasis) (z : Spatial) (N : ℕ) (x y : RadialL2) :
    ⟪neutralCellCappedCoulombForm b z N x,y⟫=∫ r,
      Complex.ofReal (min (latticeCoulomb (reciprocalCell b) (boxVolume b) r z) (N:ℝ)) *
        conj (complexNeutralVolterra x r) * complexNeutralVolterra y r ∂radialMeasure :=
  radial_potential_form_pair ((cell_gauss_potential_measurable b z).min measurable_const)
    (cell_gauss_constant_pos b).le (radial_potential_cap_envelope (Nat.cast_nonneg N)
      (cell_gauss_potential_envelope b z)) x y

private theorem cell_coulomb_form_positive (b : CellBasis) (z : Spatial) : (neutralCellCoulombForm b z).IsPositive :=
  radial_potential_form_positive (cell_gauss_potential_measurable b z) (cell_gauss_constant_pos b).le
    (cell_gauss_potential_envelope b z)

private theorem cell_capped_form_positive (b : CellBasis) (z : Spatial) (N : ℕ) :
    (neutralCellCappedCoulombForm b z N).IsPositive :=
  radial_potential_form_positive ((cell_gauss_potential_measurable b z).min measurable_const)
    (cell_gauss_constant_pos b).le (radial_potential_cap_envelope (Nat.cast_nonneg N)
      (cell_gauss_potential_envelope b z))

/-- Norm cutoff removal for the full-lattice Coulomb form. The same
constant applies to all lifted separations, including all windings. -/
theorem neutral_cell_coulomb_cap_norm (b : CellBasis) :
    ∃ C : ℝ, 0<C ∧ ∀ (z : Spatial) (N : ℕ), 0<N →
      ‖neutralCellCoulombForm b z-neutralCellCappedCoulombForm b z N‖≤C/N := by
  refine ⟨4*cellGaussConstant b^2,mul_pos (by norm_num) (sq_pos_of_pos (cell_gauss_constant_pos b)),?_⟩
  intro z N hN
  exact radial_potential_cap_norm (cell_gauss_potential_measurable b z) (cell_gauss_constant_pos b).le
    (cell_gauss_potential_envelope b z) (Nat.cast_pos.mpr hN)

open private UV.SeamResummed.positive_one_add_unit from UV.NeutralTipCappedTransfer
open private UV.SeamResummed.heat_diff from UV.NeutralTipSlabVariation

private def radialFormInverse (D : Op) (e : ℝ) : Op :=
  complexNeutralVolterra * Ring.inverse (1+e^2 • D) * star complexNeutralVolterra

private theorem radial_form_inverse_selfAdjoint {D : Op} (hD : IsSelfAdjoint D) (e : ℝ) :
    IsSelfAdjoint (radialFormInverse D e) := by
  change star (radialFormInverse D e)=_
  simp only [radialFormInverse,star_mul,star_star,←Ring.inverse_star,star_add,star_smul,
    star_trivial,star_one,hD.star_eq,mul_assoc]

def neutralCellCoulombInverse (b : CellBasis) (z : Spatial) (e : ℝ) : Op :=
  radialFormInverse (neutralCellCoulombForm b z) e

/-- The inverse of the closed form for the full post-hop Gauss energy.
The energy-coordinate solution is unique at any real electric charge. -/
theorem neutral_cell_coulomb_weak_inverse (b : CellBasis) (z : Spatial) (e : ℝ) (f : RadialL2) :
    ∃! w : RadialL2, (∀ y : RadialL2, ⟪w,y⟫+(e^2:ℝ) • (∫ r,
        (latticeCoulomb (reciprocalCell b) (boxVolume b) r z:ℂ) *
          conj (complexNeutralVolterra w r) * complexNeutralVolterra y r ∂radialMeasure)
      =⟪f,complexNeutralVolterra y⟫) ∧
      complexNeutralVolterra w=neutralCellCoulombInverse b z e f := by
  let D := neutralCellCoulombForm b z
  let A : Op := 1+e^2 • D
  let U := complexNeutralVolterra
  have unit : IsUnit A := UV.SeamResummed.positive_one_add_unit _
    (smul_nonneg (sq_nonneg _) ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr (cell_coulomb_form_positive b z)))
  let w := Ring.inverse A (U.adjoint f)
  have aw : A w=U.adjoint f := by
    change (A*Ring.inverse A) (U.adjoint f)=_
    rw [Ring.mul_inverse_cancel A unit,ContinuousLinearMap.one_apply]
  have pair (v y : RadialL2) :
      ⟪A v,y⟫=⟪v,y⟫+(e^2:ℝ) • ⟪D v,y⟫ := by
    change ⟪v+(e^2:ℝ) • D v,y⟫=_
    rw [inner_add_left,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_real_left]
  have weak (y : RadialL2) : ⟪w,y⟫+(e^2:ℝ) • ⟪D w,y⟫=⟪f,U y⟫ := by
    rw [←pair,aw,U.adjoint_inner_left]
  refine ⟨w,⟨fun y => ?_,rfl⟩,?_⟩
  · rw [←neutral_cell_coulomb_form_pair]
    exact weak y
  · intro w' hw'
    have eqn : A w'=U.adjoint f := by
      apply ext_inner_right ℂ
      intro y
      rw [pair,U.adjoint_inner_left,neutral_cell_coulomb_form_pair]
      exact hw'.1 y
    exact (ContinuousLinearMap.isUnit_iff_bijective.mp unit).1 (eqn.trans aw.symm)

/-- Fixed-time heat transfer with the full or capped Gauss energy,
on the physical quartic form domain. -/
def neutralCellCoulombHeat (b : CellBasis) (z : Spatial) (e t : ℝ) : Op :=
  cfc (inverseHeat t) (neutralCellCoulombInverse b z e)

def neutralCellCappedCoulombHeat (b : CellBasis) (z : Spatial) (N : ℕ) (e t : ℝ) : Op :=
  cfc (inverseHeat t) (radialFormInverse (neutralCellCappedCoulombForm b z N) e)

/-- With the electric interaction switched off, the pair radial heat
is exactly the free heat used for the stationary ground preparation. -/
theorem neutral_cell_coulomb_heat_zero (b : CellBasis) (z : Spatial) (t : ℝ) :
    neutralCellCoulombHeat b z 0 t=neutralFriedrichsHeat t := by
  simp [neutralCellCoulombHeat,neutralCellCoulombInverse,radialFormInverse,neutralFriedrichsHeat,
    complexNeutralGreen,complexNeutralVolterra,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.mul_def]

/-- Capped heat transfer converges in operator norm to the full one,
including for oblique tori and at any real electric charge. -/
theorem neutral_cell_coulomb_heat_cap_limit (b : CellBasis) (z : Spatial) (e t : ℝ) :
    Tendsto (fun n : ℕ => neutralCellCappedCoulombHeat b z n e t) atTop
      (𝓝 (neutralCellCoulombHeat b z e t)) := by
  haveI : Nontrivial RadialL2 := ⟨⟨neutralPreparedMode,0,fun h => by
    have h1 := neutral_prepared_mode_unit
    rw [h,norm_zero] at h1
    norm_num at h1⟩⟩
  let D := neutralCellCoulombForm b z
  let Dn := neutralCellCappedCoulombForm b z
  let U := complexNeutralVolterra
  obtain ⟨C,_,cap⟩ := neutral_cell_coulomb_cap_norm b
  have dif : Tendsto Dn atTop (𝓝 D) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (tendsto_const_div_atTop_nhds_zero_nat C)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simpa only [norm_sub_rev (Dn n) D] using cap z n hn
  have unit := UV.SeamResummed.positive_one_add_unit (e^2 • D)
    (smul_nonneg (sq_nonneg _) ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr (cell_coulomb_form_positive b z)))
  have inv := (differentiableAt_inverse (𝕜:=ℝ) unit).continuousAt.tendsto.comp
    ((dif.const_smul (e^2)).const_add (1:Op))
  let R := radialFormInverse D e
  let Rn := fun n => radialFormInverse (Dn n) e
  have conv : Tendsto Rn atTop (𝓝 R) := (inv.const_mul U).mul_const (star U)
  let S := Metric.closedBall (0:ℝ) (‖R‖+1)
  have cover : ∀ᶠ n in atTop, spectrum ℝ (Rn n)⊆S :=
    (conv.norm.eventually_lt_const (lt_add_one ‖R‖)).mono fun n hn =>
      (spectrum.subset_closedBall_norm ..).trans (Metric.closedBall_subset_closedBall hn.le)
  have sr : spectrum ℝ R⊆S := (spectrum.subset_closedBall_norm ..).trans
    (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one))
  exact conv.cfc (isCompact_closedBall ..) _ cover
    (Eventually.of_forall fun n => radial_form_inverse_selfAdjoint (cell_capped_form_positive b z n).isSelfAdjoint e) sr
    (radial_form_inverse_selfAdjoint (cell_coulomb_form_positive b z).isSelfAdjoint e)
    (UV.SeamResummed.heat_diff t).continuous.continuousOn

open private UV.OpticalPairVolume.positive_min from UV.OpticalVolumeRadial

def neutralRadialOccupation {t : ℝ} (V : ℝ→ℝ) (p : RadialHistory t) : ℝ :=
  ∫ s in (0:ℝ)..t,V (p.val s)

private theorem path_occupation_measurable {t : ℝ} (ht : 0≤t) {V : ℝ→ℝ} (mV : Measurable V) :
    Measurable (@neutralRadialOccupation t V) := by
  have ev : Continuous (fun x : RadialHistory t × ℝ => x.1.val x.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let F : RadialHistory t × ℝ → ℝ := fun x => V (x.1.val x.2)
  have hm : Measurable F := mV.comp ev.measurable
  rw [show @neutralRadialOccupation t V = fun p : RadialHistory t => ∫ s in Ioc 0 t,F (p,s) by
    ext p
    apply intervalIntegral.integral_of_le ht]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 t))).measurable

private theorem cell_path_cap_eventually {t : ℝ} (ht : 0≤t) (b : CellBasis) (z : Spatial)
    (p : RadialHistory t) :
    ∀ᶠ n : ℕ in atTop, neutralRadialOccupation (fun r => min (neutralCellGaussPotential b z r) (n:ℝ)) p =
      neutralRadialOccupation (neutralCellGaussPotential b z) p := by
  obtain ⟨ε,hε,_,low⟩ := UV.OpticalPairVolume.positive_min ht p
  obtain ⟨N,hN⟩ := exists_nat_ge (cellGaussConstant b*ε⁻¹)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro s hs
  apply min_eq_left
  have g := ((lattice_coulomb_bound (reciprocalCell b) (box_volume_pos b)).choose_spec.2 (p.property s hs) z).2.2
  exact g.trans ((mul_le_mul_of_nonneg_left (inv_anti₀ hε (low s hs)) (cell_gauss_constant_pos b).le).trans
    (hN.trans (by exact_mod_cast hn)))

/-- Once the bounded-potential Feynman–Kac identity holds on a fixed
path preparation, the same identity holds for the full physical Gauss
potential. This implication uses the actual complex radial form. -/
theorem neutral_cell_radial_fk_remove_cap {t : ℝ} (ht : 0≤t) (b : CellBasis) (z : Spatial) (e : ℝ)
    (μ : Measure (RadialHistory t)) (F : RadialHistory t→ℂ) (hF : Integrable F μ) (f g : RadialL2)
    (capped : ∀ N : ℕ, ⟪g,neutralCellCappedCoulombHeat b z N e t f⟫ =
      ∫ p,F p * (exp (-(e^2*neutralRadialOccupation (fun r => min (neutralCellGaussPotential b z r) (N:ℝ)) p)):ℂ) ∂μ) :
    ⟪g,neutralCellCoulombHeat b z e t f⟫ =
      ∫ p,F p * (exp (-(e^2*neutralRadialOccupation (neutralCellGaussPotential b z) p)):ℂ) ∂μ := by
  let I := (innerSL ℂ g).comp (ContinuousLinearMap.apply ℂ RadialL2 f)
  have left := I.continuous.continuousAt.tendsto.comp (neutral_cell_coulomb_heat_cap_limit b z e t)
  let Fw (V : ℝ→ℝ) (p : RadialHistory t) := F p * (exp (-(e^2*neutralRadialOccupation V p)):ℂ)
  let V := neutralCellGaussPotential b z
  let Vn (n : ℕ) r := min (V r) (n:ℝ)
  have right : Tendsto (fun n => ∫ p,Fw (Vn n) p ∂μ) atTop (𝓝 (∫ p,Fw V p ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun p => ‖F p‖)
    · intro n
      have m := path_occupation_measurable ht
        ((cell_gauss_potential_measurable b z).min (measurable_const (a:=(n:ℝ))))
      exact hF.aestronglyMeasurable.mul (Complex.measurable_ofReal.comp (m.const_mul (e^2)).neg.exp).aestronglyMeasurable
    · exact hF.norm
    · intro n
      exact ae_of_all _ fun p => by
        have nn : 0≤neutralRadialOccupation (Vn n) p := by
          apply intervalIntegral.integral_nonneg ht
          intro s hs
          have nn' := ((lattice_coulomb_bound (reciprocalCell b) (box_volume_pos b)).choose_spec.2
            (p.property s hs) z).2.1
          exact le_min nn' (Nat.cast_nonneg _)
        change ‖F p*(exp (-(e^2*neutralRadialOccupation (Vn n) p)):ℂ)‖≤_
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _)]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg e) nn)))
    · exact ae_of_all _ fun p => tendsto_const_nhds.congr' ((cell_path_cap_eventually ht b z p).mono
        fun n h => congrArg (fun q : ℝ => F p * (exp (-(e^2*q)):ℂ)) h.symm)
  exact tendsto_nhds_unique (left.congr capped) right

end UV.OpticalPairVolume
