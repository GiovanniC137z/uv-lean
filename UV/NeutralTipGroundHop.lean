import UV.NeutralTipWilsonHop
import UV.NeutralTipGroundCharge

/-! Norm control of the single-hop endpoint kernel after preparation in the
actual neutral radial ground state. Multiplication by r² is the unitary
change from r⁴ dr to Lebesgue measure. -/
noncomputable section
namespace UV.NeutralTipPair
open UV.SectorPlane UV.NeutralTipCharge UV.OpticalCurrentCone UV.OpticalPairVolume
open Real Set Filter MeasureTheory
open scoped ENNReal
open private UV.NeutralTipCharge.density UV.NeutralTipCharge.heatMass UV.NeutralTipCharge.heatMass_pos from UV.NeutralTipChargeTail

private theorem heat_mass_dilation {κ r : ℝ} (hk : 0<κ) (hr : 0<r) :
    UV.NeutralTipCharge.heatMass (κ*r)=(sqrt r)^3*UV.NeutralTipCharge.heatMass κ := by
  have ha := sqrt_pos.mpr hr
  have dens (x : Spatial) : UV.NeutralTipCharge.density (κ*r) (sqrt r • x)=UV.NeutralTipCharge.density κ x := by
    unfold UV.NeutralTipCharge.density
    rw [norm_smul,Real.norm_of_nonneg ha.le,mul_pow,sq_sqrt hr.le]
    congr 1
    field_simp
  have mass := Measure.integral_comp_smul_of_nonneg (volume : Measure Spatial)
    (UV.NeutralTipCharge.density (κ*r)) (sqrt r) (hR:=ha.le)
  simp only [dens,smul_eq_mul] at mass
  rw [show Module.finrank ℝ Spatial=3 by simp [UV.SectorPlane.Spatial]] at mass
  exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 3 ha.ne')).mp mass |>.symm

/-- Multiplication by r² already bounds the kernel uniformly down to the
quartic tip. The estimate is uniform in every bounded phase and both
spatial endpoints on the full cell lattice. -/
theorem quartic_kernel_bound (b : CellBasis) {κ : ℝ} (hk : 0<κ) :
    ∃ B : ℝ, 0≤B ∧ ∀ r∈Ioc (0:ℝ) 1, ∀ x y : Spatial,
    ∀ F : Spatial→Spatial→ℂ, (∀ z,‖F x z‖≤1) →
      r^2*‖liftedPairKernel b (κ*r) F x y‖≤B*sqrt r := by
  obtain ⟨B,bd⟩ := periodized_heat_bound b hk
  have nn (t : ℝ) (ht : 0<t) (z : Spatial) : 0≤heatDensity t z :=
    div_nonneg (exp_pos _).le (UV.NeutralTipCharge.heatMass_pos ht).le
  refine ⟨B,(tsum_nonneg (fun w : Periods b => nn κ hk ((w:Spatial)+0))).trans (bd 0).2,?_⟩
  intro r hr x y F cap
  let a := sqrt r
  have ha : 0<a := sqrt_pos.mpr hr.1
  have a2 : a^2=r := sq_sqrt hr.1.le
  have ht := mul_pos hk hr.1
  have dom (z : Spatial) : heatDensity (κ*r) z≤(a^3)⁻¹*heatDensity κ z := by
    have smaller : UV.NeutralTipCharge.density (κ*r) z ≤ UV.NeutralTipCharge.density κ z := by
      apply exp_le_exp.mpr (neg_le_neg _)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left hr.2 hk.le])
    unfold heatDensity
    rw [heat_mass_dilation hk hr.1]
    change _/(a^3*_)≤_
    calc
      _ ≤ UV.NeutralTipCharge.density κ z/(a^3*UV.NeutralTipCharge.heatMass κ) :=
        div_le_div_of_nonneg_right smaller (mul_nonneg (pow_nonneg ha.le _) (UV.NeutralTipCharge.heatMass_pos hk).le)
      _ = _ := by ring
  let f (w : Periods b) := (heatDensity (κ*r) ((w:Spatial)+(y-x)):ℂ)*F x ((w:Spatial)+(y-x))
  have est (w) : ‖f w‖≤(a^3)⁻¹*heatDensity κ ((w:Spatial)+(y-x)) := by
    simp only [f,norm_mul,Complex.norm_real,Real.norm_of_nonneg (nn _ ht _)]
    exact (mul_le_of_le_one_right (nn _ ht _) (cap _)).trans (dom _)
  have hd := ((bd (y-x)).1).mul_left (a^3)⁻¹
  have sf := Summable.of_nonneg_of_le (fun w => norm_nonneg (f w)) est hd
  have ub := (norm_tsum_le_tsum_norm sf).trans (sf.tsum_le_tsum est hd)
  rw [tsum_mul_left] at ub
  have sB := mul_le_mul_of_nonneg_left (bd (y-x)).2 (inv_nonneg.mpr (pow_nonneg ha.le 3))
  calc
    _ ≤ r^2*((a^3)⁻¹*B) := mul_le_mul_of_nonneg_left (ub.trans sB) (sq_nonneg _)
    _ = B*sqrt r := by change r^2*((a^3)⁻¹*B)=B*a; rw [←a2]; field_simp

abbrev Tip := Set.Ioc (0:ℝ) 1
abbrev tipMeasure : Measure Tip := Measure.comap Subtype.val (volume.restrict (Ioc (0:ℝ) 1))

/-- With a finite external-field law, the ground-prepared kernel is in
the joint L² space of radius, field, and both particle positions.
The phase can depend measurably on every one of these data. -/
theorem ground_prepared_hop_memLp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (b : CellBasis) {κ : ℝ} (hk : 0<κ) (F : Tip→Ω→Spatial→Spatial→ℂ)
    (mF : Measurable (fun q : (Tip×Ω)×(Spatial×Spatial) => F q.1.1 q.1.2 q.2.1 q.2.2))
    (cap : ∀ r A x z, ‖F r A x z‖≤1) :
    MemLp (fun q : (Tip×Ω)×(Spatial×Spatial) => (((q.1.1:ℝ)^2*neutralProfile q.1.1:ℝ):ℂ)*
      liftedPairKernel b (κ*q.1.1) (F q.1.1 q.1.2) q.2.1 q.2.2) 2
      ((tipMeasure.prod P).prod (pairMeasure b)) := by
  let R := tipMeasure
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by simp⟩
  haveI : IsFiniteMeasure R := inferInstanceAs (IsFiniteMeasure (Measure.comap _ _))
  obtain ⟨B,hB,bound⟩ := quartic_kernel_bound b hk
  obtain ⟨_,_,_,⟨D,hD,capD⟩,_⟩ := neutral_density_data
  obtain ⟨mp,_,_,_,_⟩ := neutral_profile_normalized
  have prof (r : Tip) : |neutralProfile r|≤sqrt D := by
    have e := capD r r.property.1
    simp only [neutralChargeDensity,physicalTipDensity,indicator_of_mem r.property,Complex.norm_real,
      Real.norm_eq_abs,sq_abs] at e
    rw [abs_of_nonneg (sq_nonneg (neutralProfile r))] at e
    exact (le_sqrt (abs_nonneg _) hD).mpr ((sq_abs _).trans_le e)
  let term := fun (w : Periods b) (q : (Tip×Ω)×(Spatial×Spatial)) =>
    (heatDensity (κ*q.1.1) ((w:Spatial)+(q.2.2-q.2.1)):ℂ)*F q.1.1 q.1.2 q.2.1 ((w:Spatial)+(q.2.2-q.2.1))
  have mt (w) : Measurable (term w) := by
    have mz : Measurable (fun q : (Tip×Ω)×(Spatial×Spatial) => (w:Spatial)+(q.2.2-q.2.1)) := by fun_prop
    have mr : Measurable (fun q : (Tip×Ω)×(Spatial×Spatial) => (q.1.1:ℝ)) := by fun_prop
    have md : Measurable (fun q : (Tip×Ω)×(Spatial×Spatial) => heatDensity (κ*q.1.1) ((w:Spatial)+(q.2.2-q.2.1))) := by
      unfold heatDensity UV.NeutralTipCharge.density
      have mm : Measurable UV.NeutralTipCharge.heatMass := by
        unfold UV.NeutralTipCharge.heatMass UV.NeutralTipCharge.density
        apply StronglyMeasurable.measurable
        apply StronglyMeasurable.integral_prod_right'
          (f:=fun q : ℝ×Spatial => exp (-(‖q.2‖^2/(4*q.1))))
        exact Measurable.stronglyMeasurable (by fun_prop)
      fun_prop
    exact md.complex_ofReal.mul (mF.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk mz)))
  have measurableK : Measurable (fun q : (Tip×Ω)×(Spatial×Spatial) =>
      liftedPairKernel b (κ*q.1.1) (F q.1.1 q.1.2) q.2.1 q.2.2) := by
    apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Periods b)))
      (fun s => Finset.measurable_sum s (fun w _ => mt w))
    apply tendsto_pi_nhds.mpr
    intro q
    obtain ⟨_,hh⟩ := periodized_heat_bound b (mul_pos hk q.1.1.property.1)
    apply Summable.hasSum
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun w => norm_nonneg (term w q)) _ (hh (q.2.2-q.2.1)).1
    intro w
    have nn : 0≤heatDensity (κ*q.1.1) ((w:Spatial)+(q.2.2-q.2.1)) :=
      div_nonneg (exp_pos _).le (UV.NeutralTipCharge.heatMass_pos (mul_pos hk q.1.1.property.1)).le
    simp only [term,norm_mul,Complex.norm_real,Real.norm_of_nonneg nn]
    exact mul_le_of_le_one_right nn (cap ..)
  change MemLp _ 2 ((R.prod P).prod (pairMeasure b))
  apply MemLp.of_bound (C:=sqrt D*B)
  · apply Measurable.aestronglyMeasurable
    apply Measurable.mul _ measurableK
    fun_prop
  · refine ae_of_all _ fun q => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),mul_right_comm]
    have hr := q.1.1.property
    have bs := bound q.1.1 hr q.2.1 q.2.2 (F q.1.1 q.1.2) (cap _ _ _)
    have hs : sqrt (q.1.1:ℝ)≤1 := (sqrt_le_one).mpr hr.2
    exact (mul_le_mul_of_nonneg_right (bs.trans (mul_le_of_le_one_right hB hs)) (abs_nonneg _)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (prof _) hB)

open UV.NeutralTipMaxwell

/-- Specialization to the very same jointly measurable Wilson phase used
in the photon-vacuum CAR overlap. It holds before the field is averaged. -/
theorem ground_prepared_wilson_memLp (b : CellBasis) {κ : ℝ} (hk : 0<κ)
    (P : Measure (MaxwellModes→ℝ)) [IsProbabilityMeasure P]
    (Z : ChordSlot→(MaxwellModes→ℝ)→ℝ)
    (hZ : Measurable (fun q : ChordSlot×(MaxwellModes→ℝ) => Z q.1 q.2)) (e : ℝ) :
    let F := fun (r : Tip) A (x z : Spatial) =>
      Complex.exp ((((-e)*Z (⟨(r:ℝ),r.property.1⟩,x,z) A:ℝ):ℂ)*Complex.I)
    MemLp (fun q : (Tip×(MaxwellModes→ℝ))×(Spatial×Spatial) =>
      (((q.1.1:ℝ)^2*neutralProfile q.1.1:ℝ):ℂ)*
      liftedPairKernel b (κ*q.1.1) (F q.1.1 q.1.2) q.2.1 q.2.2) 2
      ((tipMeasure.prod P).prod (pairMeasure b)) := by
  intro F
  apply ground_prepared_hop_memLp P b hk F
  · have mr : Measurable (fun q : (Tip×(MaxwellModes→ℝ))×(Spatial×Spatial) =>
        (⟨(q.1.1:ℝ),q.1.1.property.1⟩ : Ioi (0:ℝ))) :=
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).subtype_mk
    have mz := hZ.comp ((mr.prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
    exact Complex.continuous_exp.measurable.comp ((measurable_const.mul mz).complex_ofReal.mul_const _)
  · intro r A x z
    exact (Complex.norm_exp_ofReal_mul_I _).le

end UV.NeutralTipPair
