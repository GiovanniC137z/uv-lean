import UV.NeutralTipWilsonVacuum
import UV.NeutralTipInstantCharge
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Countable

/-! Spatial vacuum-to-pair entry of the periodized one-hop kernel. Work
in physical three-space with Lebesgue cell volume. Each external
constant wave contributes the inverse square root of that volume. -/
noncomputable section
namespace UV.NeutralTipPair
open UV.SectorPlane UV.NeutralTipCharge UV.NeutralTipMaxwell
open MeasureTheory Real Set Filter
open scoped ENNReal
open private UV.NeutralTipCharge.density UV.NeutralTipCharge.heatMass UV.NeutralTipCharge.heatMass_pos UV.NeutralTipCharge.denMoment from UV.NeutralTipChargeTail


abbrev CellBasis := Module.Basis (Fin 3) ℝ Spatial
abbrev Periods (b : CellBasis) := Submodule.span ℤ (range b)
abbrev cell (b : CellBasis) := ZSpan.fundamentalDomain b
def boxVolume (b : CellBasis) := volume.real (cell b)
theorem box_volume_pos (b : CellBasis) : 0<boxVolume b :=
  ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b) (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne

def heatDensity (t : ℝ) (z : Spatial) := UV.NeutralTipCharge.density t z / UV.NeutralTipCharge.heatMass t

private theorem heat_mass {t : ℝ} (ht : 0<t) :
    Integrable (heatDensity t) ∧ (∫ z,heatDensity t z)=1 := by
  have hi : Integrable (UV.NeutralTipCharge.density t) := by simpa using UV.NeutralTipCharge.denMoment ht 0
  exact ⟨hi.div_const _,by simp only [heatDensity,integral_div]; rw [←UV.NeutralTipCharge.heatMass,div_self (UV.NeutralTipCharge.heatMass_pos ht).ne']⟩

private theorem heat_nonneg {t : ℝ} (ht : 0<t) (z : Spatial) : 0≤heatDensity t z :=
  div_nonneg (exp_pos _).le (UV.NeutralTipCharge.heatMass_pos ht).le

/-- Sum over physical lifts of the vector from the first to the second
endpoint. The test may depend separately on its origin and its lift. -/
def liftedPairKernel (b : CellBasis) (t : ℝ) (F : Spatial→Spatial→ℂ) (x y : Spatial) : ℂ :=
  ∑' w : Periods b, (heatDensity t ((w:Spatial)+(y-x)):ℂ)*F x ((w:Spatial)+(y-x))

private theorem unfold_cell (b : CellBasis) (x : Spatial) {G : Spatial→ℂ} (hi : Integrable G) :
    (∫ y in cell b, ∑' w : Periods b,G ((w:Spatial)+(y-x)))=∫ z,G z := by
  let L := Periods b
  letI : MeasurableVAdd L Spatial := inferInstanceAs (MeasurableVAdd (Periods b).toAddSubgroup Spatial)
  letI : VAddInvariantMeasure L Spatial volume := inferInstanceAs (VAddInvariantMeasure (Periods b).toAddSubgroup Spatial volume)
  let g := fun z => G (z-x)
  have gi : Integrable g := hi.comp_sub_right x
  let fd := ZSpan.isAddFundamentalDomain b volume
  have fin : (∑' w : L, ∫⁻ y in cell b, ‖g ((w:Spatial)+y)‖ₑ)≠⊤ :=
    (show _ = ∫⁻ y,‖g y‖ₑ from (fd.lintegral_eq_tsum'' (fun y => ‖g y‖ₑ)).symm) ▸ gi.2.ne
  simp only [←add_sub_assoc]
  rw [show (fun y => ∑' w : L,G ((w:Spatial)+y-x))=(fun y => ∑' w : L,g ((w:Spatial)+y)) from rfl,
    integral_tsum (fun w : L => (gi.comp_add_left (w:Spatial)).aestronglyMeasurable.restrict) fin]
  exact (fd.integral_eq_tsum'' g gi).symm.trans (integral_sub_right_eq_self G x)

theorem lifted_pair_row {t : ℝ} (ht : 0<t) (b : CellBasis) (x : Spatial)
    (F : Spatial→Spatial→ℂ) (me : Measurable (F x)) (cap : ∀ z, ‖F x z‖≤1) :
    (∫ y in cell b,liftedPairKernel b t F x y) = ∫ z,F x z ∂heatStepLaw t := by
  have md : Measurable (heatDensity t) := by unfold heatDensity UV.NeutralTipCharge.density; fun_prop
  have hi : Integrable (fun z => (heatDensity t z:ℂ)*F x z) := by
    apply (heat_mass ht).1.mono' (md.complex_ofReal.mul me).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (heat_nonneg ht z)]
      exact mul_le_of_le_one_right (heat_nonneg ht z) (cap z)
  simp only [liftedPairKernel]
  rw [unfold_cell b x hi,heatStepLaw]
  change _ = ∫ z,F x z ∂volume.withDensity (fun z => ENNReal.ofReal (heatDensity t z))
  rw [integral_withDensity_eq_integral_toReal_smul
    md.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change _ = (ENNReal.ofReal (heatDensity t z)).toReal • F x z
    rw [ENNReal.toReal_ofReal (heat_nonneg ht z)]
    rfl

def constantPairEntry (b : CellBasis) (t : ℝ) (F : Spatial→Spatial→ℂ) : ℂ :=
  ((sqrt (boxVolume b))⁻¹:ℂ)^2 * ∫ x in cell b,∫ y in cell b,liftedPairKernel b t F x y

/-- After averaging the Wilson phase over the free Maxwell vacuum, the
remaining insertion can be any measurable, bounded function of the
lift held fixed after creation (including a Coulomb propagation weight). -/
theorem constant_pair_wilson_readout {d V r κ : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<r) (hk : 0<κ)
    {δ : Fin 3→ℝ} (hδ : ∀ i,d≤δ i) (b : CellBasis) :
    ∃ (P : Measure (MaxwellModes→ℝ)) (Z : ChordSlot→(MaxwellModes→ℝ)→ℝ),
      IsProbabilityMeasure P ∧ Measurable (fun q : ChordSlot×(MaxwellModes→ℝ) => Z q.1 q.2) ∧
      ∀ (e : ℝ) (G : Spatial→ℂ), Measurable G → (∀ z,‖G z‖≤1) →
      let F := fun x z : Spatial => ∫ A, G z*Complex.exp ((((-e)*Z (⟨r,hr⟩,x,z) A:ℝ):ℂ)*Complex.I) ∂P
      constantPairEntry b (κ*r) F = ∫ z, G z*(exp (-(e^2*variance δ V r z)/2):ℂ) ∂heatStepLaw (κ*r) := by
  obtain ⟨P,Z,prob,_,joint,_,char⟩ := spatial_wilson_vacuum hd hδ hV
  refine ⟨P,Z,prob,joint,?_⟩
  intro e G mG cap F
  have eqn (x z : Spatial) : F x z=G z*(exp (-(e^2*variance δ V r z)/2):ℂ) := by
    exact (integral_const_mul ..).trans (congrArg (G z * ·) (by simpa only [neg_sq] using char (⟨r,hr⟩,x,z) (-e)))
  have test (x : Spatial) : Measurable (F x) := by
    have mz : Measurable (fun q : Spatial×(MaxwellModes→ℝ) => Z (⟨r,hr⟩,x,q.1) q.2) :=
      joint.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
    have phase : Measurable (fun q : Spatial×(MaxwellModes→ℝ) =>
        Complex.exp ((((-e)*Z (⟨r,hr⟩,x,q.1) q.2:ℝ):ℂ)*Complex.I)) :=
      Complex.continuous_exp.measurable.comp (((measurable_const.mul mz).complex_ofReal).mul_const _)
    exact ((mG.comp measurable_fst).mul phase).stronglyMeasurable.integral_prod_right'.measurable
  have bd (x z : Spatial) : ‖F x z‖≤1 := by
    have nn : 0≤variance δ V r z := div_nonneg (tsum_nonneg fun k => (transverse_le_scalar δ r z k).1) (by positivity)
    rw [eqn,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    apply mul_le_one₀ (cap z) (exp_pos _).le
    exact exp_le_one_iff.mpr (by nlinarith only [mul_nonneg (sq_nonneg e) nn])
  have row (x : Spatial) := lifted_pair_row (mul_pos hk hr) b x F (test x) (bd x)
  simp_rw [eqn] at row
  rw [constantPairEntry]
  simp_rw [row,setIntegral_const]
  change _ * ((boxVolume b:ℂ)*_)=_
  rw [←mul_assoc,inv_pow,←Complex.ofReal_pow,sq_sqrt (box_volume_pos b).le,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (box_volume_pos b).ne'),one_mul]

end UV.NeutralTipPair
