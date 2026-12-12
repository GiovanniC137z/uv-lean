import UV.NeutralTipCellCoulombForm
import UV.NeutralTipGroundHop
import UV.NeutralTipLatticeSlab

/-!
The spatial density of the hop at a fixed lifted separation, as a radial
L² column.  The small-radius heat exponential controls the inverse power
in its normalization at every nonzero separation.  The exceptional origin
has zero spatial volume.  No bound uniform in the separation is used.
-/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter
open scoped ComplexInnerProductSpace ENNReal Topology Classical
open private UV.NeutralTipCharge.density UV.NeutralTipCharge.heatMass
  UV.NeutralTipCharge.heatMass_pos from UV.NeutralTipChargeTail
open private UV.NeutralTipPair.heat_mass_dilation from UV.NeutralTipGroundHop

/-- Wilson variance divided by two, in the actual lifted displacement. -/
def neutralWilsonCost (b : CellBasis) (z : Spatial) (r : ℝ) :=
  latticeHeatChord (reciprocalCell b) (boxVolume b) r ((sqrt r)⁻¹ • z)

theorem neutral_wilson_cost_eq (b : CellBasis) (z : Spatial) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    neutralWilsonCost b z r = latticeVariance (reciprocalCell b) (boxVolume b) r z / 2 := by
  rw [neutralWilsonCost,latticeHeatChord,if_pos hr,smul_inv_smul₀ (sqrt_pos.mpr hr.1).ne']

theorem neutral_wilson_cost_measurable (b : CellBasis) :
    Measurable (fun q : ℝ × Spatial => neutralWilsonCost b q.2 q.1) :=
  (lattice_heat_chord_measurable (reciprocalCell b) (boxVolume b)).comp
    (f:=fun q : ℝ × Spatial => (q.1,(sqrt q.1)⁻¹ • q.2))
    (measurable_fst.prodMk (measurable_fst.sqrt.inv.smul measurable_snd))

theorem neutral_wilson_cost_nonneg (b : CellBasis) (z : Spatial) (r : ℝ) :
    0 ≤ neutralWilsonCost b z r := lattice_heat_chord_nonneg _ (box_volume_pos b) _ _

private theorem off_origin_bound {κ : ℝ} (hk : 0 < κ) {z : Spatial} (hz : z ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0:ℝ) 1, heatDensity (κ*r) z ≤ C := by
  let a := ‖z‖^2/(4*κ)
  have ha : 0 < a := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hz)) (by positivity)
  have hm := UV.NeutralTipCharge.heatMass_pos hk
  refine ⟨2/(a^2*UV.NeutralTipCharge.heatMass κ),by positivity,?_⟩
  intro r hr
  have hp := hr.1
  have sq := pow_div_factorial_le_exp (a/r) (by positivity) 2
  norm_num at sq
  have est : exp (-(a/r)) ≤ 2*r^2/a^2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left sq (by positivity))
    field_simp
    exact le_rfl
  rw [heatDensity,UV.NeutralTipPair.heat_mass_dilation hk hp,UV.NeutralTipCharge.density,
    show ‖z‖^2/(4*(κ*r)) = a/r by dsimp [a]; ring]
  calc
    _ ≤ (2*r^2/a^2)/((sqrt r)^3*UV.NeutralTipCharge.heatMass κ) :=
      div_le_div_of_nonneg_right est (by positivity)
    _ = (2/(a^2*UV.NeutralTipCharge.heatMass κ))*sqrt r := by
      have hg := sqrt_pos.mpr hp
      field_simp
      nlinarith [sq_sqrt hp.le,congrArg (fun y : ℝ => y^2) (sq_sqrt hp.le)]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (sqrt_le_one.mpr hr.2)

/-- Heat density times the vacuum Wilson factor, supported on (0,1]. -/
def neutralEndpointWeight (b : CellBasis) (κ e : ℝ) (z : Spatial) (r : ℝ) :=
  if r ∈ Ioc (0:ℝ) 1 then
    heatDensity (κ*r) z * exp (-(e^2*neutralWilsonCost b z r)) else 0

theorem neutral_endpoint_bound (b : CellBasis) {κ : ℝ} (hk : 0 < κ)
    (e : ℝ) {z : Spatial} (hz : z ≠ 0) :
    ∃ C : ℝ, ∀ r, neutralEndpointWeight b κ e z r ∈ Icc 0 C := by
  obtain ⟨C,hC,cap⟩ := off_origin_bound hk hz
  refine ⟨C,fun r => ?_⟩
  unfold neutralEndpointWeight
  split
  · rename_i hr
    have pos : 0 ≤ heatDensity (κ*r) z :=
      div_nonneg (exp_pos _).le (UV.NeutralTipCharge.heatMass_pos (mul_pos hk hr.1)).le
    exact ⟨mul_nonneg pos (exp_pos _).le,
      (mul_le_of_le_one_right pos (exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (neutral_wilson_cost_nonneg ..))))).trans (cap r hr)⟩
  · exact ⟨le_rfl,hC⟩

theorem neutral_endpoint_measurable (b : CellBasis) {κ : ℝ} (hk : 0 < κ) (e : ℝ) :
    Measurable (fun q : ℝ × Spatial => neutralEndpointWeight b κ e q.2 q.1) := by
  have m : Measurable (fun q : ℝ × Spatial =>
      UV.NeutralTipCharge.density (κ*q.1) q.2 / ((sqrt q.1)^3*UV.NeutralTipCharge.heatMass κ)) := by unfold UV.NeutralTipCharge.density; fun_prop
  have f := m.mul ((neutral_wilson_cost_measurable b).const_mul (e^2)).neg.exp
  convert (Measurable.ite (p:=fun x : ℝ × Spatial => x.1 ∈ Ioc (0:ℝ) 1) ((measurableSet_Ioc (a:=(0:ℝ)) (b:=1)).preimage measurable_fst) f
    (measurable_const (a:=(0:ℝ)))) using 1
  funext q
  simp only [neutralEndpointWeight,heatDensity]
  split
  · rename_i h
    rw [UV.NeutralTipPair.heat_mass_dilation hk h.1]
  · rfl

private def weightMode (b : CellBasis) (κ e : ℝ) (z : Spatial) (r : ℝ) :=
  (neutralEndpointWeight b κ e z r : ℂ)*neutralPreparedMode r

/-- The value at the single exceptional separation does not enter the
Lebesgue integral. -/
def neutralEndpointColumn (b : CellBasis) (κ e : ℝ) (z : Spatial) : RadialL2 :=
  if h : MemLp (weightMode b κ e z) 2 radialMeasure then h.toLp _ else 0

theorem neutral_endpoint_column_ae (b : CellBasis) {κ : ℝ} (hk : 0 < κ)
    (e : ℝ) {z : Spatial} (hz : z ≠ 0) :
    ∀ᵐ r ∂radialMeasure, neutralEndpointColumn b κ e z r =
      (neutralEndpointWeight b κ e z r : ℂ)*neutralPreparedMode r := by
  have mw : Measurable (neutralEndpointWeight b κ e z) :=
    (neutral_endpoint_measurable b hk e).comp measurable_prodMk_right
  obtain ⟨C,hC⟩ := neutral_endpoint_bound b hk e hz
  have lp := Lp.memLp neutralPreparedMode
  have hw : MemLp (weightMode b κ e z) 2 radialMeasure := by
    apply (lp.norm.const_mul C).mono'
      ((Complex.measurable_ofReal.comp mw).aestronglyMeasurable.mul lp.aestronglyMeasurable)
    exact ae_of_all _ fun r => by
      change ‖(neutralEndpointWeight b κ e z r : ℂ)*neutralPreparedMode r‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hC r).1]
      exact mul_le_mul_of_nonneg_right (hC r).2 (norm_nonneg _)
  rw [neutralEndpointColumn,dif_pos hw]
  exact hw.coeFn_toLp

end UV.OpticalPairVolume
