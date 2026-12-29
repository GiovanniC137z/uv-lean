import UV.OpticalEndpointOrderedCell

/-! All winding images of an actual heat hop. The spatial mass is exactly one. Only one link per closed word pays the potentially large pointwise price. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


def liftedDensity (σ:ℝ) (x y:Spatial) (k:LiftIndex) :=
  twoBandDisplacementDensity σ (y-x+M.cover k)
def images (σ:ℝ) :=
  twoBandHeatEnvelope σ (M.period 0) (M.period 1) (M.period 2)

theorem lifted_nn (σ:ℝ) (x y:Spatial) (k:LiftIndex) : 0≤M.liftedDensity σ x y k := by
  unfold liftedDensity twoBandDisplacementDensity
  positivity

theorem winding_length (σ:ℝ) (x y:Spatial) (k:LiftIndex) :
    ‖twoBandWindingHop (fun _=>0) 0 1 σ (M.period 0) (M.period 1) (M.period 2) 0 x y k‖=
      M.liftedDensity σ x y k := by
  change ‖(1:ℂ)*(M.liftedDensity σ x y k:ℂ)*twoBandSpatialWilson _ _ _ _ _‖=_
  rw [one_mul,norm_mul,twoBand_spatial_wilson_unit,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (M.lifted_nn ..)]

theorem lifted_sum {σ:ℝ} (hs:0<σ) (x y:Spatial) :
    Summable (M.liftedDensity σ x y) := by
  obtain ⟨_,h,b⟩:=twoBand_winding_gaussian_bound (fun _=>0) 0 1 hs (M.period_pos 0)
    (M.period_pos 1) (M.period_pos 2) ‖y-x‖
  apply h.of_nonneg_of_le (M.lifted_nn σ x y)
  exact fun k=>(M.winding_length σ x y k).ge.trans (b 0 x y le_rfl k)

theorem image_mass {σ:ℝ} (hs:0<σ) (x:Spatial) :
    (∫ y,M.images σ x y ∂M.cellLaw)=1 :=
  twoBand_heat_envelope_mass hs (M.period_pos _) (M.period_pos _) (M.period_pos _) x

theorem image_i {σ:ℝ} (hs:0<σ) (x:Spatial) : Integrable (M.images σ x) M.cellLaw :=
  Integrable.of_integral_ne_zero ((M.image_mass hs x).trans_ne one_ne_zero)

theorem fixed_images :
    ∃ C:ℝ,0≤C ∧ ∀ x∈M.cell,∀ y∈M.cell,M.images (√M.κ) x y≤C := by
  let d:=M.period 0+M.period 1+M.period 2
  obtain ⟨F,h,b⟩:=twoBand_winding_gaussian_bound (fun _=>0) 0 1 (sqrt_pos.mpr M.hk)
    (M.period_pos 0) (M.period_pos 1) (M.period_pos 2) (2*d)
  refine ⟨max 0 (∑' n,F n),le_max_left ..,fun x hx y hy=>?_⟩
  have s:‖y-x‖≤2*d:=by
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add (twoBand_torus_cell_norm hy) (twoBand_torus_cell_norm hx))
  exact ((M.lifted_sum (sqrt_pos.mpr M.hk) x y).tsum_le_tsum
    (fun k=>(M.winding_length _ x y k).ge.trans (b 0 x y s k)) h).trans (le_max_right ..)

theorem image_price :
    ∃ C:ℝ,0≤C ∧ ∀ r∈Ioc (0:ℝ) 1,∀ x∈M.cell,∀ y∈M.cell,
      M.images (M.spread r) x y≤C*M.E.rate r := by
  obtain ⟨C,h,b⟩:=M.fixed_images
  refine ⟨C,h,fun r hr x hx y hy=>?_⟩
  rw [mul_comm C]
  apply le_trans _ (mul_le_mul_of_nonneg_left (b x hx y hy) (M.E.rate_nn r))
  change (∑' k,M.liftedDensity _ x y k)≤_*(∑' k,M.liftedDensity _ x y k)
  rw [←tsum_mul_left]
  exact (M.lifted_sum (M.spread_pos hr.1) x y).tsum_le_tsum
    (fun _=>M.spread_control hr _) ((M.lifted_sum (sqrt_pos.mpr M.hk) x y).mul_left _)

end Model

end UV.OpticalMoment
