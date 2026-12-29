import UV.OpticalEndpointFormTorusProduct

/-! Squaring the winding majorant and integrating over a full rectangular cell gives the reciprocal heat sum with no volume factor left over. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}
open UV.FixedShell UV.OpticalMoment.AllStrength SlabKernel
variable (b:M.E.b=0) (unit:M.g=1) (r:ℝ)

theorem squareEnvelope (x:Spatial) {C:ℝ}
    (a:∀ y∈M.cell,M.images (M.spread (clamp r)) x y≤C):
    Integrable (fun y=>M.images (M.spread (clamp r)) x y^2) M.cellLaw ∧
    (∫ y,M.images (M.spread (clamp r)) x y^2 ∂M.cellLaw)≤C:=by
  have l:=M.spread_pos (clamp_mem r).1
  have b:=M.image_i l x
  have d:=b.const_mul C
  have s:∀ᵐ y ∂M.cellLaw,M.images (M.spread (clamp r)) x y^2≤C*M.images (M.spread (clamp r)) x y:=by
    filter_upwards [ae_restrict_mem M.cell_m] with y hy
    rw [sq]
    exact mul_le_mul_of_nonneg_right (a y hy) (images_pos M x _ _)
  have i:Integrable (fun y=>M.images (M.spread (clamp r)) x y^2) M.cellLaw:=
    d.mono' (b.aestronglyMeasurable.pow 2) (s.mono fun _ k=>by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have f:=integral_mono_ae i d s
  rw [integral_const_mul,M.image_mass l,mul_one] at f
  exact ⟨i,f⟩

include unit in
theorem gauss_cost :
    ∃ C:ℝ,0≤C ∧ ∀ r∈interval,
      (∑' k,M.modeGauss (M.spread r) k^2)≤C*r^(-M.E.detPower):=by
  obtain ⟨D,n,a⟩:=M.image_price
  have h:M.cell.Nonempty:=by
    by_contra! t
    have w:=M.cellSize_pos
    rw [←M.cell_volume_eq,cellLaw,t] at w
    simp at w
  obtain ⟨x,hx⟩:=h
  have k:=M.cellSize_pos
  refine ⟨M.cellSize*(D*4),by positivity,fun z hz=>?_⟩
  have i:=squareEnvelope M z x (a _ (clamp_mem z) x hx)
  have f:=(gauss_parseval M unit (fixed M z) M.T x).le.trans (mul_le_mul_of_nonneg_left i.2 k.le)
  change (∑' j,M.modeGauss (M.spread (clamp z)) j^2)≤_ at f
  rw [clamp,if_pos hz] at f
  refine f.trans ?_
  rw [mul_assoc M.cellSize,mul_assoc D]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (dominant M ⟨hz.1,hz.2.le⟩) n) k.le

end Lowest

end UV.WilsonForm
