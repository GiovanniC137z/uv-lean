import UV.OpticalEndpointFormMeanWind
import UV.OpticalEndpointFormConstantMode

/-! The scalar winding kernel at unit hopping has positive mean at every two cell points and a uniform bound for each fixed radius, independent of the Maxwell configuration. -/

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

abbrev cellPair:Measure (Spatial × Spatial):=M.cellLaw.prod M.cellLaw
def chord (w:Waves) (z:Spatial × Spatial):=
  (spatial M e r (connection M (r,w))).val (z.1,0) (z.2,0)
theorem chord_m:Measurable (Function.uncurry (chord M e r)):=
  (spatial_m M e (connection_m M)).comp
    (((measurable_const.prodMk measurable_fst).prodMk
      (measurable_snd.fst.prodMk measurable_const)).prodMk (measurable_snd.snd.prodMk measurable_const))

include b
theorem chord_image (w:Waves) (x y:Spatial) (hx:x∈M.cell) (hy:y∈M.cell):
    chord M e r w (x,y)=∑' k,wind M e r x y k w:=by
  rw [chord,spatial_exact,spatialStep,if_pos (show x∈M.cell ∧ y∈M.cell from ⟨hx,hy⟩)]
  exact tsum_congr fun k=>by simp only [matrixLift,matrixWeight,if_pos b,scalarBit,
    and_self,if_true,one_mul,wind]

include unit
theorem chord_positive (z:Spatial × Spatial) (hx:z.1∈M.cell) (hy:z.2∈M.cell):
    0<(∫ w,chord M e r w z ∂white MaxwellMode).re:=by
  obtain ⟨x,y⟩:=z
  simp_rw [chord_image M e b r _ x y hx hy]
  exact winds_strict M e unit r x y

theorem chord_bound :
    ∃ C:ℝ,∀ w z,‖chord M e r w z‖≤C:=by
  obtain ⟨D,h,a⟩:=M.image_price
  have l:=M.lapseAt_pos (fixed M r) M.T
  refine ⟨D*M.E.rate (clamp r),?_⟩
  rintro w ⟨x,y⟩
  by_cases u:x∈M.cell ∧ y∈M.cell
  · rw [chord_image M e b r w x y u.1 u.2]
    have k:=M.images_abs (fixed M r) (connection M (r,w)) e M.T x y
    rw [unit,abs_one,one_mul] at k
    exact k.trans (a _ (clamp_mem r) x u.1 y u.2)
  rw [chord,spatial_exact,spatialStep,if_neg (show ¬ (x∈M.cell ∧ y∈M.cell) from u),norm_zero]
  exact mul_nonneg h (M.E.rate_nn _)

end Lowest

end UV.WilsonForm
