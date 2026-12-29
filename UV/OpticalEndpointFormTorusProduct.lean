import UV.OpticalEndpointFormVacuumKernel
import UV.OpticalEndpointOrderedBand
import UV.OpticalEndpointOrderedDual

/-! The periodized scalar heat envelope has its exact squared mass. Integrability of the absolute Fourier expansion permits termwise spatial integration. -/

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

variable (p:M.Path) (t:ℝ) (x:Spatial)
def fourierProduct (k:UV.OpticalMoment.Site) (y:Spatial):=
  (M.modeGauss (M.lapseAt p t) k:ℂ)*conj (M.placeWave k x)*
    ((M.images (M.lapseAt p t) x y:ℂ)*M.placeWave k y)

theorem images_pos (w:ℝ) (y:Spatial):0≤M.images w x y:=
  tsum_nonneg (M.lifted_nn w x y)

theorem product_norm (k:UV.OpticalMoment.Site) (y:Spatial):
    ‖fourierProduct M p t x k y‖=M.modeGauss (M.lapseAt p t) k*M.images (M.lapseAt p t) x y:=by
  simp only [fourierProduct,norm_mul,RCLike.norm_conj,M.placeWave_unit,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (images_pos M x _ _),modeGauss,Real.norm_of_nonneg (exp_nonneg _)]

theorem product_i (k:UV.OpticalMoment.Site):Integrable (fourierProduct M p t x k) M.cellLaw:=by
  have h:=M.image_i (M.lapseAt_pos p t) x
  refine (h.const_mul (M.modeGauss (M.lapseAt p t) k)).mono' ?_ (.of_forall fun _=>(product_norm ..).le)
  exact (aestronglyMeasurable_const.mul (h.ofReal.aestronglyMeasurable.mul
    (M.placeWave_c k).aestronglyMeasurable))

theorem product_sum (y:Spatial):
    (∑' k,fourierProduct M p t x k y)=(M.cellSize:ℂ)*((M.images (M.lapseAt p t) x y)^2:ℝ):=by
  have h:=M.dual_heat (M.lapseAt_pos p t) x y
  have z:HasSum (fun k=>conj ((M.modeGauss (M.lapseAt p t) k:ℂ)*M.placeWave k x*conj (M.placeWave k y)))
      ((M.cellSize:ℂ)*(M.images (M.lapseAt p t) x y:ℂ)):=by
    rw [Complex.hasSum_conj,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
    exact h
  rw [Complex.ofReal_pow,sq,←mul_assoc]
  refine ((z.mul_right _).congr_fun fun k=>?_).tsum_eq
  simp only [fourierProduct,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

include unit in
theorem product_term (k:UV.OpticalMoment.Site):
    (∫ y,fourierProduct M p t x k y ∂M.cellLaw)=((M.modeGauss (M.lapseAt p t) k)^2:ℝ):=by
  have a:=M.heat_transform p k t x
  simp only [fixedSymbol,unit,Complex.ofReal_one,one_mul] at a
  have b:conj (M.placeWave k x)*M.placeWave k x=1:=by
    rw [Complex.conj_mul',M.placeWave_unit,Complex.ofReal_one,one_pow]
  unfold fourierProduct
  rw [integral_const_mul,a,Complex.ofReal_pow]
  linear_combination ((M.modeGauss (M.lapseAt p t) k:ℂ)^2)*b

include unit in
theorem gauss_parseval :
    (∑' k,M.modeGauss (M.lapseAt p t) k^2)=
      M.cellSize*(∫ y,M.images (M.lapseAt p t) x y^2 ∂M.cellLaw):=by
  have s:Summable fun k=>∫ y,‖fourierProduct M p t x k y‖ ∂M.cellLaw:=by
    simp only [product_norm,integral_const_mul,M.image_mass (M.lapseAt_pos p t),mul_one]
    exact M.gauss_sum (M.lapseAt_pos p t)
  have h:=(hasSum_integral_of_summable_integral_norm (product_i M p t x) s).tsum_eq
  simp only [product_sum,product_term M unit,integral_const_mul,integral_complex_ofReal] at h
  apply Complex.ofReal_injective
  rwa [Complex.ofReal_mul,Complex.ofReal_tsum]

end Lowest

end UV.WilsonForm
