import UV.PauliFierzCoordinates

/-! Use the invariant spatial one-photon measure. This absorbs the factor (2π)⁻³ᐟ²(2|k|)⁻¹ᐟ² into the measure and leaves the two unit polarizations explicit. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane

open private UV.thin_spatial_radial_integral from UV.ContinueThinCurrentSmearing

def δ : ℝ := 1/(2*(2*π)^3)
theorem δ_pos : 0<δ := by unfold δ;positivity

def density (k:Spatial):= ENNReal.ofReal (δ/‖k‖)
theorem density_m : Measurable density :=
  (measurable_const.div measurable_id.norm).ennreal_ofReal

abbrev light : Measure Spatial := volume.withDensity density
abbrev photon : Measure Mode := light.prod Measure.count
def freq (k:Mode) := ‖k.1‖
theorem freq_m : Measurable freq := measurable_fst.norm
theorem freq_nn (k:Mode) : 0≤freq k := norm_nonneg _

theorem light_int (f:Spatial→ℝ) :
    (∫ k,f k ∂light) = δ*(∫ k,f k/‖k‖) := by
  rw [light,integral_withDensity_eq_integral_toReal_smul density_m
    (.of_forall fun _=>ENNReal.ofReal_lt_top),←integral_const_mul]
  refine integral_congr_ae (.of_forall fun k=>?_)
  change (ENNReal.ofReal (δ/‖k‖)).toReal • f k=δ*(f k/‖k‖)
  rw [ENNReal.toReal_ofReal (div_nonneg δ_pos.le (norm_nonneg _)),smul_eq_mul]
  ring

theorem photon_radial (f:ℝ→ℝ) :
    (∫ k,f (freq k) ∂photon) = 2*δ*(∫ k:Spatial,f ‖k‖/‖k‖) := by
  have h:=integral_prod_mul (μ:=light) (ν:=(Measure.count (α:=Fin 2)))
    (fun k=>f ‖k‖) (fun _=>(1:ℝ))
  simp only [mul_one,integral_const,smul_eq_mul,light_int] at h
  simp [photon,freq,h,Measure.real]
  ring

theorem photon_decay {r:ℝ} (a:0<r) :
    (∫ k,exp (-r*freq k) ∂photon)=2*δ*(π/(r/2)^2) := by
  rw [photon_radial (fun t=>exp (-r*t)),←UV.thin_spatial_radial_integral (half_pos a)]
  congr 1
  exact integral_congr_ae (.of_forall fun k=>by dsimp;ring_nf)

theorem photon_decay_int {r:ℝ} (a:0<r) :
    Integrable (fun k=>exp (-r*freq k)) photon := by
  by_contra h
  have e:=integral_undef h
  rw [photon_decay a] at e
  have:=δ_pos
  exact (by positivity:0<2*δ*(π/(r/2)^2)).ne' e

theorem photon_soft {r:ℝ} (a:0<r) :
    (∫ k,exp (-(2*r)*freq k)/freq k ∂photon)=2*δ*(2*π/r) := by
  rw [photon_radial (fun t=>exp (-(2*r)*t)/t),←UV.ContinueRigidLaw.spatial_coulombIntegral a]
  congr 1
  exact integral_congr_ae (.of_forall fun k=>by dsimp;ring_nf)

theorem photon_soft_int {r:ℝ} (a:0<r) :
    Integrable (fun k=>exp (-(2*r)*freq k)/freq k) photon := by
  by_contra h
  have e:=integral_undef h
  rw [photon_soft a] at e
  have:=δ_pos
  exact (by positivity:0<2*δ*(2*π/r)).ne' e

end UV.PauliFierz
