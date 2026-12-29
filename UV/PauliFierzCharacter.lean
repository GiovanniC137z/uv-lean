import UV.PauliFierzDisplacement

/-! Fourier transform of the actual sum of spatial displacements at one depth. It is exactly the radial form factor used at each mark. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ClosedReturn

theorem gaussian_wave (s:Depth) (k:Spatial):
    (∫ z,twoBandDisplacementWave k z ∂gaussian s)=
      (exp (-s.val*‖k‖^2):ℂ):=by
  have p:=sqrt_pos.mpr s.property
  have q:=twoBand_displacement_fourier 1 p k
  simp only [twoBandSpatialHop,sq_sqrt (show 0<s.val from s.property).le,
    one_mul,Complex.ofReal_one] at q
  rw [gaussian,integral_withDensity_eq_integral_toReal_smul
    (by unfold twoBandDisplacementDensity;fun_prop) (.of_forall fun _=>ENNReal.ofReal_lt_top),
    neg_mul,←q]
  apply integral_congr_ae
  exact .of_forall fun z=>by
    dsimp
    rw [ENNReal.toReal_ofReal (by unfold twoBandDisplacementDensity;positivity),
      mul_comm]

theorem displacement_product (x:Slot) (k:Spatial) (q:(ℝ × Spatial) × Spatial) :
    twoBandDisplacementWave k (displacement x q) =
    twoBandDisplacementWave k (readoutOffset x.1 q.1)*twoBandDisplacementWave k q.2:=by
  simp [displacement,twoBandDisplacementWave,inner_add_left,add_mul,Complex.exp_add]

theorem endpoint_fourier (x:Slot) (k:Spatial):
    (∫ z,twoBandDisplacementWave k z ∂endpoint x)= (filterF x.1 x.2 ‖k‖:ℂ):=by
  have m:Measurable (twoBandDisplacementWave k):=by unfold twoBandDisplacementWave;fun_prop
  rw [endpoint,integral_map (displacement_m _).aemeasurable m.aestronglyMeasurable]
  simp_rw [displacement_product]
  rw [integral_prod_mul (fun q=>twoBandDisplacementWave k (readoutOffset x.1 q))
      (twoBandDisplacementWave k),harmonic_readout_character x.1.property.le,
      gaussian_wave,←Complex.ofReal_mul,←exp_add,filterF]
  congr 2;ring

end UV.PauliFierz
