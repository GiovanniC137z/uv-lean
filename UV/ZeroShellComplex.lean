import UV.ZeroShellDensity
import UV.ContinuationPoleBoundary

/-! Boundary components of the two-body channel compression. The real and imaginary factors here refer to the scalar squared-mass resolvent. The vectorial sector prescription for a charged line is unchanged. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

open UV.InvariantMass Real

def twoFactor (m s ε : ℝ) (k : Spatial) : ℂ :=
  ((twoMass m ‖k‖:ℂ) - ((s:ℂ)+ε*Complex.I))⁻¹

def twoCompression (L m w s ε : ℝ) :=
  ∫ k : Spatial,((w*singleWave L k^2:ℝ):ℂ)*twoFactor m s ε k

theorem two_components (m s ε : ℝ) (k : Spatial) :
    (twoFactor m s ε k).re=polePV ε (twoMass m ‖k‖-s) ∧
    (twoFactor m s ε k).im=polePoisson ε (twoMass m ‖k‖-s) := by
  simp [twoFactor,Complex.inv_re,Complex.inv_im,Complex.normSq_apply,polePV,polePoisson,sq]

variable {L ε : ℝ} (hL : 0<L) (m w s : ℝ) (he : 0<ε)

include hL

theorem density_normal :
    (∫ r,massDensity L m w r)=w := by
  simpa only [mul_one,integral_const_mul,(single_square hL).2] using
    (two_density L m w (fun _ => 1)).symm

include he

theorem compression_int :
    Integrable (fun k => ((w*singleWave L k^2:ℝ):ℂ)*twoFactor m s ε k) := by
  have hi : Integrable (fun k => ((w*singleWave L k^2:ℝ):ℂ)) :=
    ((single_square hL).1.const_mul w).ofReal
  simp_rw [mul_comm _ (twoFactor m s ε _)]
  refine hi.bdd_mul' (c:=ε⁻¹) ?_ ?_
  · exact (show Measurable (twoFactor m s ε) by unfold twoFactor twoMass;fun_prop).aestronglyMeasurable
  · apply ae_of_all
    intro k
    rw [twoFactor,norm_inv]
    apply inv_anti₀ he
    simpa [abs_of_pos he] using
      Complex.abs_im_le_norm ((twoMass m ‖k‖:ℂ)-((s:ℂ)+ε*Complex.I))

omit hL he in
theorem two_transformed (F : ℝ → ℝ) :
    (∫ k : Spatial,w * singleWave L k^2 * F (twoMass m ‖k‖-s)) =
      ∫ D,F D*massDensity L m w (D+s) := by
  rw [two_density L m w (fun r => F (r-s))]
  simpa only [add_sub_cancel_right,mul_comm] using
    (integral_add_right_eq_self (fun r => massDensity L m w r * F (r-s)) s (μ:=volume)).symm

theorem compression_pair :
    (twoCompression L m w s ε).re = (∫ D,polePV ε D*massDensity L m w (D+s)) ∧
    (twoCompression L m w s ε).im = (∫ D,polePoisson ε D*massDensity L m w (D+s)) := by
  have hi := compression_int hL m w s he
  constructor
  · refine Eq.trans (integral_re hi).symm ?_
    rw [←two_transformed m w s (L:=L)]
    apply integral_congr_ae
    filter_upwards with k
    change (((w*singleWave L k^2:ℝ):ℂ)*twoFactor m s ε k).re=_
    rw [Complex.re_ofReal_mul,(two_components m s ε k).1]
  · refine Eq.trans (integral_im hi).symm ?_
    rw [←two_transformed m w s (L:=L)]
    apply integral_congr_ae
    filter_upwards with k
    change (((w*singleWave L k^2:ℝ):ℂ)*twoFactor m s ε k).im=_
    rw [Complex.im_ofReal_mul,(two_components m s ε k).2]

end UV.MassShell