import UV.NormalPrecisionAction
import UV.ContinueSpectrumFourier
import UV.ContinueWilsonVisitInterval
import Mathlib.MeasureTheory.Integral.Pi

/-! The double average runs over two independent copies of the full cube. One triangular factor is obtained per normal coordinate. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NormalCovariance
open UV.SectorPlane UV.NormalPrecision UV.RootMagneticPhysicalFourier UV.RevisionSpectrum
variable {d : ℕ} {z L : ℝ}


def box (L : ℝ) (d : ℕ) := Measure.pi (fun _ : Fin d => volume.restrict (Ioc (0:ℝ) L))

theorem box_mass (hL : 0<L) : box L d univ=ENNReal.ofReal (L^d) := by
  simp [box,Measure.pi_univ,Real.volume_Ioc,ENNReal.ofReal_pow hL.le]

instance box_fin (L : ℝ) (d : ℕ) : IsFiniteMeasure (box L d) := by unfold box;infer_instance

theorem cube (hL : 0<L) (z : ℝ) (d : ℕ) :
    (L^d)⁻¹ * ((L^d)⁻¹ * (∫ r, ∫ s, exp (-z*∑ i,|r i-s i|)
      ∂box L d ∂box L d)) = wilsonVisitMultiplier L z ^ d := by
  let F := fun r s : ℝ => exp (-z*|r-s|)
  let m := volume.restrict (Ioc (0:ℝ) L)
  have inner (r : Fin d → ℝ) : (∫ s, exp (-z*∑ i,|r i-s i|) ∂box L d) =
      ∏ i, ∫ s,F (r i) s ∂m := by
    simp_rw [Finset.mul_sum,exp_sum]
    exact integral_fintype_prod_eq_prod (E:=fun _ => ℝ) (μ:=fun _ => m) (fun i => F (r i))
  simp_rw [inner]
  rw [show (∫ r, ∏ i, ∫ s, F (r i) s ∂m ∂box L d) =
    (∫ r, ∫ s, F r s ∂m ∂m) ^ Fintype.card (Fin d)
      from integral_fintype_prod_eq_pow (μ:=m) (fun r => ∫ s,F r s ∂m),
    Fintype.card_fin,wilsonVisitMultiplier]
  simp_rw [intervalIntegral.integral_of_le hL.le]
  unfold F m
  ring

theorem cube_closed (hL : 0<L) (hz : 0<z) (d : ℕ) :
    (L^d)⁻¹ * ((L^d)⁻¹ * (∫ r, ∫ s, exp (-z*∑ i,|r i-s i|)
      ∂box L d ∂box L d)) = (2*(L*z-1+exp (-(L*z)))/(L*z)^2)^d := by
  rw [cube hL,wilson_visit_closed_form hL hz]

end UV.NormalCovariance
