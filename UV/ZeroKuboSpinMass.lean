import UV.ZeroKuboTorus
import UV.ContinueWilsonSpinNorm

/-! Exact integral of the spin operator norm in four Euclidean dimensions. This is half the Hilbert–Schmidt weight used for majorants. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Real
open scoped Matrix.Norms.L2Operator

theorem spin_norm {a : ℝ} (ha : 0<a) (x : V) :
    ‖spinKernel a x‖=‖x‖*density a x/(2*a^2) := by
  rw [spinKernel,norm_smul,Real.norm_of_nonneg (div_nonneg (density_pos ha _).le
    (by positivity)),wilson_slash_opnorm]
  ring

theorem power_constant {a : ℝ} (ha : 0<a) :
    ((4*a^2)⁻¹:ℝ)^(-(1+(3:ℝ)/2))=(2*a)^5 := by
  rw [Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv,
    show 4*a^2=(2*a)^2 by ring,←Real.rpow_natCast_mul (by positivity : 0≤2*a)]
  norm_num

theorem mass_identity {a : ℝ} (ha : 0<a) :
    Integrable (fun x => ‖spinKernel a x‖) ∧
    (∫ x,‖spinKernel a x‖)=3*Real.sqrt π/(4*a) := by
  have h := massless_gaussian_integral (d:=3) (b:=(4*a^2)⁻¹) (by norm_num) (by positivity)
  have hh : Real.Gamma (1+3/2)=3/4*Real.sqrt π := by
    rw [show (1:ℝ)+3/2=(1/2+1)+1 by norm_num,Gamma_add_one (by norm_num),
      Gamma_add_one (by norm_num),Gamma_one_half_eq]
    ring
  rw [power_constant ha,hh] at h
  norm_num only [show (3:ℝ)-2=1 by norm_num, Real.rpow_one] at h
  simp_rw [spin_norm ha]
  refine ⟨?_,?_⟩
  · simpa only [pow_one] using (density_moment ha 1).div_const (2*a^2)
  have h₁ (x : V) : ‖x‖*density a x/(2*a^2)=
      (‖x‖*Real.exp (-((4*a^2)⁻¹)*‖x‖^2))/((4*π*a^2)^2*(2*a^2)) := by
    rw [density_eq,show -‖x‖^2/(4*a^2)= -((4*a^2)⁻¹)*‖x‖^2 by ring]
    ring
  simp_rw [h₁]
  rw [integral_div,h]
  field_simp
  ring

end UV.SlabPhoton.Periodic
