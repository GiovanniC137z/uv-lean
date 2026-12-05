import UV.OpticalCurrentPhysicalSpectrum
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! Vacuum normalization and the connected subtraction at degree (2,2).
Both marked one-point functions start with the first Wilson variation;
their actual CAR vacuum expectations vanish. The inverse partition function
has constant one and hence leaves the first separated coefficient intact. -/
noncomputable section
open Real Matrix
open scoped InnerProductSpace
namespace UV.OpticalCurrentCone
open UV.PairCurvature.Vacuum

/-- Evaluate every operator coefficient in the onsite vacuum. -/
def vacuumCoefficients (S : MvPowerSeries Bool Vertex) : MvPowerSeries Bool ℂ :=
  fun n => UV.FermionWick.vacuum ((MvPowerSeries.coeff n S) 1)

private theorem vacuumCoefficients_zero (S : MvPowerSeries Bool Vertex) :
    MvPowerSeries.constantCoeff (vacuumCoefficients S) =
      UV.FermionWick.vacuum ((MvPowerSeries.constantCoeff S) 1) := rfl

/-- The unmarked series is automatically invertible because the actual
zero-coupling transfer fixes the onsite vacuum vector and functional. -/
theorem vacuum_partition_unit (m t : ℝ) (U : MvPowerSeries Bool Vertex)
    (hU : MvPowerSeries.constantCoeff U = (transfer m m t).toLinearMap) :
    ∃ Z : (MvPowerSeries Bool ℂ)ˣ, (Z : MvPowerSeries Bool ℂ) = vacuumCoefficients U := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  rw [vacuumCoefficients_zero,hU,AlgHom.toLinearMap_apply,map_one,map_one]
  exact isUnit_one

/-- At the lowest two-mark degree the normalized connected scalar series
reduces to the unperturbed covariance of the two marks. The formal partition
unit may contain arbitrary higher coefficients. -/
theorem normalized_connected_order (Z : (MvPowerSeries Bool ℂ)ˣ) (F A B : MvPowerSeries Bool ℂ)
    (hZ : MvPowerSeries.constantCoeff (Z : MvPowerSeries Bool ℂ)=1) :
    let d := currentPortDegree
    let p := MvPowerSeries.monomial d (1:ℂ)
    let zi : MvPowerSeries Bool ℂ := ↑Z⁻¹
    let c := MvPowerSeries.constantCoeff (σ:=Bool) (R:=ℂ)
    MvPowerSeries.coeff (d+d) ((p*p*F)*zi - ((p*A)*zi)*((p*B)*zi)) = c F - c A*c B := by
  intro d p zi c
  have invconst : c zi=1 := by
    have h := congrArg (fun z : MvPowerSeries Bool ℂ => c z) (show (Z : MvPowerSeries Bool ℂ) * ↑Z⁻¹ = 1 by simp)
    change c (↑Z * ↑Z⁻¹) = c 1 at h
    rw [map_mul,show c ↑Z=1 from hZ,one_mul,map_one] at h
    exact h
  rw [show p*p*F*zi - p*A*zi*(p*B*zi) = p*(1*(1*(p*((F*zi-A*zi*(B*zi))*1)))) by ring]
  have ord := separated_two_port_order (1 : MvPowerSeries Bool ℂ) 1 1 (F*zi-A*zi*(B*zi)) 1
  dsimp only at ord
  simpa only [one_mul,map_one,map_sub,map_mul,invconst,mul_one,c] using ord

set_option maxRecDepth 4096 in
/-- A normalized, separated pair in a genuine outgoing spectral mode.
The constant terms of the Taylor series are the source's two first CAR
marks and the free transfer at its intervening angular energy.
The partition normalization is derived from its unmarked vacuum transfer. -/
theorem connected_current_mode_coefficient {κ : ℝ} (hκ : 0<κ) (v m t energy ground : ℝ)
    (u : UV.SectorPlane.UnitVector Three) (P k : Three) (f : UV.CollarEigenmode.RealRadialL2)
    (H J : Matrix Slot Slot ℂ) (A B T U : MvPowerSeries Bool Vertex) (Z : (MvPowerSeries Bool ℂ)ˣ)
    (hU : MvPowerSeries.constantCoeff U=(transfer m m t).toLinearMap)
    (partition : (Z : MvPowerSeries Bool ℂ)=vacuumCoefficients U)
    (hA : MvPowerSeries.constantCoeff A=kinetic H+pair (opticalPair
      (WithLp.toLp 2 (fun i => ⟪f,currentVector hκ v u P k i⟫_ℝ) : Three)))
    (hB : MvPowerSeries.constantCoeff B=kinetic J+pair (opticalPair
      (WithLp.toLp 2 (fun i => ⟪f,currentVector hκ v u P k i⟫_ℝ) : Three)))
    (hT : MvPowerSeries.constantCoeff T=((exp (-t*(energy-ground)):ℝ):ℂ) • (transfer m m t).toLinearMap) :
    let d := currentPortDegree
    let p := MvPowerSeries.monomial d (1:ℂ)
    let zi : MvPowerSeries Bool ℂ := ↑Z⁻¹
    (MvPowerSeries.coeff (d+d)
       ((p*p*vacuumCoefficients (A*T*B))*zi - ((p*vacuumCoefficients A)*zi)*((p*vacuumCoefficients B)*zi))).re =
      exp (-t*(2*m+energy-ground))*(2*∑ i,⟪f,currentVector hκ v u P k i⟫_ℝ^2) := by
  intro d p zi
  have hz : MvPowerSeries.constantCoeff (Z : MvPowerSeries Bool ℂ)=1 := by
    rw [partition,vacuumCoefficients_zero,hU]
    simp only [AlgHom.toLinearMap_apply,map_one]
  rw [normalized_connected_order Z _ _ _ hz]
  simp only [vacuumCoefficients_zero,map_mul,hA,hB,hT,source_vacuum_zero,zero_mul,sub_zero,
    Module.End.mul_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,map_smul,smul_eq_mul,Complex.re_ofReal_mul]
  let z : Three := WithLp.toLp 2 (fun i => ⟪f,currentVector hκ v u P k i⟫_ℝ)
  have resp := current_mode_Fock_response hκ v m t u P k f H J 0 0
  simp only [timeResponse,source_vacuum_zero,add_zero] at resp
  change exp (-t*(energy-ground))*(UV.FermionWick.vacuum ((kinetic H+pair (opticalPair z)) ((transfer m m t)
    ((kinetic J+pair (opticalPair z)) 1)))).re = _
  rw [resp,←mul_assoc,←exp_add]
  congr 2
  ring

end UV.OpticalCurrentCone
