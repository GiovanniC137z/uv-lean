import UV.CriticalWilsonPartition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The moving tip integral with any exponent greater than −1, including the negative exponents needed on the second derivative. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open scoped Asymptotics
open private UV.HeatLinkDeterminant.segment UV.HeatLinkDeterminant.cutoff from UV.ChordChargeWindow
local notation "ν" => (volume:Measure DepthPoint)
variable {ρ z C e:ℝ}

def tip (z y:ℝ) (t:DepthPoint):= (Ioc 0 y).indicator (fun r:ℝ=>r^z) t.val

theorem tip_int (hz:-1<z) (y:ℝ): Integrable (tip z y) ν:=by
  exact (integrableOn_iff_comap_subtypeVal (f:=(Ioc 0 y).indicator (fun r:ℝ=>r^z))
    measurableSet_Ioc).mp (((integrableOn_iff_comap_subtypeVal
      (f:=fun r:ℝ=>r^z) measurableSet_Ioc).mpr (Chords.radial_integrable hz)).indicator measurableSet_Ioc)

theorem tip_value (hz:-1<z) {y:ℝ} (b:0≤y) (u:y≤1):
    (∫ t:DepthPoint,tip z y t)=y^(z+1)/(z+1):=by
  have l:Ioc (0:ℝ) y⊆Ioc (0:ℝ) 1:=fun _ h=>⟨h.1,h.2.trans u⟩
  unfold tip
  rw [integral_subtype measurableSet_Ioc ((Ioc 0 y).indicator (fun r:ℝ=>r^z)),
     setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right l,
     ←intervalIntegral.integral_of_le b,integral_rpow (Or.inl hz),Real.zero_rpow (by linarith:z+1≠0),sub_zero]

def debt (N:ℕ) (z ρ C e:ℝ) (t:DepthPoint):=
  |e|^(N+1)*(C*t.val^z)+(N+2:ℝ)*C*tip z (|e|^(1/ρ)) t

theorem debt_int (hz:-1<z) (N:ℕ) (ρ C e:ℝ):Integrable (debt N z ρ C e) ν:=
  (((Chords.radial_integrable hz).const_mul C).const_mul _).add ((tip_int hz _).const_mul _)

theorem debt_value (hz:-1<z) (a:0<ρ) (h:|e|≤1) (N:ℕ) (C:ℝ):
    (∫ t:DepthPoint,debt N z ρ C e t)=
      C/(z+1)*|e|^(N+1)+(N+2:ℝ)*(C/(z+1))*|e|^((z+1)/ρ):=by
  have t:0≤|e|^(1/ρ):=by positivity
  have b:=rpow_le_one (abs_nonneg e) h (show 0≤1/ρ by positivity)
  have m:(∫ t:DepthPoint,t.val^z)=1/(z+1):=by
    have e:(fun t:DepthPoint=>t.val^z)=tip z 1:=funext fun t=>(indicator_of_mem t.property (fun r:ℝ=>r^z)).symm
    rw [e,tip_value hz zero_le_one le_rfl,one_rpow]
  unfold debt
  rw [integral_add (((Chords.radial_integrable hz).const_mul C).const_mul _)
    ((tip_int hz _).const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,m,
    tip_value hz t b,←rpow_mul (abs_nonneg e),show 1/ρ*(z+1)=(z+1)/ρ by ring]
  ring


end UV.CriticalWilson
