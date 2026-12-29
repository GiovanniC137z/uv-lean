import UV.RelativisticFlightTowerCompact
import UV.RelativisticFlightTowerGreen
import UV.RelativisticFlightTowerWeigh

/-! Compactness is proved at fixed spatial momentum only. Resolvent columns are bounded by the onsite inverse energies, with both hopping signs included. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Hop
variable (D:Hop) (M:Model) (x:S)

theorem compact:IsCompactOperator (D.inverse M x):=by
  let c:=√(2*D.sizeBound*Grid.shell 4 x)
  have bound (i:Label):‖D.mix x (D.onsite i)‖≤c:=
    Real.le_sqrt_of_sq_le (( (D.mix_sum x).1.le_tsum i (fun _ _=>sq_nonneg _)).trans
      (D.mix_sum x).2)
  let B:=1+(limit M x)⁻¹*c
  apply compact_columns D.onsite
  apply ((D.inverse_sums M x).mul_left (B^2)).of_nonneg_of_le (fun _=>sq_nonneg _)
  intro i
  rw [←mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [←div_eq_mul_inv,le_div_iff₀ (abs_pos.mpr (D.signed_nonzero M x i)),mul_comm,
    ←Real.norm_eq_abs,←Complex.norm_real,←norm_smul,D.shift]
  apply (norm_sub_le ..).trans
  rw [D.onsite.orthonormal.norm_eq_one]
  exact add_le_add le_rfl ((D.inv_bound M x _).trans (mul_le_mul_of_nonneg_left (bound i)
    (inv_nonneg.mpr (limit_pos M x).le)))

theorem spectrum:∃ (I:Type) (b:HilbertBasis I ℂ D.Space) (val:I→ℝ),
    ∀ i,D.domain M x (b i) ((val i:ℂ) • b i) ∧ limit M x≤|val i|:=by
  obtain ⟨I,b,r,h⟩:=UV.ThermalPair.compact_complex_eigenbasis _ (D.compact M x)
    (D.inv_symmetric M x)
  refine ⟨I,b,fun i=>(r i).re⁻¹,fun i=>?_⟩
  have u:b i≠0:=b.orthonormal.ne_zero i
  have z:r i≠0:=by
    intro e
    have g:=h i
    rw [e,zero_smul,←map_zero (D.inverse M x)] at g
    exact u (D.inv_faithful M x g)
  have v:((r i).re:ℂ)=r i:=RCLike.conj_eq_iff_re.mp
    ((D.inv_symmetric M x).conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr (h i),u⟩))
  constructor
  · rw [D.inv_equiv,map_smul,h,Complex.ofReal_inv,v,inv_smul_smul₀ z]
  have t:=D.inv_bound M x (b i)
  rw [h,norm_smul,b.orthonormal.norm_eq_one,mul_one,mul_one,←v,Complex.norm_real,Real.norm_eq_abs] at t
  rw [abs_inv]
  refine le_trans (inv_inv (limit M x)).symm.le ?_
  exact inv_anti₀ (abs_pos.mpr (by intro a; rw [a,Complex.ofReal_zero] at v;exact z v.symm))
    t

end Hop
end Tower
end Model
end UV.OpticalMoment
