import UV.RelativisticFlightTowerGrade

/-! No nonzero vector has one onsite sign and only the opposite interacting sign. This will prevent charge or momentum drift in the filled vacuum. -/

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

theorem transverse (v:D.Space) (d:Bool) (h:∀ i,hole i≠d→⟪D.onsite i,v⟫=0)
    (k:∀ j,D.filled M x j=d→⟪D.modes M x j,v⟫=0):v=0:=by
  have u:D.grade v=(polarity d:ℂ) • v:=by
    apply basis_ext D.onsite
    intro i
    rw [D.graded,inner_smul_right]
    by_cases a:hole i=d
    · rw [a]
    rw [h i a,mul_zero,mul_zero]
  have neg:polarity d*⟪v,D.inverse M x v⟫.re≤0:=by
    apply hasSum_le_of_sum_le ((((D.modes M x).hasSum_inner_mul_inner v
      (D.inverse M x v)).mapL Complex.reCLM).mul_left _)
    intro s
    refine Finset.sum_nonpos fun j _=>?_
    simp only [Complex.reCLM_apply]
    rw [D.inv_at,mul_left_comm,Complex.re_ofReal_mul,←inner_conj_symm (D.modes M x j),
      Complex.mul_conj,Complex.ofReal_re,←mul_assoc]
    by_cases hj:D.filled M x j=d
    · simp [←inner_conj_symm v,k j hj]
    apply mul_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
    cases d
    · have b:D.band M x j<0:=by simpa [filled] using hj
      simpa [polarity] using b.le
    have b:0≤D.band M x j:=by simpa [filled] using hj
    simpa [polarity] using b
  have e:=D.cost M x _ _ (D.applied M x v)
  rw [D.switch,u,inner_smul_right,Complex.re_ofReal_mul,←inner_conj_symm (D.inverse M x v),
    Complex.conj_re] at e
  by_contra hh
  have w:D.inverse M x v≠0:=(map_ne_zero_iff _ (D.inv_faithful M x)).mpr hh
  exact (not_lt_of_ge (e.trans neg)) (mul_pos (limit_pos M x) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr w)))

end Hop
end Tower
end Model
end UV.OpticalMoment
