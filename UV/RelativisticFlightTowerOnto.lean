import UV.RelativisticFlightTowerDomain

/-! Solvability and the sharp bound for the two-slot inverse, in the actual weighted Hilbert coordinates of the heat matrix. -/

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

theorem solve (f:D.Space):
    ∃ u:D.Space,D.domain M x u f ∧ ‖u‖≤(limit M x)⁻¹*‖f‖:=by
  let freq:=(D.rates M x).speed
  have z:|(0:ℝ)|<limit M x:=by rw [abs_zero];exact limit_pos M x
  obtain ⟨⟨u,v⟩,⟨a,b⟩,_⟩:=MassTower.diagonal_gap D.C.ν freq (measurable_of_countable _)
    z (D.gap M x) (D.bare x) f.fst f.snd
  have j:=MassTower.inverse_gap_bound D.C.ν freq z (D.gap M x) (D.bare x)
    u v f.fst f.snd a b
  refine ⟨WithLp.toLp 2 (u,v),?_,?_⟩
  · simp only [sub_zero,add_zero] at a b
    rintro (i|i)
    · rw [D.onsite_at,atom,D.plus_read,D.plus_read,WithLp.sub_fst,D.C.coe_basis,D.C.read,D.C.read]
      change _*(f.fst-D.bare x v) i=(freq i:ℂ)*(_*u i)
      rw [D.C.all_levels (Lp.coeFn_sub f.fst (D.bare x v)) i,Pi.sub_apply,←D.C.all_levels a i]
      ring
    rw [D.onsite_at,atom,D.minus_read,D.minus_read,WithLp.sub_snd,D.C.coe_basis,D.C.read,D.C.read]
    change _*(f.snd-(D.bare x).adjoint u) i=((-freq i:ℝ):ℂ)*(_*v i)
    rw [D.C.all_levels (Lp.coeFn_sub f.snd ((D.bare x).adjoint u)) i,Pi.sub_apply,
      ←D.C.all_levels b i,Complex.ofReal_neg]
    ring
  rw [inv_mul_eq_div,le_div_iff₀ (limit_pos M x),mul_comm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  rwa [abs_zero,sub_zero] at j

theorem unique_input {u v f:D.Space} (a:D.domain M x u f) (b:D.domain M x v f):u=v:=by
  apply ext_inner_right ℂ
  intro w
  obtain ⟨y,h,_⟩:=D.solve M x w
  exact (D.symmetry M x a h).symm.trans (D.symmetry M x b h)

end Hop
end Tower
end Model
end UV.OpticalMoment
