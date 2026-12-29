import UV.MovingVacuumPowerRate

/-! Use the existing centrifugal estimate at exponent 5/2. The reference profile and slab are unchanged, independently of the hopping or the chosen spin slots. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.MovingVacuum

set_option maxHeartbeats 1300000

open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge
open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth UV.SeamResummed
open Model Hopping Product
variable (M:Model false)

open private UV.OpticalPairVolume.path_occupation_measurable from UV.NeutralTipCellCoulombForm

theorem cost_m: Measurable (cost M):=
  UV.OpticalPairVolume.path_occupation_measurable M.ht.le rate_m

def upper:Model false:={M with
  E:=⟨1,.inr rfl,1,1,zero_lt_one,zero_lt_one,rfl,rfl⟩}

theorem below {r:ℝ} (h:r∈Ioc (0:ℝ) 1):rate r≤(upper M).E.rate r:=by
  rw [rate,abs_of_pos h.1]
  exact (upper M).E.dominates h.1 h.2 (by norm_num [upper,Exponents.detPower])

theorem cost_le (p:M.Path) (hp:M.inside p):cost M p≤(upper M).B p:=by
  rw [cost,B,neutralRadialOccupation,neutralRadialOccupation,
    intervalIntegral.integral_of_le M.ht.le,intervalIntegral.integral_of_le (upper M).ht.le]
  apply integral_mono_ae (rate_i M p) ((upper M).demand_int p)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have a:=Ioc_subset_Icc_self ht
  exact below M ⟨p.property _ a,hp _ a⟩

variable {j:Gap.Sector} {a:Free j} (f:Hopping.Profile a)

theorem exponential {A:ℝ} (h:0≤A):
    Integrable (fun p=>exp (A*cost M p)) (f.charged M.ht):=by
  refine ((upper M).charge_exp f A).mono' ((cost_m M).const_mul A).exp.aestronglyMeasurable ?_
  filter_upwards [M.charged_wall f] with p hp
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (cost_le M p hp) h)

theorem moments {A:ℝ} (h:0≤A) (n:ℕ):
    Integrable (fun p=>exp (A*cost M p)^n) (f.charged M.ht):=by
  have t:=exponential M f (A:=n*A) (by positivity)
  simpa only [mul_assoc,Real.exp_nat_mul] using t


end UV.OpticalMoment.MovingVacuum
