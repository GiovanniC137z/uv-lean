import UV.OpticalEndpointArbitraryResult

/-! The precise inverse power in the moving-vacuum bound. Only the scalar and first-derivative spinor actions enter, both at heat time κr. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.MovingVacuum

set_option maxHeartbeats 1300000

open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge
open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth UV.SeamResummed
open Model Hopping Product
variable (M:Model false)

def rate (r:ℝ) : ℝ:=1+|r|^(-(5/2:ℝ))
def cost (p:M.Path):ℝ:=neutralRadialOccupation rate p

theorem rate_m : Measurable rate:=by unfold rate;fun_prop

theorem formula (p:M.Path):cost M p=∫ t in (0:ℝ)..M.T,1+(p.val t)^(-(5/2:ℝ)):=by
  unfold cost neutralRadialOccupation
  rw [intervalIntegral.integral_of_le M.ht.le,intervalIntegral.integral_of_le M.ht.le]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht=>?_)
  rw [rate,abs_of_pos (p.property _ (Ioc_subset_Icc_self ht))]

theorem rate_i (p:M.Path) :Integrable (fun t=>rate (p.val t)) M.slab:=by
  have h:ContinuousOn (fun t=>rate (p.val t)) (Icc 0 M.T):=by
    unfold rate
    exact continuousOn_const.add ((p.val.continuous.abs.continuousOn.rpow_const)
      fun t ht=>.inl (abs_pos.mpr (p.property _ ht).ne').ne')
  exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem above {r:ℝ} (h:r∈Ioc (0:ℝ) 1):M.E.rate r≤4*rate r:=by
  rw [M.E.rate_formula h.1,rate,abs_of_pos h.1]
  have b {s:ℝ} (a:s≤5/2):r^(-s)≤r^(-(5/2:ℝ)):=
    rpow_le_rpow_of_exponent_ge h.1 h.2 (neg_le_neg a)
  have j:(M.E.b:ℝ)≤1:=by rcases M.E.slots with k|k <;> norm_num [k]
  have p:M.E.α=1:=M.E.sub
  have q:M.E.γ=1:=M.E.close
  have i:M.E.detPower≤5/2:=by rw [Exponents.detPower,p];linarith
  have u:(M.E.b:ℝ)*M.E.α≤5/2:=by rw [p];linarith
  linarith [b i,b u,b (s:=M.E.γ) (by linarith),rpow_pos_of_pos h.1 (-(5/2:ℝ))]

theorem integral_rate (p:M.Path) (hp:M.inside p):M.B p≤4*cost M p:=by
  rw [cost,B,neutralRadialOccupation,neutralRadialOccupation,
    intervalIntegral.integral_of_le M.ht.le,intervalIntegral.integral_of_le M.ht.le,
    ←integral_const_mul]
  apply integral_mono_ae (M.demand_int p) ((rate_i M p).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have a:=Ioc_subset_Icc_self ht
  exact above M ⟨p.property _ a,hp _ a⟩


end UV.OpticalMoment.MovingVacuum
