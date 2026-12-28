import UV.ExchangeDepthChargeJet
import UV.ExchangeDepthStages
import UV.ExchangeDepthFullLog
import UV.ExchangeDepthGridWord
import UV.ExchangeDepthSineSource
import UV.ExchangeDepthLogFloor
import UV.ExchangeDepthCell
import UV.ExchangeDepthTimeVolume

/-! The switched two-pair obstruction. The hypotheses in Model are precisely positivity of the slab, box, heat scale and mass, and a nonzero integer shift. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open scoped RealInnerProductSpace
attribute [local instance] Real.fact_zero_lt_one
variable (M : Model)

def finiteOrders {Ω : Type} [MeasurableSpace Ω] (P : ChartLaw Ω) :=
  ∀ j n,Integrable (coefficient P j n) P.μ

def obstructionAt (j k : ℕ) :=
  electric j (critical j)=k ∧
  (∀ f,¬Integrable (coefficient (quad M (testWave M) f) j (critical j)) (crossLaw M.ht M.L)) ∧
  ∃ R>0, ∃ C>0, ∀ f : Bool,
    (∀ n : ℕ, ENNReal.ofReal (C*Real.log (R/radius R n)) ≤
      ∫⁻ q in truncated M.T R n,coeffSize M f j q ∂crossLaw M.ht M.L) ∧
    (∫⁻ q in contractible M.T,coeffSize M f j q ∂crossLaw M.ht M.L)=⊤

theorem order_loss {j k : ℕ} (hj : Even j) (e : electric j (critical j)=k) :
    obstructionAt M j k :=
  ⟨e,fun f => coefficient_diverges _ hj (quad_infinite M f j),logarithmic M hj⟩

theorem finite_sectors (B : SlabProbe M.T) :
    finiteOrders (single M B) ∧ finiteOrders (independent (single M B)) ∧
    ∀ S,finiteOrders (retrace M B S) :=
  ⟨coefficient_int _ (single_full M B),coefficient_int _ (lower_full M B),
    fun S => coefficient_int _ (retrace_full M B S)⟩

theorem two_pair_source :
    ContDiff ℝ ∞ (smoothWave M) ∧ 0<‖momentum M‖ ∧
    ‖((unitMode M).polarization : Spatial)‖=1 ∧
    (∀ q,⟪momentum M,smoothWave M q⟫=0) ∧
    (∀ t : Icc (0:ℝ) M.T,∀ x,testWave M (t,probePoint M.L x)=smoothWave M (t,x)) ∧
    ContDiff ℝ ∞ (sourceTime M) ∧ HasCompactSupport (sourceTime M) ∧
    ∀ t : Icc (0:ℝ) M.T,
      (∫ v,exp (-(‖momentum M‖*|(t:ℝ)-v|))*sourceTime M v/(2*‖momentum M‖))=1 := by
  obtain ⟨c,p,u,a,_⟩ := smooth_data M
  exact ⟨c,p,u,a,smooth_slab M,(compact_source M).1,(compact_source M).2,source_shift M⟩

theorem seam_uv_two_pair :
    obstructionAt M 0 110 ∧ obstructionAt M 2 120 ∧
    Tendsto (vacuumDifference M) (𝓝[>] 0) atTop ∧
    Tendsto (responseDifference M) (𝓝[>] 0) atBot ∧
    ∃ μ,common μ ∧ ∀ θ, ¬Peano 55 (vacuum M μ θ) ∧ ¬Peano 60 (response M μ θ) ∧
      ¬twoSided 110 (electricVac M μ θ) ∧ ¬twoSided 120 (electricResponse M μ θ) := by
  obtain ⟨μ,hμ⟩ := field_exists
  exact ⟨order_loss M ⟨0,rfl⟩ rfl,order_loss M ⟨1,rfl⟩ rfl,
    vacuum_order M,response_order M,μ,hμ,fun θ => ⟨vacuum_jet M μ θ hμ,response_jet M μ θ hμ,charge_obstruction M μ θ hμ⟩⟩

end UV.BandExchange
