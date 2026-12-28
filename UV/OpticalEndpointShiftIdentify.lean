import UV.OpticalEndpointShiftCharacter

/-! The common-reference split is an identity for the actual creation and adjoint factors on one polar path. The signed net shift is read at the terminal point. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


variable {ι:Type} [Fintype ι]

def wordFactor (p:M.Path) (D:BundleGap) (k:D.Sector) (σ:ι→ℤ) (τ:ι→ℝ) :=
  angularWordWeight (D.freq k.val) D.lower M.T D.jump σ (fun i (_:Unit)=>τ i) p.val ()

theorem word_range (p:M.Path) (D:BundleGap) (k:D.Sector) (σ:ι→ℤ) (τ:ι→ℝ) :
    Integrable (angularWordCost (D.freq k.val) D.lower D.jump σ
      (fun i (_:Unit)=>τ i) p.val ()) M.slab ∧
    0<M.wordFactor p D k σ τ ∧ M.wordFactor p D k σ τ≤1 := by
  obtain ⟨_,_,e,u⟩:=Gap.least_attained M.ht p
  exact (angular_word_weight (D.freq k.val) D.jump σ
    (τ:=fun i (_:Unit)=>τ i) (fun _=>measurable_const) p.val.continuous.measurable
    (Gap.least_pos M.ht p) (fun t ht=>e.trans_le (u t (Ioc_subset_Icc_self ht)))
    D.pos k.property).2 ()

def penalty (D:BundleGap) (p:M.Path) := exp (-(D.lower^2*M.clock p M.T))

theorem bundle_word (p:M.Path) (θ:Theta) (D:BundleGap) (k:D.Sector) (σ:ι→ℤ)
    (τ:ι→ℝ) (h:∀ i,τ i∈Icc (0:ℝ) M.T) :
    (∫ z,M.winding (D.freq k.val) (M.plant p z θ)*
        ∏ i,M.shift (D.jump*σ i) (M.plant p z θ) (τ i) ∂noise)=
    fourier (D.jump*∑ i,σ i) θ*(M.penalty D p*M.wordFactor p D k σ τ:ℝ) := by
  rw [M.ordered_marks p θ D k σ τ h]
  apply congrArg (fourier (D.jump*∑ i,σ i) θ*·)
  apply congrArg Complex.ofReal
  have i : Integrable (fun t=>D.lower^2*(p.val t)⁻¹^8) M.slab :=
    ((M.speed p).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
  rw [wordFactor,angularWordWeight,penalty,←exp_add,←neg_add,clock,
    intervalIntegral.integral_of_le M.ht.le,←integral_const_mul,←integral_add i
      (M.word_range p D k σ τ).1]
  congr 2
  apply integral_congr_ae
  filter_upwards with t
  rw [angularWordCost,inv_pow]
  ring

end Model

end UV.OpticalMoment
