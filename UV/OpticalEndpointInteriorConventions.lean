import UV.OpticalEndpointOrderedResult

/-! The scalar neutral model has precisely the stated exponents. The heat lapse and the Maxwell readout length are different functions on the same radial path. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


def neutralRange (α γ : ℝ) (ha : 0<α) (hl : α<4/3) (hg : 0<γ) (hc : γ≤α/2) :
    Exponents where
  α := α
  γ := γ
  b := 0
  slots := Or.inl rfl
  ha := ha
  hg := hg
  close := hc
  sub := by simp;linarith

theorem neutral_parameters (hb : M.E.b=0) :
    0<M.E.α ∧ M.E.α<4/3 ∧ 0<M.E.γ ∧ M.E.γ≤M.E.α/2 := by
  refine ⟨M.E.ha,?_,M.E.hg,M.E.close⟩
  have a:=M.E.sub
  simp [hb] at a
  linarith

theorem neutral_lapse (p : M.Path) {t : ℝ} (h : t∈Icc 0 M.T) :
    M.lapseAt p t^2=M.κ*p.val t^M.E.α ∧ M.aperture p t=M.a*p.val t^M.E.γ ∧
    ∀ k, M.fixedSymbol p k t=(M.g*exp (-(M.κ*p.val t^M.E.α)*‖M.momentum k‖^2):ℝ) := by
  have e := p.property t h
  have v : M.lapseAt p t^2=M.κ*p.val t^M.E.α := by
    rw [lapseAt,M.clip_self h,M.spread_sq,pulse,abs_of_pos e,←Real.rpow_mul_natCast e.le]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num: (2:ℝ)≠0)]
  refine ⟨v,by rw [aperture,width,abs_of_pos e],fun k=>?_⟩
  rw [fixedSymbol,modeGauss,v,neg_mul,Complex.ofReal_mul]

end Model

end UV.OpticalMoment
