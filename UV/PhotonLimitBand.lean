import UV.PhotonLimitNoConstant

/-! The spectral conclusion for one spatial momentum, with no assumption of unit total mass. The Maxwell band holds for every relative width. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral


open UV.PhotonBand

def Spectrum (F:ℝ→ℝ) (k δ:ℝ):Prop:=
  ∃ μ:Measure ℝ,IsFiniteMeasure μ ∧ (∀ᵐ E ∂μ,0<E) ∧
    (∀ t:ℝ,0≤t→lap μ t=F t) ∧
    (∀ᵐ z ∂squared μ,0≤z) ∧ Comparison (squared μ) k δ ∧
    ENNReal.ofReal (1/(1+δ))≤squared μ univ ∧ squared μ univ≤ENNReal.ofReal (1/(1-δ)) ∧
    (∀ η:ℝ,0<η→(squared μ {z|η≤|z/k^2-1|}).toReal ≤
      (2+η)*(3+η)/η^2*(6*δ/(1-δ^2))) ∧
    (δ<1/73→0<squared μ (Iio (2*k^2)))

theorem Mode.spectrum {F:ℝ→ℝ} {k δ:ℝ} (h:Mode F k δ):Spectrum F k δ:=by
  obtain ⟨μ,l,s,e⟩:=represent h.hank h.at_zero h.con
  have r:=h.stieltjes μ s e
  have u:=supported μ
  have v:=total_weight _ u h.nn r
  exact ⟨μ,l,h.positive_energy μ s e,e,u,r,v.1,v.2,
    fun _ b=>bulk_band _ h.pos b u h.nn h.small r,fun a=>soft_weight _ h.pos u h.nn a r⟩

end Spectral
end UV.PhotonLimit
