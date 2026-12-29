import UV.PhotonLimitWeight

/-! Each free L² observable has a canonical realization under the interacting probability. The variance uses exactly the ordinary normalized vacuum expectation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
namespace Weight
variable (W:Weight μ)


def test:Lp ℝ 2 μ→ₗ[ℝ] W.law.H where
  toFun x:=(W.lp x).toLp _
  map_add' x y:=by
    apply Lp.ext
    refine (W.lp (x+y)).coeFn_toLp.trans (EventuallyEq.trans
      (W.ac.ae_le (Lp.coeFn_add x y)) (EventuallyEq.trans ?_ (Lp.coeFn_add ..).symm))
    filter_upwards [(W.lp x).coeFn_toLp,(W.lp y).coeFn_toLp] with i a b
    rw [Pi.add_apply,Pi.add_apply,a,b]
  map_smul' c x:=by
    apply Lp.ext
    refine (W.lp (c • x)).coeFn_toLp.trans (EventuallyEq.trans
      (W.ac.ae_le (Lp.coeFn_smul c x)) (EventuallyEq.trans ?_ (Lp.coeFn_smul ..).symm))
    filter_upwards [(W.lp x).coeFn_toLp] with i a
    rw [Pi.smul_apply,Pi.smul_apply,a];rfl

theorem test_ae (x:Lp ℝ 2 μ):
    (W.test x:Ω→ℝ)=ᵐ[W.lawMeasure] ⇑x:=(W.lp x).coeFn_toLp

theorem expect (x:Lp ℝ 2 μ):
    W.law.mean (W.test x)=testMoment μ W.f x 1/W.mass:=by
  change (∫ a,W.test x a ∂W.lawMeasure)=_
  rw [integral_congr_ae (W.test_ae x),W.integral]
  simp only [testMoment,pow_one]

theorem squared (x:Lp ℝ 2 μ):
    ‖W.test x‖^2=testMoment μ W.f x 2/W.mass:=by
  rw [W.law.l2]
  refine Eq.trans ?_ (W.integral (fun i=>x i^2))
  exact integral_congr_ae ((W.test_ae x).mono fun _ e=>congrArg (·^2) e)

theorem connected (x:Lp ℝ 2 μ):
    ‖W.test x‖^2-W.law.mean (W.test x)^2=SlabPhoton.variance μ W.f x:=by
  rw [W.expect,W.squared,SlabPhoton.variance,test_at_zero];rfl

theorem characteristic (x:Lp ℝ 2 μ):
    W.law.weyl (W.test x)=(∫ i,Vacuum.character (x i)*W.f i ∂μ)/(W.mass:ℂ):=by
  refine Eq.trans ?_ (W.complex_integral (fun i=>Vacuum.character (x i)))
  exact integral_congr_ae ((W.test_ae x).mono fun _ e=>congrArg _ e)

end Weight
end UV.PhotonLimit
