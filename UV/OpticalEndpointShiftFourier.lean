import UV.OpticalEndpointShiftPorts

/-! All carrier frequencies at once. The multiplier can depend jointly on all the hopping times on the first side of the cut. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product
open UV.MovingChargedDepth
namespace Ports
variable {d:ℕ} {Ω:Type} [MeasurableSpace Ω]

abbrev Plane (d:ℕ) := Fin d→ℝ
def admission (P:Ports d) (W:Plane d→ℝ) (y:Plane d) :=
  (W y:ℂ)*∏ i,P.left i (y i)
def exitSide (P:Ports d) (y:Plane d) := ∏ i,P.right i (y i)
def transform (P:Ports d) (T:ℝ) (W:Plane d→ℝ) (ξ:Plane d) :=
  jointSeamAmplitude 0 T (P.admission W) (-ξ)*jointSeamAmplitude 0 T P.exitSide ξ /
    (((2*π)^d:ℝ):ℂ)

theorem transform_integral {P:Ports d} (p:P.valid) {T:ℝ} (ht:0<T)
    {W:Plane d→ℝ} (m:Measurable W) (h:∀ y,|W y|≤1) :
    Integrable (P.transform T W) ∧
    (∫ ξ,P.transform T W ξ)=
      ∫ y,P.admission W y*P.exitSide y ∂seamCubeMeasure d (times T) ∧
    (∫⁻ ξ,‖P.transform T W ξ‖ₑ)≤ENNReal.ofReal (P.cost T) := by
  choose A a using fun i=>(p.1 i).2
  choose B b using fun i=>(p.2 i).2
  obtain ⟨i,e,g⟩:=correlated_seam_closure ht P.left P.right
    (fun i=>(p.1 i).1) (fun i=>(p.2 i).1) A B a b W m h
  have c:0<(2*π)^d:=by positivity
  have u:Integrable (P.transform T W):=i.div_const _
  refine ⟨u,?_,?_⟩
  · unfold transform
    rw [integral_div]
    exact (congrArg (· / (((2*π)^d:ℝ):ℂ)) e).trans (mul_div_cancel_left₀ _ (by exact_mod_cast c.ne'))
  · rw [←ofReal_integral_norm_eq_lintegral_enorm u]
    apply ENNReal.ofReal_le_ofReal
    simp only [transform,norm_div,Complex.norm_real,Real.norm_of_nonneg c.le]
    rw [integral_div]
    exact (div_le_iff₀ c).mpr (g.trans_eq (mul_comm _ _))

theorem joint_wave_m (T:ℝ) {f:Ω→Plane d→ℂ} (m:Measurable (Function.uncurry f))
    {ξ:Ω→Plane d} (u:Measurable ξ) :
    Measurable (fun x=>jointSeamAmplitude 0 T (f x) (ξ x)) := by
  letI:IsFiniteMeasure (seamCubeMeasure d (times T)) :=
    inferInstanceAs (IsFiniteMeasure (Measure.pi (fun _:Fin d=>times T)))
  have b:Measurable (fun q:Ω × Plane d=>∏ i,UV.openingFourierWave (ξ q.1 i) (q.2 i)) := by
    apply Finset.measurable_prod
    intro i _
    unfold UV.openingFourierWave
    fun_prop
  exact ((m.mul b).stronglyMeasurable.integral_prod_right'
    (ν:=seamCubeMeasure d (times T))).measurable

theorem regular.fourier {P:Ω→Ports d} (p:regular P) (T:ℝ)
    {W:Ω→Plane d→ℝ} (m:Measurable (Function.uncurry W)) {ξ:Ω→Plane d} (h:Measurable ξ) :
    Measurable (fun x=>(P x).transform T (W x) (ξ x)) := by
  have a:Measurable (fun q:Ω × Plane d=>(P q.1).admission (W q.1) q.2) :=
    (Complex.measurable_ofReal.comp m).mul (Finset.measurable_prod _ fun i _=>
      (p.1 i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have b:Measurable (fun q:Ω × Plane d=>(P q.1).exitSide q.2) :=
    Finset.measurable_prod _ fun i _=>(p.2 i).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  exact ((joint_wave_m T (f:=fun x=>(P x).admission (W x)) a h.neg).mul
    (joint_wave_m T (f:=fun x=>(P x).exitSide) b h)).div_const _
end Ports

end Product

end UV.OpticalMoment
