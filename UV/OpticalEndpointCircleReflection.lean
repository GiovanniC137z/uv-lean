import UV.OpticalEndpointCircleSharing

/-! Reflection positivity of the normal path law for complex half-path functionals. A null reflected integral forces the actual conditional amplitude to vanish, including all pairings at the cut. -/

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

def reflected (f : M.half.History→ℂ) (q : M.History) :=
  f (M.segment false q) * conj (f (M.segment true q))

def conditional (f : M.History→ℂ) (a : Polar) := ∫ q,f q ∂M.outward a

theorem reflected_m {f : M.half.History→ℂ} (m : Measurable f) : Measurable (M.reflected f) :=
  (m.comp (M.segment_m false)).mul (continuous_star.measurable.comp (m.comp (M.segment_m true)))

theorem reflect_square {f : M.half.History→ℂ} (m : Measurable f)
    (i : Integrable (M.reflected f) M.geometry) :
    Integrable (fun a=>‖M.half.conditional f a‖^2) stationary ∧
    (∫ q,M.reflected f q ∂M.geometry)=
      ((∫ a,‖M.half.conditional f a‖^2 ∂stationary : ℝ):ℂ) := by
  let g (q : M.half.History × M.half.History) := f q.1 * conj (f q.2)
  let K := M.half.outward ×ₖ M.half.outward
  have mg : Measurable g :=
    (m.comp measurable_fst).mul (continuous_star.measurable.comp (m.comp measurable_snd))
  have e (a : Polar) : (∫ q,g q ∂K a) = ((‖M.half.conditional f a‖^2:ℝ):ℂ) := by
    unfold K g
    rw [Kernel.prod_apply,integral_prod_mul f (fun q=>conj (f q)),integral_conj,Complex.mul_conj,Complex.sq_norm]
    rfl
  have h : Integrable g (M.geometry.map M.twin) :=
    (integrable_map_measure mg.aestronglyMeasurable M.twin_m.aemeasurable).mpr i
  have j : Integrable g ((K ∘ₖ Kernel.const Unit stationary) ()) := by
    rw [←Measure.comp_eq_comp_const_apply]
    rwa [M.twin_law] at h
  have hj := j.integral_comp
  rw [Kernel.const_apply] at hj
  simp only [e] at hj
  constructor
  · simpa only [Complex.ofReal_re] using hj.re
  · change (∫ q,g (M.twin q) ∂M.geometry)=_
    rw [←integral_map M.twin_m.aemeasurable mg.aestronglyMeasurable,M.twin_law,
      Measure.comp_eq_comp_const_apply,Kernel.integral_comp j,Kernel.const_apply]
    simp only [e,integral_complex_ofReal]

theorem reflected_positive {f : M.half.History→ℂ} (m : Measurable f)
    (i : Integrable (M.reflected f) M.geometry) :
    0≤(∫ q,M.reflected f q ∂M.geometry).re ∧ (∫ q,M.reflected f q ∂M.geometry).im=0 := by
  rw [(M.reflect_square m i).2,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨integral_nonneg fun _=>sq_nonneg _,rfl⟩

theorem null_center {f : M.half.History→ℂ} (m : Measurable f)
    (i : Integrable (M.reflected f) M.geometry)
    (e : (∫ q,M.reflected f q ∂M.geometry).re=0) :
    ∀ᵐ a ∂stationary, M.half.conditional f a=0 := by
  obtain ⟨a,b⟩:=M.reflect_square m i
  rw [b,Complex.ofReal_re] at e
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) a).mp e] with x hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

theorem null_pairing {f : M.History→ℂ} (m : Measurable f)
    (h : ∀ᵐ a ∂stationary, M.conditional f a=0) {u : Polar→ℂ} (mu : Measurable u)
    (i : Integrable (fun q=>f q*u (M.endAt M.T q)) M.geometry) :
    (∫ q,f q*u (M.endAt M.T q) ∂M.geometry)=0 := by
  let g (p : Polar × M.History) := f p.2*u p.1
  have mg : Measurable g := (m.comp measurable_snd).mul (mu.comp measurable_fst)
  have mc : Measurable (fun q=>(M.endAt M.T q,q)) := (M.end_m _).prodMk measurable_id
  have hi : Integrable g (stationary ⊗ₘ M.outward) := by
    rw [M.center_law]
    exact (integrable_map_measure mg.aestronglyMeasurable mc.aemeasurable).mpr i
  change (∫ q,g (M.endAt M.T q,q) ∂M.geometry)=0
  rw [←integral_map mc.aemeasurable mg.aestronglyMeasurable,←M.center_law,
    Measure.integral_compProd hi]
  apply integral_eq_zero_of_ae
  filter_upwards [h] with a ha
  change (∫ q,f q*u a ∂M.outward a)=0
  rw [integral_mul_const,←show M.conditional f a=(∫ q,f q ∂M.outward a) from rfl,ha,zero_mul]

end Model

end UV.OpticalMoment
