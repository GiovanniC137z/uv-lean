import UV.OpticalEndpointInfiniteMinimum

/-! The transverse line before spatial integration. The absolute frequency integral for arbitrary visit times gives the first high-momentum summand with constant 4π/a². -/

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


open ContinuousLoop

def transverseWave (r k t ν : ℝ) :=
  ((M.weightedEnd r k*twoBandFrequencyBound k ν:ℝ):ℂ)*UV.openingFourierWave ν t

theorem weighted_nn {r : ℝ} (hr : 0<r) (k : ℝ) : 0≤M.weightedEnd r k :=
  mul_nonneg (M.pulse_pos hr).le (exp_nonneg _)

theorem transverse_exact {r s k : ℝ} (hr : 0<r) (hs : 0<s) (hk : 0<k) (t u : ℝ) :
    let f:=fun ν=>‖M.transverseWave r k t ν * conj (M.transverseWave s k u ν)‖
    Integrable f ∧ (∫ ν,f ν)=M.weightedEnd r k*M.weightedEnd s k*(π/k) := by
  intro f
  have e : f=fun ν=>M.weightedEnd r k*M.weightedEnd s k*twoBandFrequencyBound k ν^2 := by
    funext ν
    have h : 0≤twoBandFrequencyBound k ν:=inv_nonneg.mpr (sqrt_nonneg _)
    simp only [f,transverseWave,norm_mul,Complex.norm_conj,UV.opening_fourier_wave_norm,
      mul_one,Complex.norm_real,Real.norm_of_nonneg (M.weighted_nn hr _),
      Real.norm_of_nonneg (M.weighted_nn hs _),Real.norm_of_nonneg h]
    ring
  obtain ⟨a,b⟩:=twoBand_frequency_integral hk
  rw [e]
  exact ⟨a.const_mul _,by rw [integral_const_mul,b]⟩

theorem transverse_display {p : M.Path} (hp : M.inside p) {d : ℝ} (m : M.lowerLength p d)
    {t u : ℝ} (ht : t∈Icc (0:ℝ) M.T) (hu : u∈Icc (0:ℝ) M.T) {k : ℝ} (hk : 1<k) :
    let f:=fun ν=>‖M.transverseWave (p.val t) k t ν * conj (M.transverseWave (p.val u) k u ν)‖
    Integrable f ∧ (∫ ν,f ν)≤(4*π/M.a^2)*k⁻¹^3*exp (-(d*k)) := by
  intro f
  have h:=one_pos.trans hk
  have x:=M.inside_point hp ht
  have y:=M.inside_point hp hu
  have a:=M.ha
  obtain ⟨i,e⟩:=M.transverse_exact x.1 y.1 h t u
  refine ⟨i,e.le.trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (M.end_comparison x h (m.2.1 t ht))
    (M.end_comparison y h (m.2.1 u hu)) (M.weighted_nn y.1 k) (by positivity))
      (by positivity : 0≤π/k)).trans_eq ?_
  rw [mul_mul_mul_comm,←exp_add,show -(d*k/2) + -(d*k/2)= -(d*k) by ring]
  field_simp
  norm_num

end Model

end UV.OpticalMoment
