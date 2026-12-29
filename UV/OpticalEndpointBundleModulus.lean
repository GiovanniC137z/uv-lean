import UV.OpticalEndpointBundleAperture

/-! A continuous extension by endpoint values of the measured scalar wave on the actual path. The estimated primitive includes all motion during its interval. -/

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


open Hopping Hopping.Window Gap Magnetic

variable (p:M.Path) (hp:M.inside p)

include hp in
theorem tip_low : least p≤1 := by
  exact (M.timeSlots.bottom p (M.clip_in 0)).trans (hp _ (M.clip_in 0))

def attenuated (k:Site) (t:ℝ) : ℂ :=
  ↑(exp (-(M.aperture p (M.clip t)*‖M.momentum k‖)))

include hp in
theorem attenuated_le (k:Site) (t:ℝ) :
    ‖M.attenuated p k t‖≤M.timeSlots.waveLimit p k := by
  refine le_trans ?_ (M.timeSlots.wave_le p k t)
  change ‖(exp (-(M.width (p.val (M.clip t))*‖M.momentum k‖)):ℂ)‖≤
    ‖(exp (-(M.a*p.val (M.clip t)*‖M.momentum k‖)):ℂ)‖
  simp only [Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _)]
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (M.width_low (p.property _ (M.clip_in t)) (hp _ (M.clip_in t))) (norm_nonneg _)))

include hp in
theorem attenuated_change (h:Gap.envelope p≠⊤) (k:Site)
    {s t:ℝ} (u:s∈Icc 0 M.T) (v:t∈Icc 0 M.T) (o:s≤t)
    {n:ℕ} (l:t-s≤step M.T n) :
    ‖M.attenuated p k s-M.attenuated p k t‖≤M.timeSlots.waveLimit p k*shrink^n := by
  have g:=two_cells h u v o l
  have hp':=least_pos M.ht p
  have h':=M.tip_low p hp
  let x:=‖M.momentum k‖
  have d:0≤x:=norm_nonneg _
  rw [attenuated,attenuated,M.clip_self u,M.clip_self v,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  have q:|exp (-(M.width (p.val s)*x))-exp (-(M.width (p.val t)*x))|≤
      2*peak p*exp (-(M.a*least p/2*x))*|p.val s-p.val t|:=by
    rcases le_total (p.val s) (p.val t) with a|a
    · exact M.cap_change hp' (M.timeSlots.bottom p u) a h' d
    · rw [abs_sub_comm,abs_sub_comm (p.val s)]
      exact M.cap_change hp' (M.timeSlots.bottom p v) a h' d
  have r:=peak_pos M.ht p
  refine q.trans ((mul_le_mul_of_nonneg_left g (by positivity)).trans ?_)
  rw [show 2*peak p*exp (-(M.a*least p/2*x))*(holder p*shrink^n)=
    (2*peak p*holder p*exp (-(M.a*least p/2*x)))*shrink^n by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (exp_nonneg _)) (pow_nonneg shrink_pos.le _)

def opticalWindow (hp:M.inside p) (h:Gap.envelope p≠⊤) (k:Site) : Window.Data M.T where
  f:=M.attenuated p k
  c:=by
    unfold attenuated aperture width clip
    have c:=p.val.continuous
    have u:=M.E.hg
    fun_prop (disch:=positivity)
  B:=M.timeSlots.waveLimit p k
  b:=M.attenuated_le p hp k
  modSq:=by
    intro n t ht
    have a:0<delta M.T n:=(narrow M.ht n).1
    have b:0≤t:=ht.1
    have d:M.clip (t+delta M.T n)≤t+delta M.T n:=by
      unfold clip
      rw [max_eq_right (by linarith)]
      exact min_le_right _ _
    have r:t≤M.clip (t+delta M.T n) := le_min ht.2
      (le_trans (by linarith : t≤t+delta M.T n) (le_max_right _ _))
    have z:=M.attenuated_change p hp h k ht (M.clip_in _) r
      (show M.clip (t+delta M.T n)-t≤step M.T (9*n) by rw [←small_step];linarith)
    rw [show M.attenuated p k (M.clip (t+delta M.T n))=M.attenuated p k (t+delta M.T n) by
      simp only [attenuated,M.clip_self (M.clip_in _)]] at z
    rw [←reduction,←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) z 2


theorem optical_end (h:Gap.envelope p≠⊤) (z:Photon) {t:ℝ} (a:t∈Icc 0 M.T) :
    M.primitive p t z=intervalAmplitude 0 t (M.opticalWindow p hp h z.1).f z.2 := by
  unfold primitive scalarEnd intervalAmplitude
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le a.1]
  intro s hs
  have u:s∈Icc 0 M.T:=⟨hs.1,hs.2.trans a.2⟩
  simp only [opticalWindow,attenuated,M.clip_self u,neg_mul]

end Model

end UV.OpticalMoment
