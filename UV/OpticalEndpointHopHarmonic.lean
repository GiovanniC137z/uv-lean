import UV.OpticalEndpointHopMaxRadius
import UV.OpticalEndpointHopString

/-! The actual moving depth readout has a uniform temporal modulus. The half-depth slack absorbs the spatial derivative before torus summation. -/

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
variable (M : Model false)
open Hopping
open Hopping.Window Gap

def peakPrice (p:M.Path) := 1+2*peak p*holder p

theorem peakPrice_one (p:M.Path) : 1≤M.peakPrice p :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num)
    (peak_pos M.ht p).le) (holder_nn p))

theorem bottom (p:M.Path) {t:ℝ} (ht:t∈Icc 0 M.T) : least p≤p.val t := by
  obtain ⟨u,_,h,v⟩:=least_attained M.ht p
  exact h.trans_le (v _ ht)

def wave (p:M.Path) (k:Site) (t:ℝ) : ℂ :=
  ↑(exp (-(M.a*p.val (M.clip t)*‖M.momentum k‖)))

def waveLimit (p:M.Path) (k:Site) :=
  M.peakPrice p*exp (-(M.a*least p/2*‖M.momentum k‖))

theorem wave_le (p:M.Path) (k:Site) (t:ℝ) : ‖M.wave p k t‖≤M.waveLimit p k := by
  rw [wave,Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _)]
  refine le_trans ?_ (le_mul_of_one_le_left (exp_nonneg _) (M.peakPrice_one p))
  apply exp_le_exp.mpr
  apply neg_le_neg
  exact mul_le_mul_of_nonneg_right ((half_le_self (mul_nonneg M.ha.le
    (least_pos M.ht p).le)).trans (mul_le_mul_of_nonneg_left (M.bottom p (M.clip_in t))
      M.ha.le)) (norm_nonneg _)

theorem wave_change (p:M.Path) (h:Gap.envelope p≠⊤) (k:Site)
    {s t:ℝ} (u:s∈Icc 0 M.T) (v:t∈Icc 0 M.T) (o:s≤t)
    {n:ℕ} (l:t-s≤step M.T n) :
    ‖M.wave p k s-M.wave p k t‖≤M.waveLimit p k*shrink^n := by
  have g:=two_cells h u v o l
  let x:=‖M.momentum k‖
  have hX:0≤x:=norm_nonneg _
  let A:=M.a*least p
  have ha:=M.ha
  have hp:=least_pos M.ht p
  have hA:0<A:=mul_pos ha hp
  have b (y:ℝ) (hy:y∈Icc 0 M.T) : A*x≤M.a*p.val y*x:=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (M.bottom p hy) ha.le) hX
  rw [wave,wave,M.clip_self u,M.clip_self v,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  refine (exp_change (b _ u) (b _ v)).trans ?_
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul,abs_of_pos ha,abs_of_nonneg hX]
  have d:=holder_nn p
  have e:=shrink_pos
  calc
    _ ≤ exp (-(A*x))*(M.a*(holder p*shrink^n)*x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left g ha.le) hX) (exp_nonneg _)
    _ = exp (-(A*x))*x*(M.a*holder p*shrink^n) := by ring
    _ ≤ 2*A⁻¹*exp (-(A/2*x))*(M.a*holder p*shrink^n) :=
      mul_le_mul_of_nonneg_right (absorb_frequency hA) (by positivity)
    _ = 2*peak p*holder p*exp (-(A/2*x))*shrink^n := by unfold A peak; field_simp
    _ ≤ M.waveLimit p k*shrink^n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_nonneg _)

def carrierWindow (p:M.Path) (h:Gap.envelope p≠⊤) (k:Site) : Window.Data M.T where
  f:=M.wave p k
  c:=by
    unfold wave clip
    have c:=p.val.continuous
    fun_prop
  B:=M.waveLimit p k
  b:=M.wave_le p k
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
    have z:=M.wave_change p h k ht (M.clip_in _) r
      (show M.clip (t+delta M.T n)-t≤step M.T (9*n) by rw [←small_step];linarith)
    rw [show M.wave p k (M.clip (t+delta M.T n))=M.wave p k (t+delta M.T n) by
      simp only [wave,M.clip_self (M.clip_in _)]] at z
    rw [←reduction,←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) z 2

end Model

end UV.OpticalMoment
