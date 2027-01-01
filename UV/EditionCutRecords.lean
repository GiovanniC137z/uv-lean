import UV.EditionCutShell
import UV.HarmonicPhotonCut
import UV.LocalFinishCut

/-! The p-fold optical test, with p = k+1. The loss of the record
characteristic is factored by an actual continuous function of v. -/
noncomputable section
namespace UV.EditionCut
open MeasureTheory Set Real Metric Filter EditionMass PauliCut HarmonicExit
open scoped Topology
variable {n : ℕ} (L : ℝ) (i : Fin n) (k : ℕ)

def gap (v : ℝ) := 1 - chi L i v ^ 2
def sec (v : ℝ) := ∫ t in (0:ℝ)..1, -db L i (v*t)
def bp (v : ℝ) := (1-gap L i v ^ (k+1))^2
def H (v : ℝ) := 2*(1-gap L i v ^ (k+1))*((k:ℝ)+1)*sec L i v ^ k * db L i v

theorem chi_zero : chi L i 0 = 1 := by
  simp [chi,avg,Measure.real]
  exact inv_mul_cancel₀ (volume_pos n).ne'

theorem secant {v : ℝ} (hv : 0<v) : gap L i v = v * sec L i v := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
    (fun x => -db L i x) v
  rw [smul_eq_mul,mul_zero,mul_one] at he
  have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.le
    ((chi_cont L i).pow 2).continuousOn (fun x hx => shell_deriv L i hx.1)
      ((shell_cont L i).intervalIntegrable _ _)
  rw [gap,sec,he,intervalIntegral.integral_neg,hx,chi_zero]
  ring

theorem H_cont : Continuous (H L i k) := by
  have hs : Continuous (sec L i) := by
    unfold sec
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ((shell_cont L i).comp (continuous_fst.mul continuous_snd)).neg
  have hg := chi_cont L i
  have hd := shell_cont L i
  unfold H gap
  fun_prop

theorem H_zero :
    H L i k 0 = -2*((k:ℝ)+1)*(L^2/((n:ℝ)+2))^(k+1) := by
  simp [H,sec,shell_moment,gap,chi_zero,neg_div,pow_succ]
  ring

theorem bp_deriv {v : ℝ} (hv : 0<v) :
    HasDerivAt (bp L i k) (v^k * H L i k v) v := by
  have h : HasDerivAt (gap L i) (-db L i v) v := (shell_deriv L i hv).const_sub 1
  convert (((h.pow (k+1)).const_sub 1).pow 2) using 1
  simp only [H,Pi.pow_apply,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_one,
    show 2-1=1 by decide,secant L i hv,mul_pow]
  ring

def closed (m U : ℝ) :=
  ∫ v in (0:ℝ)..U, bp L i k v * massLoss m (twNorm m U) 1 0 v

theorem integrated {m U : ℝ} (hm : 0<m) (hU : 0<U) :
    closed L i k m U = dirac m (twNorm m U) 0 +
      ∫ v in (0:ℝ)..U, v^k * H L i k v * dirac m (twNorm m U) v := by
  have hp : 0 < twNorm m U := by unfold twNorm; positivity
  have hω : (twNorm m U)^2=m^2+U := sq_sqrt (by positivity)
  have hd := dirac_on hm (show m<twNorm m U from
    (sq_lt_sq₀ hm.le hp.le).mp (by linarith))
  rw [hω,add_sub_cancel_left] at hd
  have hb : Continuous (bp L i k) := by
    have hc := chi_cont L i
    unfold bp gap
    fun_prop
  have hh := (continuous_id.pow k).mul (H_cont L i k)
  have hz : bp L i k 0=1 := by simp [bp,gap,chi_zero]
  simpa only [closed,neg_neg] using LocalLaws.threshold (bp L i k) (fun v => v^k*H L i k v)
    (dirac m (twNorm m U)) (fun v => -massLoss m (twNorm m U) 1 0 v) hU
    hb.continuousOn hd.continuousOn (fun _ hx => bp_deriv L i k hx.1)
    (fun x hx => by simpa only [show -(fun v => -dirac m (twNorm m U) v) = dirac m (twNorm m U) by ext; simp] using (hd.differential x hx).neg)
    (hh.intervalIntegrable 0 U) hd.integrable.neg hz hd.closes

end UV.EditionCut
