import UV.PauliFierzFree
import UV.PauliFierzColumn
import UV.PauliFierzVectorLimit

/-! The free column remains in the domain after every heat step. Its strong derivative is the free Hamiltonian action, including the full recoil term. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

open Spectral
variable {f:Wave}

theorem free_cont (h:Test f):Continuous (fun t:ℝ=>(B.free_test t h).ket):=by
  obtain ⟨N,a,C,p,b⟩:=h.2.2
  apply continuous_iff_continuousAt.mpr
  intro t
  apply ket_limit (fun s=>B.free_test s h) _ p (.of_forall fun s=>B.free_major s b) (B.free_major t b)
  intro z
  exact (show Continuous fun s:ℝ=>B.free s f z from by unfold free diag;fun_prop).continuousAt

def delta (t s:ℝ) (f:Wave):Wave:=
  (((s-t)⁻¹:ℝ):ℂ) • (B.free s f - B.free t f) + diag B.energy (B.free t f)

theorem delta_test (h:Test f) (t s:ℝ):Test (B.delta t s f):=
  (((B.free_test s h).sub (B.free_test t h)).smul _).add (B.energy_test (B.free_test t h))

theorem delta_lim (f:Wave) {t:ℝ} (b:0<t) (z:Config):
    Tendsto (fun s=>B.delta t s f z) (𝓝[≠] t) (𝓝 0):=by
  have h: HasDerivAt (fun s=>B.free s f z) (-(diag B.energy (B.free t f) z)) t:=by
    have k:=((exp_deriv (B.energy z) t).ofReal_comp.mul_const (f z))
    have r:(↑(-(B.energy z*exp (-t*B.energy z))):ℂ)*f z= -(diag B.energy (B.free t f) z):=by
      simp [diag,free,max_eq_left b.le,mul_assoc]
    rw [r] at k
    refine k.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds b] with s hs
    simp only [free,diag,max_eq_left hs.le]
  have m:=(hasDerivAt_iff_tendsto_slope.mp h).add_const (diag B.energy (B.free t f) z)
  simpa only [neg_add_cancel,slope_def_module,delta,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
    Complex.coe_smul] using m

theorem delta_bd (f:Wave) {s t:ℝ} (hs:0≤s) (ht:0≤t) (z:Config):
    ‖B.delta t s f z‖≤‖diag B.energy f z‖+‖diag B.energy f z‖:=by
  have b:=B.energy_nn z
  simp only [delta,free,diag,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    max_eq_left hs,max_eq_left ht,←sub_mul,←Complex.ofReal_sub]
  apply (norm_add_le ..).trans
  simp only [norm_mul,Complex.norm_real,norm_inv]
  apply add_le_add
  · rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Real.norm_of_nonneg b]
    apply (mul_le_mul_of_nonneg_left (exp_step b ht hs) (by positivity)).trans
    rw [mul_left_comm]
    exact mul_le_of_le_one_right b inv_mul_le_one
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
      (by rw [Real.norm_of_nonneg (exp_pos _).le]
          exact exp_le_one_iff.mpr (by nlinarith))) (norm_nonneg _)

end Charge

end UV.PauliFierz
