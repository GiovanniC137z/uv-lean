import UV.OpticalEndpointFormAngular

/-! The exact leading constant of the centrifugal barrier survives the hopping loss. The calculation uses only the prescribed limit of the radial profile. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Decay
open Band

variable (d:Chart) (j:ℤ) {s D f₀:ℝ} (E:ℝ)

theorem split_barrier (s D:ℝ) {r:ℝ} (m:0<r):
    (barrier d j s D r-E)*r^8=(j:ℝ)^2/(d.f r/r^4)^2-D*r^(8-s)-E*r^8:=by
  have k:r^(8-s)=r^(-s)*r^8:=by
    rw [sub_eq_add_neg,add_comm,rpow_add m,show (8:ℝ)=(↑(8:ℕ):ℝ) by norm_num,rpow_natCast]
  have b:(j:ℝ)^2/(d.f r/r^4)^2=Band.angular d j r*r^8:=by
    rw [Band.angular,div_pow,div_div_eq_mul_div,←pow_mul]
    ring
  rw [barrier,b,k]
  ring

theorem limit (D:ℝ) (t:s<2) (o:0<f₀)
    (p:Tendsto (fun r=>d.f r/r^4) (𝓝[>] (0:ℝ)) (𝓝 f₀)):
    Tendsto (fun r=>(barrier d j s D r-E)*r^8) (𝓝[>] (0:ℝ)) (𝓝 ((j:ℝ)^2/f₀^2)):=by
  have g:0<8-s:=by linarith
  have u:= (Real.continuousAt_rpow_const 0 (8-s) (Or.inr g.le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rw [Real.zero_rpow g.ne'] at u
  have z:Tendsto (fun r:ℝ=>r^8) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
      ((tendsto_id (x:=𝓝 (0:ℝ))).pow 8))
  have v:=((tendsto_const_nhds (x:=(j:ℝ)^2) |>.div (p.pow 2) (pow_ne_zero _ o.ne')).sub
    (u.const_mul D)).sub (z.const_mul E)
  simp only [mul_zero,sub_zero] at v
  exact v.congr' (eventually_mem_nhdsWithin.mono fun _ h=>(split_barrier d j E s D h).symm)

theorem away (t:s<2) (o:0≤D) (r:ℝ) (hr:r∈interval):
    -(D+|E|)≤(barrier d j s D r-E)*r^8:=by
  rw [split_barrier d j E s D hr.1]
  have a:=mul_le_of_le_one_right o (rpow_le_one hr.1.le hr.2.le (by linarith:0≤8-s))
  have b:=mul_le_of_le_one_right (abs_nonneg E) (pow_le_one₀ hr.1.le hr.2.le (n:=8))
  linarith only [a,b,mul_le_mul_of_nonneg_right (le_abs_self E) (pow_nonneg hr.1.le 8),
    div_nonneg (sq_nonneg (j:ℝ)) (sq_nonneg (d.f r/r^4))]

end Decay

end UV.WilsonForm
