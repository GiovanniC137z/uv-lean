import UV.LocalNormalWindow

/-! Polynomially controlled width derivatives give uniform polynomial Lipschitz bounds on Gaussian space, by a one-dimensional mean value estimate on the interval between the two actual depths. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {ι:Type} [Fintype ι] {u v:Sample ι→ℝ}
variable {α:Type}
namespace Window
variable (a:Window u)

include a in
theorem compose (f:α→ℝ→ℝ) (m:∀ z,Measurable (f z))
    (d:∀ z t,0<t→DifferentiableAt ℝ (f z) t)
    (h:∀ B:ℝ,0≤B→∃ C:ℝ,∃ N:ℕ,0≤C ∧ ∀ z t,0<t→t≤B→
      ‖f z t‖+‖deriv (f z) t‖≤C*(1+t⁻¹)^N):
    Tame (fun z x=>(f z (u x):ℂ)):=by
  obtain ⟨B,p,i,j⟩:=a.lip
  obtain ⟨D,k,q,w⟩:=a.inv
  obtain ⟨C,N,e,b⟩:=h _ p
  refine ⟨fun z=>Complex.measurable_ofReal.comp ((m z).comp a.meas),
    (1+B)*(C*D^N),k*N,by positivity,fun z r t x hx=>?_⟩
  let A:=C*D^N*(1+r)^(k*N)
  have pos:0≤A:=by unfold A;positivity
  have g (y:Sample ι) (v:‖y‖≤r) (s:ℝ) (l:u y≤s) (o:s≤B):
      ‖f z s‖+‖deriv (f z) s‖≤A:=by
    have u0:=(a.pos y).trans_le l
    refine (b z s u0 o).trans ?_
    unfold A
    rw [pow_mul,mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ((add_le_add le_rfl (inv_anti₀ (a.pos y) l)).trans (w _ t y v)) _) e
  rw [mul_assoc (1+B),Complex.norm_real]
  refine ⟨le_trans ((le_add_of_nonneg_right (norm_nonneg _)).trans
    (g x hx _ le_rfl (i x))) (le_mul_of_one_le_left pos (by linarith)),fun y hy=>?_⟩
  rw [←Complex.ofReal_sub,Complex.norm_real]
  have c (s:ℝ) (v:s∈Icc (min (u x) (u y)) B):‖deriv (f z) s‖≤A:=by
    refine (le_add_of_nonneg_left (norm_nonneg (f z s))).trans ?_
    rcases min_le_iff.mp v.1 with o|o
    · exact g x hx s o v.2
    exact g y hy s o v.2
  have l:=(convex_Icc (min (u x) (u y)) B).norm_image_sub_le_of_norm_deriv_le
    (f:=f z) (fun s v=>d z s ((lt_min (a.pos _) (a.pos _)).trans_le v.1))
    c ⟨min_le_right ..,i y⟩ ⟨min_le_left ..,i x⟩
  refine l.trans ((mul_le_mul_of_nonneg_left (j x y) pos).trans ?_)
  change A*(B*‖x-y‖)≤(1+B)*A*‖x-y‖
  nlinarith only [show 0≤A*‖x-y‖ by positivity]

end Window
end UV.LocalNormal
