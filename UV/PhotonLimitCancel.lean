import UV.PhotonLimitPhase

/-! Two integrations by parts for each spatial coordinate and exact cancellation of a single inverse Helmholtz cube. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)

set_option synthInstance.maxHeartbeats 120000
namespace Envelope
variable (b:Envelope) (u:Spatial) (r:ℝ) (f:Profile)


theorem first (i:Fin 3):
    b.listen u r (d i f)=-(u i*b.listen u (r+π/2) f):=by
  have A:Integrable (fun x=>u i*b.tone u (r+π/2) x*f x):=by
    simpa only [mul_assoc] using (b.tone_int u (r+π/2) f).const_mul (u i)
  have e:=integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B:=ContinuousLinearMap.mul ℝ ℝ) (μ:=volume)
    (f:=b.tone u r) (g:=⇑f) (f':=fun x=>u i*b.tone u (r+π/2) x) (g':=⇑(d i f))
    A (b.tone_int u r _) (b.tone_int u r _) (b.line u r i)
    (fun x=>(f.hasFDerivAt x).hasLineDerivAt _)
  change b.listen u r (d i f) = - ∫ x,u i*b.tone u (r+π/2) x*f x at e
  simpa only [listen,mul_assoc,integral_const_mul] using e

theorem next (i:Fin 3):
    b.listen u r (d i (d i f))=-(u i)^2*b.listen u r f:=by
  have t:b.listen u (r+π/2+π/2) f= -b.listen u r f:=by
    rw [listen,listen,←integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    simp only [tone,←add_assoc,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,mul_neg,neg_mul]
  rw [first,first,t];ring

theorem minus (g:Profile):b.listen u r (f-g)=b.listen u r f-b.listen u r g:=by
  simp only [listen,SchwartzMap.sub_apply,mul_sub]
  exact integral_sub (b.tone_int ..) (b.tone_int ..)

theorem factor:b.listen u r (helm f)=(1+‖u‖^2)*b.listen u r f:=by
  simp only [helm_eq,minus,next,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
  ring

theorem cancel:smooth u*b.listen u r (restore f)=b.listen u r f:=by
  simp only [restore_eq,factor,smooth]
  field_simp
end Envelope

end Family
end Cell
end UV.PhotonLimit
