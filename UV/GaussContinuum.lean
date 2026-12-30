import UV.ContinueThinCurrentSmearing

/-! Exact infinite-space one-body energy coefficient in the manuscript normalization. -/

noncomputable section
open Filter Set Real MeasureTheory UV.SectorPlane
open scoped Topology RealInnerProductSpace ComplexConjugate
namespace UV.MovingGauss
variable {a : ℝ}


theorem continuum_self (ha : 0<a) (q : ℝ) :
    let w := fun p : Spatial => exp (-(2*a*‖p‖))/‖p‖^2
    Integrable w ∧ (∫ p,w p) = 2*π/a ∧
      q^2/2*((∫ p,w p)/(2*π)^3)=q^2/(8*π^2*a) := by
  intro w
  have h := integral_fun_norm_addHaar (volume : Measure Spatial) (fun t : ℝ => exp (-(2*a*t))/t^2)
  have hm : (volume : Measure Spatial).real (Metric.ball 0 1) = 4*π/3 := by
    rw [measureReal_def,EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]
    ring
  simp only [finrank_euclideanSpace_fin,Nat.reduceSub,hm,nsmul_eq_mul,Nat.cast_ofNat,smul_eq_mul] at h
  have hs : (∫ t : ℝ in Ioi 0,t^2*(exp (-(2*a*t))/t^2))=∫ t in Ioi (0:ℝ),exp (-(2*a)*t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hp : 0<t := ht
    dsimp only
    rw [neg_mul]
    field_simp
  have he : (∫ p,w p)=2*π/a := by
    unfold w
    rw [h,hs,integral_exp_mul_Ioi (by linarith : -(2*a)<0)]
    simp
    ring
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (by positivity)),he,by rw [he];field_simp;ring⟩

end UV.MovingGauss
