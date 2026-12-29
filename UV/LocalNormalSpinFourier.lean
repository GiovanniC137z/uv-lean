import UV.LocalNormalSpin

/-! Reassemble the spin factors after Fourier transformation. This proves the actual ordered multiplier for every entry of the chosen matrices. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
namespace Spin
variable (A:Spin)

theorem component {m t:ℝ} (p:0<m) (h:0<t) (d:ℝ) (k:S)
    (j:Jet) (c:Clock) (b:ℂ):
    Integrable (fun z=>twoBandDisplacementWave k z*(b*c.piece j m d z t)):=by
  have x:Integrable (fun z=>c.piece j m d z t):=(c.part_i j p h d).integral_prod_right
  exact (x.const_mul b).norm.mono'
    ((show Measurable (twoBandDisplacementWave k) by unfold twoBandDisplacementWave;fun_prop
    ).aestronglyMeasurable.mul (x.const_mul b).1)
    (ae_of_all _ fun z=>by simp only [norm_mul,twoBand_displacement_wave_norm,one_mul,le_refl])

theorem recover {m t:ℝ} (p:0<m) (h:0<t) (d:ℝ) (k:S):
    fourier k (fun z=>A.line m d z t)=A.ordered m t d k:=by
  have i:=component p h d k
  have u:=i .scalar .plain (order d*A.unit)
  have v:=i .scalar .green ((m:ℂ)*A.β)
  have w (r:Fin 3):=i (.partialD r) .green (Complex.I*A.α r)
  unfold fourier line
  simp_rw [mul_left_comm (twoBandDisplacementWave k _) (1/2:ℂ)]
  rw [integral_const_mul]
  simp_rw [mul_add,Finset.mul_sum]
  rw [integral_add (u.add'' v)
    (integrable_finset_sum _ (fun r _=>w r)),integral_add u v,integral_finset_sum _ (fun r _=>w r)]
  have step (j:Jet) (c:Clock) (b:ℂ):
      (∫ z,twoBandDisplacementWave k z*(b*c.piece j m d z t))=
      b*((j.symbol k*exp (-(t*‖k‖^2)))*
        ((exp (-√(m^2+‖k‖^2)*|d|)*c.coeff (√(m^2+‖k‖^2)):ℝ):ℂ)):=by
    exact (Clock.fourier_const b k (fun z=>c.piece j m d z t)).trans
      (congrArg (b*·) (c.recover j p h d k))
  simp_rw [step]
  simp only [ordered,projection,numerator,Jet.symbol,Clock.coeff,Complex.ofReal_mul,
    Complex.ofReal_inv,mul_one,one_mul]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  ring_nf
  simp only [Complex.I_sq];ring

end Spin
end UV.LocalNormal
