import UV.OpticalEndpointOrderedWave

/-! The reciprocal characters integrate to zero at every nontrivial frequency, with independent rectangular periods. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.OpticalMoment UV.SectorPlane
open UV.OpticalMoment.Model
namespace Band
variable {cal:Bool} (M:Model cal)

def tone (k:Site) (i:Fin 3) (x:ℝ):=
  Complex.exp ((x:ℂ)*((M.momentum k i:ℂ)*Complex.I))
theorem tone_zero {k:Site} {i:Fin 3} (h:k i≠0):
    (∫ x in Ico (0:ℝ) (M.period i),tone M k i x)=0:=by
  let a:ℂ:=(M.momentum k i:ℂ)*Complex.I
  have b:a≠0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (M.spacings i).ne' (Int.cast_ne_zero.mpr h))) Complex.I_ne_zero
  have d (x:ℝ) :HasDerivAt (tone M k i) (tone M k i x*a) x:=by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
      (Complex.ofRealCLM.hasDerivAt (x:=x) |>.mul_const a).cexp
  have c: Continuous (fun x=>tone M k i x*a):=by unfold tone;fun_prop
  have p:(M.period i:ℂ)*a=(k i:ℂ)*(2*π)*Complex.I:=by
    have z:(M.δ i:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (M.spacings i).ne'
    change (↑(2*π/M.δ i:ℝ):ℂ)*((↑(M.δ i*(k i:ℝ):ℝ):ℂ)*Complex.I)=_
    push_cast
    field_simp
  apply mul_right_cancel₀ b
  rw [←integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (M.period_pos i).le,←intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>d x) (c.intervalIntegrable ..)]
  change Complex.exp ((M.period i:ℂ)*a)-Complex.exp ((↑(0:ℝ):ℂ)*a)=_
  rw [p,mul_assoc,Complex.exp_int_mul_two_pi_mul_I];simp

theorem wave_split (k:Site) (x:Spatial):
    M.placeWave k x=∏ i,tone M k i (x i):=by
  simp only [placeWave,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Complex.ofReal_sum,
    Finset.sum_mul,Complex.ofReal_mul,Complex.exp_sum,tone,mul_assoc]

theorem wave_zero {k:Site} (h:k≠0):
    (∫ x,M.placeWave k x ∂M.cellLaw)=0:=by
  let box:=univ.pi (fun i=>Ico (0:ℝ) (M.period i))
  have mb:MeasurableSet box:=MeasurableSet.univ_pi fun _=>measurableSet_Ico
  have eq:M.cell=WithLp.ofLp ⁻¹' box:=by
    ext x
    simp only [cell,twoBandTorusCell,mem_setOf_eq,mem_preimage,box,Set.mem_pi,mem_univ,
      forall_const,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    rfl
  have a:MeasurePreserving (@WithLp.ofLp 2 (Fin 3→ℝ)) M.cellLaw
      (Measure.pi (fun i=>volume.restrict (Ico (0:ℝ) (M.period i)))):=by
    rw [cellLaw,eq,←Measure.restrict_pi_pi]
    exact (PiLp.volume_preserving_ofLp (Fin 3)).restrict_preimage mb
  have b:MeasurableEmbedding (@WithLp.ofLp 2 (Fin 3→ℝ)):=
    (EuclideanSpace.measurableEquiv (Fin 3)).measurableEmbedding
  obtain ⟨i,hi⟩:=Function.ne_iff.mp h
  simp_rw [wave_split]
  refine (a.integral_comp b (fun x=>∏ i,tone M k i (x i))).trans ?_
  rw [integral_fintype_prod_eq_prod (tone M k)]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (tone_zero M hi)

end Band

end UV.WilsonForm
