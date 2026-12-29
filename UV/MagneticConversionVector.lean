import UV.MagneticConversionParseval

/-! Vector-valued Plancherel for the full Fock output, with countably many basis vectors, using Tonelli before taking real values. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
open scoped SchwartzMap
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]


omit [CompleteSpace V] in
theorem bessel_series {ι:Type} (B:HilbertBasis ι ℂ V) (v:V):
    ENNReal.ofReal (‖v‖^2)=∑' i,ENNReal.ofReal (‖⟪B i,v⟫‖^2):=by
  have e:⟪v,v⟫.re=‖v‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) v).symm
  have g (i:ι):(⟪v,B i⟫*⟪B i,v⟫).re=‖⟪B i,v⟫‖^2:=by
    rw [←inner_conj_symm v (B i),mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  have q:=Complex.reCLM.hasSum (B.hasSum_inner_mul_inner v v)
  simp only [Complex.reCLM_apply,e,g] at q
  exact (congrArg ENNReal.ofReal q.tsum_eq.symm).trans
    (ENNReal.ofReal_tsum_of_nonneg (fun i=>sq_nonneg _) q.summable)

theorem back_eval {f:S→V} (h:Integrable f mom) (v:V) (x:S):
    ⟪v,back f x⟫=back (fun k=>⟪v,f k⟫) x:=by
  rw [back,←integral_inner (osc_mem h x)]
  simp only [back,inner_smul_right,smul_eq_mul]

theorem back_vector [SecondCountableTopology V] {f:S→V} (h:Integrable f mom) (k:MemLp f 2 mom):
    MemLp (back f) 2 volume ∧ (∫ c,‖back f c‖^2)=∫ p,‖f p‖^2 ∂mom:=by
  obtain ⟨s,B,_⟩:=exists_hilbertBasis ℂ V
  letI:=RootMagneticTraceFromRows.separableHilbertBasis_countable B
  have m (v:V):MemLp (fun c=>⟪v,back f c⟫) 2 volume ∧
      (∫ c,‖⟪v,back f c⟫‖^2)=∫ p,‖⟪v,f p⟫‖^2 ∂mom:=by
    simp_rw [back_eval h]
    exact back_norm (h.const_inner v) (k.const_inner v)
  have eq:(∫⁻ c,ENNReal.ofReal (‖back f c‖^2))=∫⁻ p,ENNReal.ofReal (‖f p‖^2) ∂mom:=by
    simp_rw [bessel_series B]
    rw [lintegral_tsum,lintegral_tsum]
    · apply tsum_congr;intro i
      have a:=m (B i)
      have b:=k.const_inner (𝕜:=ℂ) (B i)
      rw [←ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm a.1.1).mp a.1)
        (.of_forall fun _=>sq_nonneg _),←ofReal_integral_eq_lintegral_ofReal
          ((memLp_two_iff_integrable_sq_norm b.1).mp b) (.of_forall fun _=>sq_nonneg _),a.2]
    · intro i
      exact ((k.const_inner (𝕜:=ℂ) (B i)).1.norm.aemeasurable.pow_const 2).ennreal_ofReal
    intro i
    exact ((m (B i)).1.1.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have d:=(back_cont h).aestronglyMeasurable (μ:=volume)
  have r:Integrable (fun c=>‖back f c‖^2) volume:=by
    refine ⟨(d.norm.aemeasurable.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _=>sq_nonneg _),eq]
    exact ((memLp_two_iff_integrable_sq_norm k.1).mp k).lintegral_lt_top
  refine ⟨(memLp_two_iff_integrable_sq_norm d).mpr r,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _=>sq_nonneg _) r.1,eq,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _=>sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm k.1).mp k).1]


end UV.Conversion
