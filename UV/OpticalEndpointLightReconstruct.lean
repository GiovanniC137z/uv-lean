import UV.OpticalEndpointLightPrice

/-! A uniform finite spectral cost gives an actual vector in the shifted form space, with that norm bound. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Resolution.Frame
open Transfer
variable {V Z:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
variable {J:V→L[ℂ]Z} (F:Frame J)


def amplitude (z:Z) (i:F.I):ℂ:=(√(F.E i):ℂ)*⟪F.b i,z⟫
theorem amp_size (z:Z) (i:F.I):‖F.amplitude z i‖^2=F.charge z i:=by
  rw [amplitude,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),norm_inner_symm,
    mul_pow,sq_sqrt (F.strict i).le];rfl

theorem recover [CompleteSpace V] (z:Z) {C:ℝ} (p:0≤C)
    (h:∀ s:Finset F.I,∑ i∈s,F.charge z i≤C^2):
    ∃ x:V,J x=z ∧ ‖x‖≤C:=by
  have m:∀ s:Finset F.I,∑ i∈s,‖F.amplitude z i‖^2≤C^2:=by simpa only [F.amp_size]
  have a:=F.ortho.orthogonalFamily
  obtain ⟨x,b⟩:=(a.summable_iff_norm_sq_summable (F.amplitude z)).2
    (summable_of_sum_le (fun _=>sq_nonneg _) m)
  refine ⟨x,?_,?_⟩
  · refine (J.hasSum b).unique ((F.b.hasSum_repr z).congr_fun ?_)
    intro i
    change J (F.amplitude z i • F.normal i)=_
    rw [normal,smul_smul,amplitude,mul_right_comm,mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr (sqrt_pos_of_pos (F.strict i)).ne'),one_mul,map_smul,
      F.value,F.b.repr_apply_apply]
  rw [←sq_le_sq₀ (norm_nonneg _) p]
  apply le_of_tendsto ((show Tendsto _ atTop (𝓝 x) from b).norm.pow 2)
  exact .of_forall fun s=>(a.norm_sum (F.amplitude z) s).le.trans (m s)

end Resolution.Frame

end UV.RadialLight
