import UV.MagneticConversionExpansion

/-! Spatial and momentum L² sizes. The integral of a norm product is estimated before taking vector-valued Fourier transforms. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {α β V:Type} [MeasurableSpace α] [MeasurableSpace β] {ν:Measure α} {σ:Measure β} [NormedAddCommGroup V]

def size (ν:Measure α) (f:α→V):=√(∫ x,‖f x‖^2 ∂ν)

theorem size_nn (ν:Measure α) (f:α→V):0≤size ν f:=sqrt_nonneg _
theorem size_sq (ν:Measure α) (f:α→V):(size ν f)^2=∫ x,‖f x‖^2 ∂ν:=
  sq_sqrt (integral_nonneg fun _=>sq_nonneg _)
theorem size_lp [InnerProductSpace ℂ V] {f:α→V} (h:MemLp f 2 ν):
    ‖h.toLp f‖=size ν f:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (size_nn ..)).mp
  rw [Free.lp_sq,size_sq]
  exact integral_congr_ae (h.coeFn_toLp.mono fun _ e=>congrArg (fun x:V=>‖x‖^2) e)

theorem size_cs {W:Type} [NormedAddCommGroup W] {f:α→V} {g:α→W}
    (h:MemLp f 2 ν) (k:MemLp g 2 ν):
    (∫ x,‖f x‖*‖g x‖ ∂ν)≤size ν f*size ν g:=by
  have a:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=ν) (f:=fun x=>‖f x‖) (g:=fun x=>‖g x‖)
    Real.HolderConjugate.two_two (.of_forall fun _=>norm_nonneg _) (.of_forall fun _=>norm_nonneg _)
    (by simpa using h.norm) (by simpa using k.norm)
  simp only [rpow_two,←sqrt_eq_rpow] at a
  exact a

theorem size_le {W:Type} [NormedAddCommGroup W] {f:α→V} {g:α→W}
    (h:MemLp f 2 ν) {C:ℝ} (p:0≤C) (m:AEStronglyMeasurable g ν)
    (b:∀ᵐ x ∂ν,‖g x‖≤C*‖f x‖):MemLp g 2 ν ∧ size ν g≤C*size ν f:=by
  have a:= (memLp_two_iff_integrable_sq_norm h.1).mp h
  have q:∀ᵐ x ∂ν, ‖g x‖^2≤C^2*‖f x‖^2:=by
    filter_upwards [b] with x e
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) e 2
  have t:Integrable (fun x=>‖g x‖^2) ν:=(a.const_mul (C^2)).mono'
    (m.norm.aemeasurable.pow_const 2).aestronglyMeasurable (q.mono fun x e=>by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using e)
  refine ⟨(memLp_two_iff_integrable_sq_norm m).mpr t,?_⟩
  apply (sq_le_sq₀ (size_nn ..) (mul_nonneg p (size_nn ..))).mp
  rw [size_sq,mul_pow,size_sq,←integral_const_mul]
  exact integral_mono_ae t (a.const_mul _) q


end UV.Conversion
