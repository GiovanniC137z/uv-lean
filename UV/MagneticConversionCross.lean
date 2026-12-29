import UV.MagneticConversionProbe

/-! Real pairing of two literal Fourier integrals. This version suffices to detect a nonzero vacuum–pair matrix element of a real external magnetic variation. -/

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
theorem polar {α:Type} [MeasurableSpace α] {ν:Measure α} {f g:α→V}
    (a:MemLp f 2 ν) (b:MemLp g 2 ν):
    (∫ x,‖f x+g x‖^2 ∂ν)=(∫ x,‖f x‖^2 ∂ν)+2*(∫ x,⟪f x,g x⟫.re ∂ν)+(∫ x,‖g x‖^2 ∂ν):=by
  have p:Integrable (fun x=>⟪f x,g x⟫) ν:=(a.norm.integrable_mul b.norm).mono'
    (a.1.inner b.1) (.of_forall fun _=>norm_inner_le_norm ..)
  have q (x:α):‖f x+g x‖^2=‖f x‖^2+2*⟪f x,g x⟫.re+‖g x‖^2:=norm_add_sq (𝕜:=ℂ) _ _
  have m:=(memLp_two_iff_integrable_sq_norm a.1).mp a
  have v:Integrable (fun x=>2*⟪f x,g x⟫.re) ν:=p.re.const_mul 2
  have j:Integrable (fun x=>‖f x‖^2+2*⟪f x,g x⟫.re) ν:=m.add v
  simp_rw [q]
  rw [integral_add j ((memLp_two_iff_integrable_sq_norm b.1).mp b),
    integral_add m v,integral_const_mul]

theorem real_back [SecondCountableTopology V] {f g:S→V}
    (a:Integrable f mom) (b:MemLp f 2 mom) (h:Integrable g mom) (k:MemLp g 2 mom):
    (∫ x,⟪back f x,back g x⟫.re)=(∫ p,⟪f p,g p⟫.re ∂mom):=by
  have x:=back_vector a b
  have y:=back_vector h k
  have z:=(back_vector (a.add h) (b.add k)).2
  have e (c:S):back (f+g) c=back f c+back g c:=by
    simp only [back,Pi.add_apply,smul_add];rw [integral_add (osc_mem a c) (osc_mem h c)]
  change (∫ c,‖back (f+g) c‖^2)=∫ p,‖f p+g p‖^2 ∂mom at z
  simp_rw [e] at z
  rw [polar x.1 y.1,polar b k,x.2,y.2] at z
  linarith


end UV.Conversion
