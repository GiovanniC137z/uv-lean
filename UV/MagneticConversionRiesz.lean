import UV.MagneticConversionProbe

/-! Represent the vacuum source functional by a genuine vector via continuous extension from the dense common domain. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000



theorem current_vector {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D:Submodule ℂ V) (m:Dense (D:Set V)) (l:V→ℂ)
    (a:∀ v∈D,∀ w∈D,l (v+w)=l v+l w)
    (b:∀ (z:ℂ) v,v∈D→l (z • v)=z*l v)
    (h:∃ C:ℝ,∀ v∈D,‖l v‖≤C*‖v‖):
    ∃ j:V,∀ v∈D,⟪j,v⟫=l v:=by
  let L:D→ₗ[ℂ] ℂ:=
    { toFun:=fun v=>l v.val
      map_add':=fun v w=>a _ v.property _ w.property
      map_smul':=fun z v=>b z _ v.property }
  obtain ⟨C,p⟩:=h
  let R:=L.mkContinuous C (fun v=>p _ v.property)
  have d:DenseRange D.subtypeL:=by
    refine m.mono ?_
    intro v e;exact ⟨⟨v,e⟩,rfl⟩
  have q:IsUniformInducing D.subtypeL:=isometry_subtype_coe.isUniformInducing
  let r:=R.extend D.subtypeL d q
  refine ⟨(InnerProductSpace.toDual ℂ V).symm r,fun v e=>?_⟩
  change (InnerProductSpace.toDual ℂ V) ((InnerProductSpace.toDual ℂ V).symm r) v=_
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact R.extend_eq _ d q ⟨v,e⟩

theorem variation {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (u w:V) (t:ℝ):
    ‖u+t • w‖^2=‖u‖^2+2*t*⟪u,w⟫.re+t^2*‖w‖^2:=by
  have e:‖u+t • w‖^2=‖u‖^2+2*⟪u,t • w⟫.re+‖t • w‖^2:=norm_add_sq (𝕜:=ℂ) _ _
  rw [e,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,←Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul]
  ring


end UV.Conversion
