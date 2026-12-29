import UV.MagneticConversionBack

/-! Identify the literal inverse integral in L¹ ∩ L², by testing on smooth compactly supported functions in the center variable. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
open scoped SchwartzMap
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]


theorem back_ae {f:S→ℂ} (h:Integrable f mom) (k:MemLp f 2 mom):
    back f=ᵐ[volume] ⇑(physicalFourier.symm (k.toLp f)):=by
  let w:=physicalFourier.symm (k.toLp f)
  refine ae_eq_of_integral_contDiff_smul_eq (back_cont h).locallyIntegrable
    ((Lp.memLp w).locallyIntegrable (by norm_num)) ?_
  intro g d a
  let y:𝓢(S,ℂ):=(a.comp_left (g:=Complex.ofReal) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp d)
  have p (x:S):y x=(g x:ℂ):=rfl
  calc
    _ = ∫ x,conj (y x)*back f x:=by
      simp only [p,Complex.conj_ofReal,←Complex.coe_smul,smul_eq_mul]
    _ = _:=back_pair h y
    _ = ⟪physicalFourier (y.toLp 2 volume),k.toLp f⟫:=by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [physicalFourier_schwartz_ae y,k.coeFn_toLp] with x m n
      rw [m,n,RCLike.inner_apply,mul_comm]
    _ = ⟪y.toLp 2 volume,w⟫:=by
      rw [←physicalFourier.inner_map_map (y.toLp 2 volume) w]
      simp only [w,LinearIsometryEquiv.apply_symm_apply]
    _ = _:=by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [y.coeFn_toLp 2 volume] with x e
      rw [e,p,RCLike.inner_apply,Complex.conj_ofReal,←Complex.coe_smul,smul_eq_mul,mul_comm]

theorem back_norm {f:S→ℂ} (h:Integrable f mom) (k:MemLp f 2 mom):
    MemLp (back f) 2 volume ∧ (∫ c,‖back f c‖^2)=∫ p,‖f p‖^2 ∂mom:=by
  have e:=back_ae h k
  refine ⟨(Lp.memLp _).ae_eq e.symm,?_⟩
  rw [integral_congr_ae (e.mono fun _ a=>congrArg (fun z:ℂ=>‖z‖^2) a),←Free.lp_sq,
    LinearIsometryEquiv.norm_map,Free.lp_sq]
  exact integral_congr_ae (k.coeFn_toLp.mono fun _ a=>congrArg (fun z:ℂ=>‖z‖^2) a)


end UV.Conversion
