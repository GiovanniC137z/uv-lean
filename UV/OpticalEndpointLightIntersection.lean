import UV.OpticalEndpointLightFreeGraph

/-! The intersection norm is the sum of the free shifted cost and the full magnetic multiplication cost. Its embedding is compact, injective and contractive. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Free
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
variable [IsProbabilityMeasure P] (F:Free V P) (D:Other P)


abbrev fst (x:F.graph D):V:=x.val.ofLp.1
abbrev snd (x:F.graph D):State P:=x.val.ofLp.2
theorem belongs (x:F.graph D):∀ᵐ w ∂P,F.snd D x w=mult D.W (F.J (F.fst D x)) w:=x.property
theorem cost (x:F.graph D):‖x‖^2=‖F.fst D x‖^2+‖F.snd D x‖^2:=
  WithLp.prod_norm_sq_eq_of_L2 x.val
theorem base_bound (x:F.graph D):‖F.fst D x‖≤‖x‖:=by
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg x),F.cost]
  exact le_add_of_nonneg_right (sq_nonneg _)

def project:F.graph D→L[ℂ] V:=
  (⟨⟨F.fst D,fun _ _=>rfl⟩,fun _ _=>rfl⟩ : F.graph D→ₗ[ℂ] V).mkContinuous 1
    fun x=>by rw [one_mul];exact F.base_bound D x

def physical:F.graph D→L[ℂ] State P:=F.J.comp (F.project D)
theorem phys (x:F.graph D):F.physical D x=F.J (F.fst D x):=rfl
theorem physical_bound (x:F.graph D):‖F.physical D x‖≤‖x‖:=
  (F.contract _).trans (F.base_bound _ _)
theorem physical_comp:IsCompactOperator (F.physical D):=F.comp.comp_clm (F.project D)
theorem physical_inj:Function.Injective (F.physical D):=by
  intro x y h
  rw [F.phys,F.phys] at h
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  refine Prod.ext (F.inj h) (show F.snd D x=F.snd D y from ?_)
  apply Lp.ext
  filter_upwards [F.belongs D x,F.belongs D y] with w a b
  rw [a,b,h]

def lift (v:V) (h:MemLp (mult D.W (F.J v)) 2 P):F.graph D:=
  ⟨WithLp.toLp 2 (v,h.toLp _),h.coeFn_toLp⟩
theorem lift_eq (v:V) (h:MemLp (mult D.W (F.J v)) 2 P):F.physical D (F.lift D v h)=F.J v:=rfl
theorem liftable (v:V) (h:∀ᵐ w ∂P,‖F.J v w‖≤1):F.J v∈range (F.physical D):=by
  refine ⟨F.lift D v (D.finite.norm.mono' (mult_meas _ D.meas _).aestronglyMeasurable ?_),rfl⟩
  filter_upwards [h] with w a
  rw [mult,norm_mul,Complex.norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) a

end Free

end UV.RadialLight
