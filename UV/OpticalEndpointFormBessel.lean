import UV.OpticalEndpointFormKernel
import UV.OpticalEndpointBundleRows

/-! Two Bessel inequalities turn the position kernel into a matrix bound for arbitrary orthonormal families, including proper spin subspaces and the scalar entry. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.OpticalMoment UV.SectorPlane SlabKernel UV.OpticalMoment.Magnetic UV.OpticalMoment.AllStrength
namespace Band
variable {I Ω:Type} [MeasurableSpace Ω]

variable {X:Type} [MeasurableSpace X] (ν:Measure X) [IsFiniteMeasure ν]
  (B:Bounded X) {u v:I→Lp ℂ 2 ν}

theorem finite_columns (h:Orthonormal ℂ v) (G:Finset I):
    ∑ j∈G,‖operator ν B (v j)‖^2≤squareCost ν B:=by
  let T:=fun j=>operator ν B (v j)
  have a (j:I) (_:j∈G):Integrable (fun x=>‖T j x‖^2) ν:=
    (Lp.memLp (T j)).integrable_norm_pow (p:=2) (by norm_num)
  simp_rw [norm_mass ν]
  rw [←integral_finset_sum _ a,squareCost,integral_prod _ (square_int ν B)]
  apply integral_mono_ae (integrable_finset_sum _ a) (square_int ν B).integral_prod_left
  have z:∀ᵐ x ∂ν,∀ j∈G,T j x=⟪SlabKernel.row ν B x,v j⟫:=
    (eventually_all_finset G).mpr fun j _=>operator_pair_ae ν B _
  filter_upwards [z] with x hx
  rw [←row_mass ν B x]
  apply le_trans _ (h.sum_inner_products_le (s:=G) _)
  exact Finset.sum_le_sum fun j hj=>by rw [hx j hj,norm_inner_symm]

theorem matrix_cost (a:Orthonormal ℂ u) (b:Orthonormal ℂ v) (F G:Finset I):
    ∑ i∈F,∑ j∈G,‖⟪u i,operator ν B (v j)⟫‖^2≤squareCost ν B:=by
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun j _=>a.sum_inner_products_le (s:=F) _).trans
    (finite_columns ν B b G)

theorem matrix_m (D:Ω→Bounded X)
    (h:Measurable (fun z:(Ω × X) × X=>(D z.1.1).val z.1.2 z.2))
    (v w:Lp ℂ 2 ν):Measurable (fun t=>⟪v,operator ν (D t) w⟫):=by
  have a:Measurable (fun z:Ω × X=>∫ y,(D z.1).val z.2 y*w y ∂ν):=
    (h.mul ((Lp.stronglyMeasurable w).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have b:Measurable (fun z:Ω × X=>conj (v z.2)):=
    Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  have e (t:Ω):⟪v,operator ν (D t) w⟫=∫ x,(∫ y,(D t).val x y*w y ∂ν)*conj (v x) ∂ν:=by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [operator_coe ν (D t) w] with x k
    rw [RCLike.inner_apply,k]
  simp_rw [e]
  exact (a.mul b).stronglyMeasurable.integral_prod_right'.measurable

end Band

end UV.WilsonForm
