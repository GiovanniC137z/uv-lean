import UV.OpticalEndpointLightTight

/-! A compact and injective form embedding has a genuine bottom, also after restriction to a nonzero closed subspace. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Resolution
open UV.WilsonForm UV.WilsonForm.Lowest ContinuousLinearMap
variable {V Z:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace V]

structure Compact (J:V→L[ℂ] Z):Prop where
  one:Function.Injective J
  cost:∀ v,‖J v‖≤‖v‖
  extract:∀ x:ℕ→V,∀ C:ℝ,(∀ i,‖x i‖≤C)→∃ u:ℕ→ℕ,StrictMono u ∧ CauchySeq (fun i=>J (x (u i)))

def channel (J:V→L[ℂ] Z):Closed J.toLinearMap (inner ℂ):=
  ⟨V,LinearMap.id,J,Function.surjective_id.denseRange,fun _=>rfl,fun _ _=>rfl⟩

variable {J:V→L[ℂ] Z} (h:Compact J)
include h
omit [CompleteSpace V] in
theorem inf [Nontrivial V]:∃ μ:ℝ,1≤μ ∧ Bottom J.toLinearMap (inner ℂ) μ:=by
  have p:Pairing (inner ℂ (E:=V)):=⟨fun _ _=>inner_conj_symm ..,inner_add_left,fun x y c=>inner_smul_left x y c⟩
  obtain ⟨u,e⟩:=exists_ne (0:V)
  have z:0<‖J u‖:=norm_pos_iff.mpr ((map_ne_zero_iff J h.one).mpr e)
  refine ⟨_,bottom p h.one ⟨((‖J u‖⁻¹:ℝ):ℂ) • u,?_⟩ (μ:=1) ?_⟩
  · change ‖J _‖=1
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ z.ne']
  intro x
  rw [one_mul,←RCLike.re_eq_complex_re,←norm_sq_eq_re_inner]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.cost x) _

theorem tight {μ:ℝ} (b:Bottom J.toLinearMap (inner ℂ) μ):Tight (channel J) μ:=by
  intro x u v
  change Tendsto (fun i=>‖x i‖^2) atTop (𝓝 μ) at u
  obtain ⟨C,c⟩:=u.bddAbove_range
  obtain ⟨l,s,w⟩:=h.extract x (√C) (fun i=>le_sqrt_of_sq_le (c (mem_range_self i)))
  refine ⟨l,s,cauchySeq_tendsto_of_complete ?_⟩
  rw [cauchySeq_iff_tendsto_dist_atTop_0,←prod_atTop_atTop_eq] at w ⊢
  have t:Tendsto (fun i=>deficit (channel J) μ (x (l i))) atTop (𝓝 0):=by
    simpa only [deficit,channel,LinearMap.id_apply,Function.comp_def,one_pow,mul_one,sub_self] using
      (u.sub ((v.pow 2).const_mul μ)).comp s.tendsto_atTop
  have p:=(((t.comp tendsto_fst).add (t.comp tendsto_snd)).const_mul 2).add ((w.pow 2).const_mul μ)
  simp only [Function.comp_apply,zero_pow (show (2:ℕ)≠0 by decide),add_zero,mul_zero] at p
  have a:=p.sqrt
  rw [sqrt_zero] at a
  apply squeeze_zero (fun _=>dist_nonneg) _ a
  intro i
  simp only [dist_eq_norm,←map_sub]
  apply le_sqrt_of_sq_le
  have k:=parallelogram (channel J) b (x (l i.1)) (x (l i.2))
  exact sub_le_iff_le_add.mp k

end Resolution

end UV.RadialLight
