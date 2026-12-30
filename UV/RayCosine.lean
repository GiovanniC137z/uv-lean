import UV.RaySphere

/-! Absolute first moments of projections under the actual uniform direction. A sum over the four coordinate projections gives a strictly positive constant. -/

noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise
namespace UV.RayMargin
variable {ι : Type*} [Fintype ι] {L : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin L)
local notation "K" => EuclideanSpace ℝ (Fin L × Fin 4)


def e (i : Fin 4) : V := EuclideanSpace.single i 1
theorem e_unit (i : Fin 4) : ‖e i‖=1 := by simp [e]

def c4 := ∫ t : Sphere, |t.val 0| ∂uniform

theorem cosine (v : V) (hv : ‖v‖=1) :
    (∫ t : Sphere, |⟪v,t.val⟫| ∂uniform) = c4 := by
  let U := (Submodule.span ℝ {e 0-v})ᗮ.reflection
  have hu : U (e 0)=v := Submodule.reflection_sub ((e_unit 0).trans hv.symm)
  let f : Sphere → ℝ := fun t => |⟪v,t.val⟫|
  have hf : Continuous f := (continuous_const.inner continuous_subtype_val).abs
  have hh := integral_map (rotate_cont U).aemeasurable
    (hf.aestronglyMeasurable (μ:=uniform.map (rotate U)))
  rw [(rotation U).map_eq] at hh
  refine hh.trans ?_
  unfold c4
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change |⟪v,U t.val⟫|=_
  rw [←hu,U.inner_map_map]
  simp [e,EuclideanSpace.inner_single_left]

theorem cosine_norm (v : V) :
    (∫ t : Sphere, |⟪v,t.val⟫| ∂uniform) = c4*‖v‖ := by
  by_cases h : v=0
  · simp [h]
  have h0 := norm_pos_iff.mpr h
  have ht := cosine (‖v‖⁻¹ • v) (by simp [norm_smul,h0.ne'])
  simp only [real_inner_smul_left,abs_mul,abs_inv,abs_norm,integral_const_mul] at ht
  rw [←ht]
  field_simp

theorem projection_integrable (v : V) : Integrable (fun t : Sphere => |⟪v,t.val⟫|) uniform := by
  have hc : Continuous (fun t : Sphere => |⟪v,t.val⟫|) := (continuous_const.inner continuous_subtype_val).abs
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem c4_pos : 0<c4 := by
  have h (t : Sphere) : (1:ℝ) ≤ ∑ i, |⟪e i,t.val⟫| := by
    have hu : ‖t.val‖=1 := by simp
    have hz : 1=∑ i,‖t.val i‖^2 := by rw [←EuclideanSpace.norm_sq_eq,hu,one_pow]
    rw [hz]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [e,EuclideanSpace.inner_single_left,starRingEnd_apply,star_trivial,one_mul]
    have hb := PiLp.norm_apply_le t.val i
    rw [hu] at hb
    simpa only [Real.norm_eq_abs] using pow_le_of_le_one (norm_nonneg _) hb (by decide : (2:ℕ)≠0)
  have ht := integral_mono (integrable_const (μ:=uniform) (1:ℝ))
    (integrable_finset_sum Finset.univ (fun i _ => projection_integrable (e i))) h
  rw [integral_finset_sum _ (fun i _ => projection_integrable (e i))] at ht
  simp [cosine_norm,e_unit] at ht
  linarith

end UV.RayMargin
