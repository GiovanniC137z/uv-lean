import UV.ZeroBoxUniformMesh

/-! Local transverse polarizations in the three spatial coordinates. A degenerate projection still returns a unit vector. Continuity is used only on the chosen patch, away from the omitted harmonic. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.BoxLimit.Uniform

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.CommonSink UV.SectorPlane.CTPacketGraph
local notation "V" => OSFourSpace

open scoped Submodule

abbrev Pol := UnitVector Spatial

def project (p : Spatial) (b : Pol) := (ℝ ∙ p)ᗮ.starProjection b.val

theorem projected (p : Spatial) (b : Pol) : ⟪p,project p b⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    ((ℝ ∙ p)ᗮ.starProjection_apply_mem _)

theorem projected_self {p : Spatial} {b : Pol} (h : ⟪p,b.val⟫ = 0) :
    project p b = b.val :=
  Submodule.starProjection_eq_self_iff.mpr
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h)

theorem project_cont {p : Spatial} (hp : p ≠ 0) (b : Pol) :
    ContinuousAt (fun v => project v b) p := by
  simp only [project,Submodule.starProjection_orthogonal_val,Submodule.starProjection_singleton]
  fun_prop (disch := first | exact hp | positivity | simp [hp])

theorem unit_perp (p : Spatial) : ∃ b : Pol, ⟪p,b.val⟫ = 0 := by
  by_cases h : p = 0
  · exact ⟨spectralMarkSpatialUnit 0,by rw [h,inner_zero_left]⟩
  have k := (ℝ ∙ p).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton h,finrank_euclideanSpace,Fintype.card_fin] at k
  obtain ⟨w,hw⟩ := (Module.finrank_pos_iff_exists_ne_zero (R:=ℝ)
    (M:=↥((ℝ ∙ p)ᗮ))).mp (by omega)
  have hn : w.val ≠ 0 := fun z => hw (Subtype.ext z)
  refine ⟨polar w.val hn, ?_⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    ((ℝ ∙ p)ᗮ.smul_mem _ w.property)

theorem parallel_perp (b : Pol) {p : Spatial} (h : project p b = 0) :
    ⟪p,(unit_perp b.val).choose.val⟫ = 0 := by
  let t := ⟪p,b.val⟫ / ‖p‖ ^ 2
  have eq : t • p = b.val := by
    simp only [project,Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_singleton,sub_eq_zero] at h
    exact h.symm
  have ht : t ≠ 0 := by
    intro he
    have hn := b.property
    rw [←eq,he,zero_smul,norm_zero] at hn
    exact zero_ne_one hn
  apply (mul_eq_zero.mp _).resolve_left ht
  rw [←real_inner_smul_left,eq]
  exact (unit_perp b.val).choose_spec

def steer (b : Pol) (p : Spatial) : Pol :=
  if h : project p b ≠ 0 then polar _ h else (unit_perp b.val).choose

theorem perpendicular (b : Pol) (p : Spatial) : ⟪p,(steer b p).val⟫ = 0 := by
  unfold steer
  split
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      ((ℝ ∙ p)ᗮ.smul_mem _ ((ℝ ∙ p)ᗮ.starProjection_apply_mem _))
  next hn => exact parallel_perp b (not_not.mp hn)

theorem steer_fixed {p : Spatial} {b : Pol} (h : ⟪p,b.val⟫ = 0) : steer b p = b := by
  have hn : project p b ≠ 0 := norm_ne_zero_iff.mp
    (by rw [projected_self h,b.property];exact one_ne_zero)
  apply Subtype.ext
  rw [steer,dif_pos hn]
  simp only [polar,projected_self h,b.property,inv_one,one_smul]

theorem steer_cont {p : Spatial} (hp : p ≠ 0) {b : Pol} (hn : project p b ≠ 0) :
    ContinuousAt (steer b) p := by
  have hc := project_cont hp b
  apply tendsto_subtype_rng.mpr
  change ContinuousAt (fun v => (steer b v).val) p
  apply ((hc.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul hc).congr
  filter_upwards [hc.eventually_ne hn] with v hv
  simp only [steer,dif_pos hv,polar]

theorem local_chart {p : Spatial} (hp : p ≠ 0) {b : Pol} (h : ⟪p,b.val⟫ = 0) :
    steer b p = b ∧ ContinuousAt (steer b) p ∧
      ∀ v : Spatial, ⟪v,(steer b v).val⟫ = 0 :=
  ⟨steer_fixed h,steer_cont hp (norm_ne_zero_iff.mp
    (by rw [projected_self h,b.property];exact one_ne_zero)),perpendicular b⟩

end UV.BoxLimit.Uniform
