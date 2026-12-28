import UV.ZeroRaySlope

/-! Two Ward zeros and third charged differences imply a quadratic radial limit. The two external signs are handled independently. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Topology Matrix.Norms.L2Operator
namespace UV.DoubleSoft

set_option maxHeartbeats 1400000

structure Two (A : ℝ) (F : K → K → ℂ) : Prop where
  nn : 0≤A
  left : ∀ y,F 0 y = 0
  right : ∀ x,F x 0 = 0
  first : ∀ x u y, ‖F (x+u) y-F x y‖ ≤ A*‖u‖*‖y‖
  second : ∀ x y v, ‖F x (y+v)-F x y‖ ≤ A*‖v‖*‖x‖
  sumL : ∀ x u y, ‖F (x+u) y-F x y-F u y‖ ≤ A*‖x‖*‖u‖*‖y‖
  sumR : ∀ x y v, ‖F x (y+v)-F x y-F x v‖ ≤ A*‖y‖*‖v‖*‖x‖

variable {A : ℝ} {F : K → K → ℂ}

theorem Two.bound (h : Two A F) (x y : K) : ‖F x y‖ ≤ A*‖x‖*‖y‖ := by
  simpa only [zero_add,h.left,sub_zero] using h.first 0 x y

theorem Two.swap (h : Two A F) : Two A (fun y x => F x y) :=
  ⟨h.nn,h.right,h.left,fun y v x => h.second x y v,fun y x u => h.first x u y,
    fun y v x => h.sumR x y v,fun y x u => h.sumL x u y⟩

theorem Two.slope (h : Two A F) (u : UnitVector K) (y : K) :
    SlopeData (A*‖y‖) (fun t => F (t • u.val) y) := by
  have he (t : ℝ) (ht : 0≤t) : ‖t • u.val‖ = t := by
    rw [norm_smul,u.property,mul_one,Real.norm_of_nonneg ht]
  constructor
  · intro t ht
    exact (h.bound _ _).trans_eq (by rw [he t ht]; ring)
  · intro t s ht hs
    dsimp only
    rw [add_smul]
    exact (h.sumL _ _ _).trans_eq (by rw [he t ht,he s hs]; ring)

theorem Two.separate (h : Two A F) (u v : UnitVector K) {r s t : ℝ}
    (hr : 0<r) (hs : 0<s) (ht : 0<t) :
    ‖F (t • u.val) (r • v.val)/t/r - F (s • u.val) (r • v.val)/s/r‖ ≤ A*(t+s) := by
  have hh := slope_compare (mul_nonneg h.nn (norm_nonneg _)) (h.slope u (r • v.val)) hs ht
  rw [norm_smul,v.property,mul_one,Real.norm_of_nonneg hr.le] at hh
  rw [←sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_le_iff₀ hr]
  exact hh.trans_eq (by ring)

theorem Two.compare (h : Two A F) (u v : UnitVector K) {s t : ℝ}
    (hs : 0<s) (ht : 0<t) :
    ‖F (t • u.val) (t • v.val)/(t:ℂ)^2 -
      F (s • u.val) (s • v.val)/(s:ℂ)^2‖ ≤ 2*A*(t+s) := by
  have h₁ := h.separate u v ht hs ht
  have h₂ := h.swap.separate v u hs hs ht
  rw [div_div,div_div,←sq] at h₁
  rw [div_div,div_div,←sq,mul_comm (t:ℂ) s] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F (s • u.val) (t • v.val)/((s:ℂ)*t)) _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

theorem Two.ray (h : Two A F) (u v : UnitVector K) :
    ∃ z : ℂ,Tendsto (fun t : ℝ => F (t • u.val) (t • v.val)/(t:ℂ)^2)
      (𝓝[>] 0) (𝓝 z) := by
  let g := fun t : ℝ => F (t • u.val) (t • v.val)/(t:ℂ)^2
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,?_⟩
  intro ε hε
  have hd : Tendsto (fun t : ℝ => 2*A*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (2*A)
  let S := {t : ℝ | 0<t ∧ 2*A*t<ε/2}
  have hh : S ∈ 𝓝[>] (0:ℝ) := inter_mem self_mem_nhdsWithin (hd.eventually_lt_const (half_pos hε))
  refine ⟨g '' S,image_mem_map hh,?_⟩
  rintro _ ⟨t,ht,rfl⟩ _ ⟨s,hs,rfl⟩
  rw [dist_eq_norm]
  exact (h.compare u v hs.1 ht.1).trans_lt (by linarith [ht.2,hs.2])

end UV.DoubleSoft