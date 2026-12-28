import UV.ZeroRayDouble

/-! The directional test allows the external momenta to turn while the mesh shrinks. The polarization vectors and the limiting direction stay of unit norm. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Topology Matrix.Norms.L2Operator
namespace UV.DoubleSoft

set_option maxHeartbeats 1400000

variable {A : ℝ} {F : K → K → ℂ}

theorem Two.stable (h : Two A F) (u : UnitVector K) {x : K} (hx : x≠0) :
    ‖F x (-x)/(‖x‖:ℂ)^2 - F (‖x‖ • u.val) (-(‖x‖ • u.val))/(‖x‖:ℂ)^2‖ ≤
      2*A*‖‖x‖⁻¹ • x - u.val‖ := by
  let y := ‖x‖ • u.val
  have hy : ‖y‖=‖x‖ := by unfold y; rw [norm_smul,u.property,norm_norm,mul_one]
  have hn := norm_pos_iff.mpr hx
  have h₁ := h.first y (x-y) (-x)
  have h₂ := h.second y (-y) ((-x)-(-y))
  rw [show y+(x-y)=x by abel,norm_neg] at h₁
  rw [show -y+(-x- -y) = -x by abel,hy,show -x- -y = -(x-y) by abel,norm_neg] at h₂
  have he : ‖x-y‖ = ‖x‖ * ‖‖x‖⁻¹ • x - u.val‖ := by
    calc
      _ = ‖‖x‖ • (‖x‖⁻¹ • x-u.val)‖ := by rw [smul_sub,smul_inv_smul₀ hn.ne']
      _ = _ := by rw [norm_smul,norm_norm]
  rw [←sub_div,norm_div,norm_pow,Complex.norm_real,norm_norm,div_le_iff₀ (by positivity)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F y (-x)) _).trans
    ((add_le_add h₁ h₂).trans_eq (by rw [he];ring))

theorem Two.limit (h : Two A F) (u : UnitVector K) :
    ∃ z : ℂ, ∀ (k : ℕ → K), Tendsto k atTop (𝓝 0) →
      (∀ n,k n≠0) → Tendsto (fun n => ‖k n‖⁻¹ • k n) atTop (𝓝 u.val) →
      Tendsto (fun n => F (k n) (-k n)/(‖k n‖:ℂ)^2) atTop (𝓝 z) := by
  let w : UnitVector K := ⟨-u.val,by rw [norm_neg,u.property]⟩
  obtain ⟨z,hz⟩ := h.ray u w
  refine ⟨z,?_⟩
  intro k hk hn hv
  have ht : Tendsto (fun n => ‖k n‖) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hk.norm,
      .of_forall fun n => norm_pos_iff.mpr (hn n)⟩
  have hj := hz.comp ht
  simp only [Function.comp_def,w,smul_neg] at hj
  have h0 : Tendsto (fun n => F (k n) (-k n)/(‖k n‖:ℂ)^2 -
      F (‖k n‖ • u.val) (-(‖k n‖ • u.val))/(‖k n‖:ℂ)^2) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => h.stable u (hn n))
    simpa using (hv.sub_const u.val).norm.const_mul (2*A)
  simpa only [sub_add_cancel,zero_add] using h0.add hj

end UV.DoubleSoft