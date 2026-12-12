import UV.SpinorSpectralTaylor

noncomputable section
namespace UV.SpinorSpectral
open MeasureTheory Set Filter Real
open scoped Topology ContDiff RealInnerProductSpace

def symbol (f : ℝ → ℝ) (c : ℝ) (k : DiracMomentum) := 2*f (‖k‖^2)+c

/-- Arbitrary escaping momenta on the selected plane. There is no limit
hypothesis on their directions relative to the fixed transfer. -/
theorem Data.transfer {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ → ℝ}
    (D : Data μ a) {b : ℝ} (hb : 0<b) (c : ℝ) {q : DiracMomentum} (hq : q ≠ 0)
    {ι : Type*} {l : Filter ι} {k : ι → DiracMomentum}
    (hr : Tendsto (fun i => ‖k i‖) l atTop) :
    let F := symbol (weight μ a b) c
    Tendsto (fun i => ‖k i‖^2 * (F (k i+q)+F (k i-q)-2*F (k i)) -
      4*‖q‖^2*(1-2*(⟪k i,q⟫/(‖k i‖*‖q‖))^2)) l (𝓝 0) := by
  let dplus (i : ι) := 2*⟪k i,q⟫+‖q‖^2
  let dminus (i : ι) := -(2*⟪k i,q⟫)+‖q‖^2
  have H : ∀ᶠ i in l, |dplus i| ≤ (2*‖q‖+‖q‖^2)*‖k i‖ ∧
      |dminus i| ≤ (2*‖q‖+‖q‖^2)*‖k i‖ := by
    filter_upwards [hr.eventually (eventually_ge_atTop (1:ℝ))] with i hi
    have h : |2*⟪k i,q⟫|+|‖q‖^2| ≤ (2*‖q‖+‖q‖^2)*‖k i‖ := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg ‖q‖)]
      nlinarith [abs_real_inner_le_norm (k i) q, mul_le_mul_of_nonneg_left hi (sq_nonneg ‖q‖)]
    exact ⟨(abs_add_le _ _).trans h,(abs_add_le _ _).trans (by rw [abs_neg]; exact h)⟩
  have h := D.slope_limits hb
  have p := offset_limit (D.smooth hb) h.2 hr (d:=dplus) (H.mono fun _ i => i.1)
  have m := offset_limit (D.smooth hb) h.2 hr (d:=dminus) (H.mono fun _ i => i.2)
  have a₁ := ((h.1.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hr)).sub_const 1).const_mul (4*‖q‖^2)
  have a₂ := ((tendsto_inv_atTop_zero.comp hr).pow 2).const_mul (2*‖q‖^4)
  have u := ((p.add m).add a₁).sub a₂
  norm_num at u
  apply u.congr'
  filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  have hq' := norm_pos_iff.mpr hq
  simp only [symbol,dplus,dminus,norm_add_sq_real,norm_sub_sq_real]
  simp only [add_assoc,sub_eq_add_neg]
  field_simp
  ring

end UV.SpinorSpectral
