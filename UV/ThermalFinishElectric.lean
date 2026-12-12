import UV.ThermalFinishSwitch

/-! Common-depth electric graphs. The determinant, all charged loops,
the full chord integral and all independent switch transfers share one
depth. The normalization is a single number, taken after averaging. -/
noncomputable section
open MeasureTheory Real Set
namespace UV.SectorPlane.Instantaneous

variable {δ : Fin 3 → ℝ} {d κ m g c : ℝ} {hd : 0 < d} {hδ : ∀ i, d ≤ δ i}

namespace ElectricLaw

variable (W : ElectricLaw hd hδ (density_pos hd hδ).le)
    (T : ℝ) (hκ : 0 < κ) (hg : |g| < m) (P : Profile)

theorem det_norm (q : ℝ) (u : Depth × Sample) :
    ‖W.det T hκ hg q P.time P.time_meas P.time_bound u‖ =
      (W.det T hκ hg q P.time P.time_meas P.time_bound u).re := by
  have he := (switched_slab_positive T (W.A_at u) (W.P_at u) hg q
    (Real.sqrt_pos.mpr (mul_pos hκ u.1.2.1)) (periods_pos hd hδ 0) (periods_pos hd hδ 1)
    (periods_pos hd hδ 2) P.time P.time_meas P.time_bound (W.A_periodic u)).1
  unfold det
  rw [he,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,Complex.ofReal_re]

theorem det_meas (q : ℝ) : Measurable (W.det T hκ hg q P.time P.time_meas P.time_bound) := by
  have hσ : Measurable (fun u : Depth × Sample => sqrt (κ*(u.1:ℝ))) :=
    (measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).sqrt
  exact Complex.continuous_exp.measurable.comp
    (switched_slab_log_measurable T W.A_measurable W.A_at W.P_measurable W.P_at hσ
      (fun u => Real.sqrt_pos.mpr (mul_pos hκ u.1.2.1)) hg q (periods_pos hd hδ 0)
      (periods_pos hd hδ 1) (periods_pos hd hδ 2) P.time P.time_meas P.time_bound)

def normalization (μ : Measure Depth) (q : ℝ) : ℝ :=
  ∫ u, (W.det T hκ hg q P.time P.time_meas P.time_bound u).re ∂μ.prod W.ν

variable {J V X : Type*} [Fintype J] [Fintype V] {n k M : ℕ} {N : V → ℕ}
    {kind : Fin n ⊕ J → OrderedPhotonKind}

/-- At finite electric order it is the unexpanded zero-charge vacuum
that multiplies the marked coefficient. -/
def term (D : Routed kind X m M N k)
    (p : (Depth × Sample) × Switches k × Modes J V) : ℂ :=
  W.det T hκ hg 0 P.time P.time_meas P.time_bound p.1 * D.switched P δ κ g p.1.1 p.2

def law (μ : Measure Depth) (J V : Type*) [Fintype J] [Fintype V] (k : ℕ) :=
  (μ.prod W.ν).prod (switchedMeasure J V k)

theorem marked_cost (μ : Measure Depth) [IsProbabilityMeasure μ] (hc : 0<c)
    (hmom : Integrable (fun r : Depth => Real.exp (c/(r:ℝ)^3)) μ)
    (V X : Type*) [Fintype V] [Fintype X] (kind : Fin n ⊕ J → OrderedPhotonKind) (M : ℕ) :
    ∃ B : ℝ, ∀ {N : V → ℕ} {k : ℕ} (D : Routed kind X m M N k),
      Integrable (W.term T hκ hg P D) (W.law μ J V k) ∧
      (∫ z, ‖W.term T hκ hg P D z‖ ∂W.law μ J V k) ≤ B * ∏ v, (|g|/m)^(N v) := by
  have hm := (abs_nonneg g).trans_lt hg
  obtain ⟨B,_,hcost⟩ := switched_cost V X P kind hd hδ hκ hm g M
  let n₀ := 2*Fintype.card V+2*Fintype.card J
  let Z := W.det T hκ hg 0 P.time P.time_meas P.time_bound
  let H := fun u : Depth × Sample => (1+(u.1:ℝ)⁻¹)^n₀ * (Z u).re
  have hi : Integrable H (μ.prod W.ν) :=
    (W.depth_average T hκ hg 0 P.time P.time_meas P.time_bound μ hc hmom n₀).1
  refine ⟨B*(∫ u, H u ∂μ.prod W.ν),?_⟩
  intro N k D
  let F := W.term T hκ hg P D
  let C := ∏ v, (|g|/m)^(N v)
  have hF : Measurable F := ((W.det_meas T hκ hg P 0).comp measurable_fst).mul
    (D.switched_meas P δ κ g hm measurable_fst.fst measurable_snd)
  have hf (u : Depth × Sample) :
      Integrable (fun z => F (u,z)) (switchedMeasure J V k) ∧
        (∫ z, ‖F (u,z)‖ ∂switchedMeasure J V k) ≤ B * H u * C := by
    have h := hcost u.1 D
    refine ⟨h.1.const_mul (Z u),?_⟩
    change (∫ z, ‖Z u * D.switched P δ κ g u.1 z‖ ∂switchedMeasure J V k) ≤ _
    simp only [norm_mul,integral_const_mul]
    apply (mul_le_mul_of_nonneg_left h.2 (norm_nonneg (Z u))).trans_eq
    dsimp only [Z,H,C,n₀]
    rw [W.det_norm]
    ring
  obtain ⟨hi',ht⟩ := integrate_slices hF.aestronglyMeasurable ((hi.const_mul B).mul_const C) hf
  refine ⟨hi',ht.trans_eq ?_⟩
  rw [integral_mul_const,integral_const_mul]

/-- Joint absolute convergence at every placement and summability over
the unbounded hopping counts, already integrated over the common depth. -/
theorem marked_summable [DecidableEq V] (μ : Measure Depth) [IsProbabilityMeasure μ] (hc : 0<c)
    (hmom : Integrable (fun r : Depth => Real.exp (c/(r:ℝ)^3)) μ)
    [Fintype X] (kind : Fin n ⊕ J → OrderedPhotonKind) (M : ℕ) (alloc : V → ℕ)
    (count : (N : V → ℕ) → HoppingFourierPlacements alloc N → ℕ)
    (D : (N : V → ℕ) → (f : HoppingFourierPlacements alloc N) → Routed kind X m M N (count N f)) :
    (∀ N f, Integrable (W.term T hκ hg P (D N f)) (W.law μ J V (count N f))) ∧
      Summable (fun N : V → ℕ => ∑ f, ∫ z, ‖W.term T hκ hg P (D N f) z‖ ∂W.law μ J V (count N f)) := by
  classical
  obtain ⟨B,h⟩ := W.marked_cost T hκ hg P μ hc hmom V X kind M
  have hm := (abs_nonneg g).trans_lt hg
  refine ⟨fun N f => (h (D N f)).1,?_⟩
  apply hopping_fourier_allocations_summable alloc (div_nonneg (abs_nonneg g) hm.le)
    ((div_lt_one hm).mpr hg) (fun _ => 1) (fun _ => zero_le_one) B _
    (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
  intro N f
  simpa only [one_mul] using (h (D N f)).2

end ElectricLaw

end UV.SectorPlane.Instantaneous
