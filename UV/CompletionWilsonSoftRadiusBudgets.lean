import UV.CompletionWilsonSoftRadiusQuadrature

/-! Fixed-radius polynomial bounds for the actual electric derivatives.

The constants are uniform in the allowed physical histories and the
carrier cutoff. The unmarked source is bounded on the whole real
electric axis. Thus the generic Fredholm Cauchy estimate produces a
polynomial in finitely many actual interval moments, rather than an
unproved exponential integrability requirement on a rough photon field.
-/

noncomputable section
open MeasureTheory Finset Filter Set Matrix
open scoped Topology
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge
open private UV.WilsonCharge.general_slot_marks from UV.WilsonPhotonMarkBudget

namespace UV.WilsonSoft

private abbrev Mtorus := normalizedTorusVolume

theorem soft_radius_trace_slot_uniform {R : ℝ} (hR : 1 ≤ R) (M w : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l ∈ Icc (1 : ℝ) 2,
      ‖((-2 * w * (2 * Real.pi * R) ^ 4 * boxKernel R l / M : ℝ) : ℂ)‖ ≤ C := by
  obtain ⟨K, hK, bound⟩ := boxKernel_uniform_upper
  refine ⟨|-2 * w * (2 * Real.pi * R) ^ 4 / M| * K,
    mul_nonneg (abs_nonneg _) hK, ?_⟩
  intro l hl
  rw [Complex.norm_real, Real.norm_eq_abs,
    show -2 * w * (2 * Real.pi * R) ^ 4 * boxKernel R l / M =
      (-2 * w * (2 * Real.pi * R) ^ 4 / M) * boxKernel R l by ring,
    abs_mul]
  exact mul_le_mul_of_nonneg_left (bound hR hl) (abs_nonneg _)

theorem soft_radius_mark_majorants {R : ℝ} (hR : 1 ≤ R) (M : ℝ)
    {w : ℝ} (hw : 0 ≤ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin 4 → ℝ), (∀ j, h j ∈ Icc (1 : ℝ) 2) →
      ∀ {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
        (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
        (n : ℕ) (e : ℝ) (B : Fin 4 → Bool → ℝ),
        (∀ j b, ‖phaseLp (mx j b) (mom j b) n e‖ ≤ B j b) →
        (∀ j b, ‖∫ x, phaseMark n e (X j b x) ∂Mtorus‖ ≤ B j b) →
        ‖softRadiusMeasuredSource hR M w h mx mom n e‖ ≤ C * sumB B := by
  obtain ⟨T, hT, traceBound⟩ := soft_radius_trace_slot_uniform hR M w
  let K := softUniformLegBound R M w
  let C := max K T
  have hK : 0 ≤ K := soft_uniform_leg_bound_nonneg R M w
  have hC : 0 ≤ C := hK.trans (le_max_left ..)
  refine ⟨C, hC, ?_⟩
  intro h hh X mx mom n e B hb hm
  have leg (j : Fin 4) (b : Bool) :
      ‖softFourierLeg (softPrincipalInverse R M) (soft_principal_inverse_square hR M)
        j ((if b then 1 else -1) * h j / R)
        (wilsonVisitSpin j (if b then 1 else -1) (h j) w)
        (phaseLp (mx j b) (mom j b) n e)‖ ≤ C * B j b := by
    have hs : |if b then (1 : ℝ) else -1| = 1 := by cases b <;> norm_num
    exact (soft_fourier_leg_uniform hR M hw (hh j).1 hs j _).trans
      (mul_le_mul (le_max_left ..) (hb j b) (norm_nonneg _) hC)
  have tr (j : Fin 4) :
      ‖((-2 * w * (2 * Real.pi * R) ^ 4 * boxKernel R (h j) / M : ℝ) : ℂ)‖ ≤ C :=
    (traceBound _ (hh j)).trans (le_max_right ..)
  have sumBound (f : Fin 4 → ℝ)
      (hf : ∀ j, f j ≤ C * (B j true + B j false)) :
      (∑ j, f j) ≤ C * sumB B := by
    simpa only [sumB, Finset.mul_sum] using Finset.sum_le_sum (fun j _ => hf j)
  apply max_le
  · change ‖softRadiusFirstWeight R M w h (fun j b x => phaseMark n e (X j b x))‖ ≤ _
    apply (norm_sum_le _ _).trans (sumBound _ _)
    intro j
    rw [norm_mul]
    exact mul_le_mul (tr j)
      ((norm_add_le _ _).trans (add_le_add (hm j true) (hm j false))) (norm_nonneg _) hC
  · change ‖softRadiusMarkHS hR M w h (fun j b => phaseLp (mx j b) (mom j b) n e)‖ ≤ _
    apply (norm_sum_le _ _).trans (sumBound _ _)
    intro j
    apply (norm_add_le _ _).trans
    apply (add_le_add ?_ ?_).trans_eq (mul_add C (B j true) (B j false)).symm
    · simpa only [if_true, one_mul] using leg j true
    · simpa only [Bool.false_eq_true, if_false, neg_one_mul] using leg j false

theorem soft_radius_mark_norm_budget {R : ℝ} (hR : 1 ≤ R) (M : ℝ)
    {w : ℝ} (hw : 0 ≤ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin 4 → ℝ), (∀ j, h j ∈ Icc (1 : ℝ) 2) →
      ∀ {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
        (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
        (n : ℕ) (e : ℝ),
        ‖softRadiusMeasuredSource hR M w h mx mom n e‖ ≤ C * markSize X n := by
  obtain ⟨C, hC, bound⟩ := soft_radius_mark_majorants hR M hw
  refine ⟨C, hC, ?_⟩
  intro h hh X mx mom n e
  exact bound h hh mx mom n e (fun j b => powerSize (X j b) n)
    (fun j b => (UV.WilsonCharge.general_slot_marks (mx j b) (mom j b) n e).1)
    (fun j b => (UV.WilsonCharge.general_slot_marks (mx j b) (mom j b) n e).2)

/-- One polynomial interval-moment majorant controls the actual
electric derivatives of every finite cutoff and of its source limit. -/
theorem soft_radius_sample_response_bounds {R : ℝ} (hR : 1 ≤ R) (M : ℝ)
    {w : ℝ} (hw : 0 ≤ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Fin 4 → ℝ), (∀ j, h j ∈ Icc (1 : ℝ) 2) →
      ∀ {X : Fin 4 → Bool → Torus → ℝ} (mx : ∀ j b, Measurable (X j b))
        (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus)
        (n : ℕ) (e : ℝ),
        (∀ s : Finset TorusMode,
          ‖iteratedDeriv n (fun v => softRadiusSampleWeight s R M w h
            (fun j b x => phaseMark 0 v (X j b x))) e‖ ≤ responseMajorant C X n) ∧
          ‖iteratedDeriv n (softRadiusMeasuredWeight hR M w h mx mom) e‖ ≤
            responseMajorant C X n := by
  obtain ⟨C, hC, bound⟩ := soft_radius_mark_norm_budget hR M hw
  refine ⟨C, hC, ?_⟩
  intro h hh X mx mom n e
  let f := softRadiusMeasuredSource hR M w h mx mom 0
  obtain ⟨sm, marks⟩ := soft_radius_source_smooth hR M w h mx mom
  have b (k : ℕ) : ‖iteratedDeriv k f e‖ ≤ C * markSize X k := by
    rw [show iteratedDeriv k f = _ from marks k]
    exact bound h hh mx mom k e
  have hb := real_charge_cauchy_bound sm e n b
  simp only [mark_size_zero] at hb
  refine ⟨fun s => ?_, hb.2⟩
  rw [soft_radius_sample_curve_cut hR M w h mx mom s]
  exact hb.1 (spinBox s)

end UV.WilsonSoft
