import UV.SpinDepthScale

/-! Uniform lattice and supremum estimates for every finite-order spatial
mark of the reference spinor, including translated straight links. -/
noncomputable section
open Matrix Real MeasureTheory
open scoped Matrix.Norms.L2Operator SchwartzMap

namespace UV.SectorPlane

/-- Preserve the *given* lattice bound through Wilson averaging. -/
private theorem wilson_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] (P : ℤ × ℤ × ℤ → Spatial) (f : 𝓢(Spatial,E)) (d : ℕ)
    {B : ℝ} (hs : SchwartzMap.seminorm ℝ 0 d f ≤ B)
    (hh : ∀ y, Summable (fun k => ‖iteratedFDeriv ℝ d f (P k+y)‖) ∧
      (∑' k, ‖iteratedFDeriv ℝ d f (P k+y)‖) ≤ B)
    (u : Fin d → UnitVector Spatial) (b : Spatial) (q : Fin d → Spatial) :
    (∀ k, ‖gradedWilsonMark f u b q k‖ ≤ B) ∧
      Summable (fun k => ‖gradedWilsonMark f u b q (P k)‖) ∧
      (∑' k, ‖gradedWilsonMark f u b q (P k)‖) ≤ B := by
  let μ := twoBandPathFractions d
  let v := fun s : Fin d → ℝ => b+∑ j, s j • q j
  let F := fun k : Spatial => iteratedFDeriv ℝ d f k (fun i => (u i).val)
  let C := B
  have hn (x) : ‖F x‖ ≤ ‖iteratedFDeriv ℝ d f x‖ := by
    simpa only [fun i => (u i).property,Finset.prod_const_one,mul_one] using
      (iteratedFDeriv ℝ d f x).le_opNorm (fun i => (u i).val)
  have hC (x) : ‖F x‖ ≤ C := (hn x).trans ((f.norm_iteratedFDeriv_le_seminorm ℝ d x).trans hs)
  have hFc : Continuous F :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => Spatial) E (fun i => (u i).val)).continuous.comp
      (f.smooth (n := (d:ℕ∞))).continuous_iteratedFDeriv'
  have hF (x : Spatial) : Integrable (fun s => F (x+v s)) μ := by
    refine (integrable_const C).mono' (hFc.comp (by unfold v; fun_prop)).aestronglyMeasurable (ae_of_all _ (fun s => hC _))
  have hle (x : Spatial) : ‖gradedWilsonMark f u b q x‖ ≤ ∫ s, ‖F (x+v s)‖ ∂μ :=
    norm_integral_le_integral_norm _
  refine ⟨fun x => (hle x).trans ((integral_mono (hF x).norm (integrable_const C) (fun _ => hC _)).trans_eq (by simp [μ,C])),?_⟩
  have hfinite (S : Finset (ℤ × ℤ × ℤ)) : ∑ k ∈ S, ‖gradedWilsonMark f u b q (P k)‖ ≤ B := by
    apply (Finset.sum_le_sum (fun k _ => hle (P k))).trans
    rw [←integral_finset_sum S (fun k _ => (hF (P k)).norm)]
    apply (integral_mono (integrable_finset_sum S (fun k _ => (hF (P k)).norm)) (integrable_const B) (fun s => ?_)).trans_eq (by simp [μ])
    exact (Finset.sum_le_sum (fun k _ => hn (P k + v s))).trans (((hh (v s)).1.sum_le_tsum S (fun k _ => norm_nonneg _)).trans (hh _).2)
  have ht := summable_of_sum_le (fun k => norm_nonneg (gradedWilsonMark f u b q (P k))) hfinite
  exact ⟨ht,ht.tsum_le_of_sum_le hfinite⟩

/-- No dependence on shifts, momenta or unit directions. The same finite
power works at any fixed mark order, with an order-dependent constant. -/
theorem spin_depth_bounds (S : SpinClifford) (v : ℝ) {κ L₁ L₂ L₃ : ℝ}
    (hκ : 0<κ) (h₁ : 0<L₁) (h₂ : 0<L₂) (h₃ : 0<L₃) (d : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r : ℝ, ∀ (hr : 0<r), r≤1 →
      let f := (spinHopping S v hκ hr).symbol
      let P := repairTorusMomentum L₁ L₂ L₃
      let B := C*r⁻¹^6
      SchwartzMap.seminorm ℝ 0 d f ≤ B ∧
      (∀ y, Summable (fun k => ‖iteratedFDeriv ℝ d f (P k+y)‖) ∧
        (∑' k, ‖iteratedFDeriv ℝ d f (P k+y)‖) ≤ B) ∧
      ∀ (u : Fin d → UnitVector Spatial) (b : Spatial) (q : Fin d → Spatial),
        (∀ k, ‖gradedWilsonMark f u b q k‖ ≤ B) ∧
        Summable (fun k => ‖gradedWilsonMark f u b q (P k)‖) ∧
        (∑' k, ‖gradedWilsonMark f u b q (P k)‖) ≤ B := by
  obtain ⟨K,hK,decay⟩ := spin_decay S v hκ d
  obtain ⟨M,hM,shell⟩ := graded_lattice_weights h₁ h₂ h₃
  refine ⟨K*(1+M),by positivity,?_⟩
  intro r hr hr1 f P B
  have hB : 0≤B := by dsimp [B]; positivity
  have hmax : K*r⁻¹^6≤B := by
    unfold B
    gcongr
    exact le_mul_of_one_le_right hK (by linarith)
  have hdec (x : Spatial) : (1+‖x‖)^5*‖iteratedFDeriv ℝ d f x‖ ≤ K*r⁻¹^6 := decay r hr hr1 x
  have hs : SchwartzMap.seminorm ℝ 0 d f ≤ B := by
    apply SchwartzMap.seminorm_le_bound ℝ 0 d f hB
    intro x
    rw [pow_zero,one_mul]
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀
      (le_add_of_nonneg_right (norm_nonneg _)))).trans ((hdec x).trans hmax)
  have hh (y : Spatial) : Summable (fun k => ‖iteratedFDeriv ℝ d f (P k+y)‖) ∧
      (∑' k, ‖iteratedFDeriv ℝ d f (P k+y)‖) ≤ B := by
    have le (k) : ‖iteratedFDeriv ℝ d f (P k+y)‖ ≤ (K*r⁻¹^6)*gradedSamplingWeight (P k+y) := by
      unfold gradedSamplingWeight
      rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
      exact hdec _
    have sm := (shell y).1.mul_left (K*r⁻¹^6)
    have sh := sm.of_nonneg_of_le (fun k => norm_nonneg _) le
    refine ⟨sh,(sh.tsum_le_tsum le sm).trans ?_⟩
    rw [tsum_mul_left]
    apply (mul_le_mul_of_nonneg_left (shell y).2 (by positivity : 0≤K*r⁻¹^6)).trans
    calc
      _ ≤ (K*r⁻¹^6)*(1+M) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
      _ = B := by dsimp [B]; ring
  exact ⟨hs,hh,wilson_bound P f d hs hh⟩

end UV.SectorPlane
