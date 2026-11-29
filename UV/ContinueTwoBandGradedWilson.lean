import UV.ContinueTwoBandGradedSchwartz

/-! Wilson contact averages on the complete reciprocal lattice. Unit spatial
directions and the normalized straight-segment fractions remain in the
matrix-valued integrand. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Set Finset
open scoped SchwartzMap Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]

def gradedWilsonMark (f : 𝓢(Spatial,E)) {d : ℕ} (u : Fin d → UnitVector Spatial)
    (b : Spatial) (q : Fin d → Spatial) (k : Spatial) : E :=
  ∫ s, iteratedFDeriv ℝ d f (k+(b+∑ j, s j • q j)) (fun i => (u i).val) ∂twoBandPathFractions d

theorem graded_wilson_lattice_bounds {L₁ L₂ L₃ : ℝ} (h₁ : 0<L₁) (h₂ : 0<L₂) (h₃ : 0<L₃)
    (f : 𝓢(Spatial,E)) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Fin d → UnitVector Spatial) (b : Spatial) (q : Fin d → Spatial),
      (∀ k, ‖gradedWilsonMark f u b q k‖ ≤ SchwartzMap.seminorm ℝ 0 d f) ∧
      Summable (fun k => ‖gradedWilsonMark f u b q (repairTorusMomentum L₁ L₂ L₃ k)‖) ∧
      (∑' k, ‖gradedWilsonMark f u b q (repairTorusMomentum L₁ L₂ L₃ k)‖) ≤ B := by
  obtain ⟨B,hB,hh⟩ := graded_schwartz_lattice_derivatives h₁ h₂ h₃ f d
  refine ⟨B,hB,fun u b q => ?_⟩
  let P := repairTorusMomentum L₁ L₂ L₃
  let μ := twoBandPathFractions d
  let v := fun s : Fin d → ℝ => b+∑ j, s j • q j
  let F := fun k : Spatial => iteratedFDeriv ℝ d f k (fun i => (u i).val)
  let C := SchwartzMap.seminorm ℝ 0 d f
  have hn (x) : ‖F x‖ ≤ ‖iteratedFDeriv ℝ d f x‖ := by
    simpa only [fun i => (u i).property,Finset.prod_const_one,mul_one] using
      (iteratedFDeriv ℝ d f x).le_opNorm (fun i => (u i).val)
  have hC (x) : ‖F x‖ ≤ C := (hn x).trans (f.norm_iteratedFDeriv_le_seminorm ℝ d x)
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

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The common-momentum onsite subtraction is absolutely integrable on the
original full frequency line times the actual shifted spatial torus lattice.
This applies to every matrix-valued Schwartz hopping symbol. -/
theorem graded_relative_schwartz_lattice {m L₁ L₂ L₃ : ℝ} (hm : 0<m)
    (h₁ : 0<L₁) (h₂ : 0<L₂) (h₃ : 0<L₃) (A : Spatial → GradedHopping ι)
    (f : 𝓢(Spatial,Matrix ι ι ℂ)) (hf : ∀ k, (A k).hop = f k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (b : ℕ → ℝ) (c : ℕ → Spatial) (n : ℕ),
    let W := fun p : ℝ × (ℤ × ℤ × ℤ) => gradedRelativeTrace
      (fun j => A (repairTorusMomentum L₁ L₂ L₃ p.2+c j)) m b n p.1
    Integrable W (volume.prod count) ∧ (∫ p, ‖W p‖ ∂volume.prod count) ≤
      (Fintype.card ι:ℝ)*(max 1 m⁻¹)^n*(Real.pi/m)*(n*B) := by
  obtain ⟨B,hB,hh⟩ := graded_schwartz_lattice_derivatives h₁ h₂ h₃ f 0
  simp only [norm_iteratedFDeriv_zero] at hh
  refine ⟨B,hB,fun b c n => ?_⟩
  let P := repairTorusMomentum L₁ L₂ L₃
  let Z := fun j (k : ℤ × ℤ × ℤ) => A (P k+c j)
  have hi (j) : Integrable (fun k => ‖(Z j k).hop‖) count := by
    rw [integrable_count_iff]
    simpa only [Z,hf,norm_norm,P] using (hh (c j)).1
  have h := graded_relative_lattice_integral hm Z b n (fun j _ => hi j)
  have hb (j) : (∫ k, ‖(Z j k).hop‖ ∂count) ≤ B := by
    rw [integral_countable' (hi j)]
    simpa only [measureReal_def,count_singleton,ENNReal.toReal_one,one_smul,Z,hf,P] using (hh (c j)).2
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  exact (Finset.sum_le_sum (fun j _ => hb j)).trans_eq (by simp)

end UV.SectorPlane
