import UV.ContinueTwoBandGradedWilson

/-! Absolute trace integrals for spatially marked dressed words, including
a single odd Wilson contact. The grading is fixed across spatial momenta. -/

noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Matrix
open scoped SchwartzMap Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

theorem graded_wilson_odd (β : Mat) (f : 𝓢(Spatial,Mat))
    (h : ∀ k, β*f k = -(f k*β)) {d : ℕ} (u : Fin d → UnitVector Spatial)
    (b : Spatial) (q : Fin d → Spatial) (x : Spatial) :
    β*gradedWilsonMark f u b q x = -(gradedWilsonMark f u b q x*β) := by
  let L : Mat →L[ℝ] Mat := (ContinuousLinearMap.mul ℝ Mat) β + (ContinuousLinearMap.mul ℝ Mat).flip β
  have hL (z : Mat) : L z = β*z+z*β := rfl
  have hz : L ∘ f = fun _ => 0 := funext fun k => by change β*f k+f k*β=0; rw [h]; abel
  let U := fun j => (u j).val
  let v := fun s : Fin d → ℝ => x+(b+∑ j, s j • q j)
  let F := fun z : Spatial => iteratedFDeriv ℝ d f z U
  have hz' (k : Spatial) : L (F k)=0 := by
    have he := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin d => Spatial) Mat => T U)
      (L.iteratedFDeriv_comp_left (f.smooth (n := (d:ℕ∞))).contDiffAt (x := k) (i := d) le_rfl)
    rw [hz,iteratedFDeriv_zero_fun] at he
    exact he.symm
  have hc : Continuous F := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => Spatial) Mat U).continuous.comp
    (f.smooth (n := (d:ℕ∞))).continuous_iteratedFDeriv'
  have hi : Integrable (fun s => F (v s)) (twoBandPathFractions d) := by
    apply (integrable_const (SchwartzMap.seminorm ℝ 0 d f)).mono' (hc.comp (by unfold v; fun_prop)).aestronglyMeasurable
    apply ae_of_all
    intro s
    have hU := (iteratedFDeriv ℝ d f (v s)).le_opNorm U
    simp only [U,fun j => (u j).property,prod_const_one,mul_one] at hU
    exact hU.trans (f.norm_iteratedFDeriv_le_seminorm ℝ d _)
  apply eq_neg_of_add_eq_zero_left
  change L (∫ s, F (v s) ∂twoBandPathFractions d)=0
  rw [←L.integral_comp_comm hi]
  simp_rw [hz']
  simp

variable [Nonempty ι]

theorem GradedHopping.hamiltonian_bound (A : GradedHopping ι) (m : ℝ) :
    ‖A.hamiltonian m‖ ≤ |m|+‖A.hop‖ := by
  have hu : A.beta ∈ unitary Mat := unitary.mem_iff.mpr (by simp only [star_eq_conjTranspose,A.betaHermitian.eq,A.involution,and_self])
  apply (norm_add_le _ _).trans_eq
  rw [norm_smul,CStarRing.norm_of_mem_unitary hu,mul_one,Complex.norm_real,Real.norm_eq_abs]

/-- Integrate the odd single-contact trace on the whole real line and torus
lattice. The derivative mark may have any number of directions and the two
spatial and temporal routings are independent. -/
theorem graded_wilson_contact_trace {m L₁ L₂ L₃ : ℝ} (hm : 0<m) (h₁ : 0<L₁) (h₂ : 0<L₂) (h₃ : 0<L₃)
    (A : Spatial → GradedHopping ι) (β : Mat) (hβ : ∀ k,(A k).beta=β)
    (f : 𝓢(Spatial,Mat)) (hf : ∀ k,(A k).hop=f k) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Fin d → UnitVector Spatial) (b c : Spatial) (q : Fin d → Spatial) (t : ℝ),
    let P := repairTorusMomentum L₁ L₂ L₃
    let W := fun p : ℝ × (ℤ × ℤ × ℤ) =>
      ((A (P p.2+c)).resolvent m (p.1+t)*gradedWilsonMark f u b q (P p.2)).trace
    Integrable W (volume.prod count) ∧ (∫ p, ‖W p‖ ∂volume.prod count) ≤ B := by
  obtain ⟨B,hB,hW⟩ := graded_wilson_lattice_bounds h₁ h₂ h₃ f d
  let H := |m|+SchwartzMap.seminorm ℝ 0 0 f
  let C := (Fintype.card ι:ℝ)*H
  have hC : 0≤C := by dsimp [C,H]; positivity
  refine ⟨C*((Real.pi/m)*B),by positivity,fun u b c q t => ?_⟩
  intro P W
  let V := fun k => gradedWilsonMark f u b q (P k)
  have hodd (k : Spatial) : β*f k = -(f k*β) := by simpa [hβ,hf] using (A k).odd
  have hV (k) : (A (P k+c)).beta*V k = -(V k*(A (P k+c)).beta) := by
    rw [hβ]; exact graded_wilson_odd β f hodd u b q _
  have hH (k) : ‖(A k).hamiltonian m‖ ≤ H := by
    apply ((A k).hamiltonian_bound m).trans
    rw [hf]
    exact add_le_add_left (f.norm_le_seminorm ℝ _) _
  have hM : Measurable W := by
    apply measurable_from_prod_countable_left
    intro k
    change Measurable (fun s : ℝ => ((A (P k+c)).resolvent m (s+t)*V k).trace)
    let R := (A (P k+c)).resolvent m
    have hR : Continuous (fun s : ℝ => R (s+t)) :=
      ((A (P k+c)).resolvent_continuous hm).comp (continuous_id.add continuous_const)
    exact (hR.matrix_mul (continuous_const (y := V k))).matrix_trace.measurable
  let G := fun s : ℝ => (twoBandFrequencyBound m (s+t))^2
  have hG : Integrable G := (measurePreserving_add_right (volume : Measure ℝ) t).integrable_comp_of_integrable
    (twoBand_frequency_integral hm).1
  have hE : (∫ s, G s)=Real.pi/m :=
    ((measurePreserving_add_right (volume : Measure ℝ) t).integral_comp
      (Homeomorph.addRight _).measurableEmbedding _).trans (twoBand_frequency_integral hm).2
  obtain ⟨_,hs,hbound⟩ := hW u b q
  have hiV : Integrable (fun k => ‖V k‖) count := by rw [integrable_count_iff]; simpa only [norm_norm] using hs
  have hb : (∫ k, ‖V k‖ ∂count) ≤ B := by
    rw [integral_countable' hiV]; simpa only [measureReal_def,count_singleton,ENNReal.toReal_one,one_smul] using hbound
  have hi := (hG.mul_prod hiV).const_mul C
  have hle (p : ℝ × (ℤ × ℤ × ℤ)) : ‖W p‖ ≤ C*(G p.1*‖V p.2‖) := by
    apply ((A (P p.2+c)).contact_bound hm (p.1+t) _ (hV _)).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hH _) (Nat.cast_nonneg _))
        (norm_nonneg _)) (sq_nonneg _)).trans_eq
    dsimp only [C,G]; ring
  have hI := hi.mono' hM.aestronglyMeasurable (ae_of_all _ hle)
  refine ⟨hI,(integral_mono hI.norm hi hle).trans ?_⟩
  rw [integral_const_mul,integral_prod_mul G (fun k => ‖V k‖),hE]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) hC

/-- Any retained Wilson contact supplies the spatial sum for the whole
mixed word. The other slots may be scalar or matrix, with individual
uniform bounds. -/
theorem graded_wilson_mixed_trace {m L₁ L₂ L₃ : ℝ} (hm : 0<m) (h₁ : 0<L₁) (h₂ : 0<L₂) (h₃ : 0<L₃)
    (f : 𝓢(Spatial,Mat)) (d r j₀ : ℕ) (hj : j₀ ∈ range (r+2)) (C : ℕ → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (A : ℕ → (ℤ × ℤ × ℤ) → GradedHopping ι)
      (V : ℕ → (ℤ × ℤ × ℤ) → Mat) (t : ℕ → ℝ) (u : Fin d → UnitVector Spatial) (b : Spatial)
      (q : Fin d → Spatial), (∀ k, V j₀ k=gradedWilsonMark f u b q (repairTorusMomentum L₁ L₂ L₃ k)) →
      (∀ j ∈ (range (r+2)).erase j₀, ∀ k, ‖V j k‖ ≤ C j) →
    let W := fun p : ℝ × (ℤ × ℤ × ℤ) => (gradedMixedProduct (fun j => A j p.2) (fun j => V j p.2) m t p.1 (r+2)).trace
    Integrable W (volume.prod count) ∧ (∫ p, ‖W p‖ ∂volume.prod count) ≤ B := by
  obtain ⟨B,hB,hW⟩ := graded_wilson_lattice_bounds h₁ h₂ h₃ f d
  let I := (range (r+2)).erase j₀
  let D := ∏ j ∈ I, max 0 (C j)
  have hD : 0≤D := prod_nonneg (fun _ _ => le_max_left _ _)
  let F := (Fintype.card ι:ℝ)*(m⁻¹)^r*(Real.pi/m)
  have hF : 0≤F := by dsimp [F]; positivity
  refine ⟨F*(B*D),by positivity,fun A V t u b q hs hslot => ?_⟩
  let G := fun k => ∏ j ∈ range (r+2), ‖V j k‖
  have hle (k) : G k ≤ ‖V j₀ k‖*D := by
    unfold G
    rw [←mul_prod_erase _ (fun j => ‖V j k‖) hj]
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _)
      (fun j hj => (hslot j hj k).trans (le_max_right _ _))) (norm_nonneg _)
  have hnn (k) : 0≤G k := prod_nonneg (fun _ _ => norm_nonneg _)
  have h := hW u b q
  have hi : Integrable (fun k => ‖V j₀ k‖) count := by
    rw [integrable_count_iff]; simpa only [hs,norm_norm] using h.2.1
  have hb : (∫ k, ‖V j₀ k‖ ∂count) ≤ B := by
    rw [integral_countable' hi]; simpa only [measureReal_def,count_singleton,ENNReal.toReal_one,one_smul,hs] using h.2.2
  have hI := hi.mul_const D
  have hG : Integrable G count := hI.mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun k => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hnn k)] using hle k)
  have hh := graded_mixed_lattice_integral hm A V t r hG
  refine ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_left ((integral_mono hG hI hle).trans ?_) hF)⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hb hD

end UV.SectorPlane
