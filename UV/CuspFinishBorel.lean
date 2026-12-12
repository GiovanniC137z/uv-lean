import UV.CuspFinishSpectrum
import UV.CuspBasis
import UV.CuspMeasurable

/-! No measurable eigenvalue or eigenvector data are assumed. The full
basis and eigenvalue equations define a Borel graph, and the positive-gap
Lehmann measure is a Borel function of such codes. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real Set MeasureTheory UV.SectorPlane
open scoped ComplexInnerProductSpace ENNReal

private theorem lifted_continuous {d : ℝ} (m : ℝ) (W : domain d →ₗ[ℂ] MatterOccupation)
    {C : ℝ} (hC : 0≤C) (bound : ∀ x : domain d, ‖W x‖ ≤ C*graphSize d x.val) :
    Continuous (fun u => W (liftDomain d m u)) := by
  let F := W.comp (liftDomain d m)
  have b (u : MatterOccupation) : ‖F u‖ ≤ C*‖u‖ := by
    apply (bound (liftDomain d m u)).trans
    apply mul_le_mul_of_nonneg_left _ hC
    have e := (shifted_diagonal_form (physicalFreeEnergy d m) (physical_nonnegative d m) zero_lt_one u).2.2.2
    rw [inv_one,one_mul] at e
    apply (photon_graph_weight_bound (d:=d) (m:=m) zero_lt_one le_rfl u).trans
    exact (sqrt_le_sqrt e).trans_eq (sqrt_sq (norm_nonneg _))
  exact (F.mkContinuous C b).continuous

private theorem lifted_magnetic_continuous {L κ : ℝ} (hL : 0<L) (hκ : 0<κ)
    (g m : ℝ) (r : Depth) : Continuous (fun u => magnetic hL hκ g r (liftDomain (lattice hL) m u)) := by
  let d := lattice hL
  have hd := lattice_pos hL
  let v := standingMode hd L
  let J := fun j => projection d (L^3) κ r.val (position L) direction (v j)
  let M := projectedInteractionBound (μ := measure L) d (L^3) κ r.val
  have hM : 0≤M := projectedInteractionBound_nonnegative d (L^3) κ r.val
  have hj (j : MaxwellMode) : ‖J j‖≤M :=
    projection_norm hd (pow_pos hL 3) (mul_pos hκ r.2.1) _ ((standing_modes_orthonormal hd hL).norm_eq_one j)
  exact lifted_continuous m (magnetic hL hκ g r) (mul_nonneg (mul_nonneg (abs_nonneg _) hM)
    (tsum_nonneg fun _ => mul_nonneg (exp_pos _).le (by positivity)))
      (operator_bound hd r.2.1 g J hM hj)

section Borel
variable [MeasurableSpace MatterOccupation] [BorelSpace MatterOccupation]

theorem valid_graph_borel {L κ : ℝ} (hL : 0<L) (hκ : 0<κ) (m g : ℝ) :
    MeasurableSet {p : Depth × SpectrumCode | validSpectrum hL hκ m g p.1 p.2} := by
  letI := occupation_separable
  let d := lattice hL
  let T := fun (u : MatterOccupation) (r : Depth) => magnetic hL hκ g r (liftDomain d m u)
  have t : Measurable (Function.uncurry T) :=
    measurable_uncurry_of_continuous_of_measurable (lifted_magnetic_continuous hL hκ g m)
      (fun u => projected_measurable hL hκ g (liftDomain d m u))
  have hm : Measurable (fun p : Depth × SpectrumCode => state d m p.2) := by
    apply measurable_pi_lambda
    intro j
    exact (liftVector d m).continuous.measurable.comp (((measurable_pi_apply j).comp measurable_snd).fst)
  apply MeasurableSet.inter (full_basis_measurable.preimage hm)
  apply measurableSet_setOf.mpr
  refine Measurable.forall fun j => measurableSet_setOf.mp (measurableSet_eq_fun ?_ ?_)
  · have hu : Measurable (fun p : Depth × SpectrumCode => (p.2 j).1) :=
      ((measurable_pi_apply j).comp measurable_snd).fst
    have ht := t.comp (hu.prodMk measurable_fst)
    have ha := (hu.sub ((liftVector d m).continuous.measurable.comp hu)).add ht
    exact ha
  · have he : Measurable (fun p : Depth × SpectrumCode => ((p.2 j).2:ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (((measurable_pi_apply j).comp measurable_snd).snd)
    have hsm := he.smul ((measurable_pi_apply j).comp hm)
    exact hsm

omit [BorelSpace MatterOccupation] in
theorem measurable_code_trace (β : ℝ) : Measurable (codeTrace β) :=
  Measurable.ennreal_toReal (Measurable.ennreal_tsum fun j =>
    (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply j).snd)).ennreal_ofReal)

omit [MeasurableSpace MatterOccupation] [BorelSpace MatterOccupation] in
private theorem mode_entry_continuous {d : ℝ} (hd : 0<d) (m : ℝ) (i : MaxwellMode) (j l : ℕ) :
    Continuous (fun c => modeEntry hd m i c j l) := by
  obtain ⟨B,hB,b⟩ := form_quadratures_bounds hd i
  have hc := lifted_continuous m (formPosition hd i) hB (fun x => (b x).1)
  exact ((liftVector d m).continuous.comp (continuous_apply j).fst).inner
    (hc.comp (continuous_apply l).fst)

theorem measurable_mode_spectrum {d : ℝ} (hd : 0<d) (m β : ℝ) (i : MaxwellMode) :
    Measurable (modeSpectrum hd m β i) := by
  classical
  letI := occupation_separable
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let E := fun (p : ℕ × ℕ) (c : SpectrumCode) => level c p.2-level c p.1
  let W := fun (p : ℕ × ℕ) (c : SpectrumCode) =>
    2*E p c*(exp (-β*level c p.1)-exp (-β*level c p.2))/codeTrace β c * ‖modeEntry hd m i c p.1 p.2‖^2
  let F := fun (c : SpectrumCode) (p : ℕ × ℕ) =>
    ENNReal.ofReal (W p c) * s.indicator (1 : ℝ → ℝ≥0∞) (E p c ^ 2)
  have eq (c : SpectrumCode) : (modeSpectrum hd m β i c) s =
      ∑' p : ℕ × ℕ, if 0<E p c then F c p else 0 := by
    unfold modeSpectrum gibbsSpectrum
    rw [Measure.sum_apply _ hs]
    simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hs]
    change (∑' p : {p : ℕ × ℕ | level c p.1 < level c p.2}, F c p.val) = _
    rw [tsum_subtype]
    exact tsum_congr fun p => by simp [Set.indicator,E,sub_pos]
  simp_rw [eq]
  apply Measurable.ennreal_tsum
  intro p
  have he (j) : Measurable (fun c => level c j) := (measurable_pi_apply j).snd
  have hm : Measurable (E p) := (he p.2).sub (he p.1)
  have hw : Measurable (W p) :=
    (((measurable_const.mul hm).mul ((Real.measurable_exp.comp (measurable_const.mul (he p.1))).sub
      (Real.measurable_exp.comp (measurable_const.mul (he p.2))))).div (measurable_code_trace β)).mul
      ((mode_entry_continuous hd m i p.1 p.2).measurable.norm.pow_const 2)
  exact Measurable.ite (measurableSet_lt measurable_const hm)
    (hw.ennreal_ofReal.mul ((measurable_const.indicator hs).comp (hm.pow_const 2))) measurable_const

/-- One choice at each depth for all photon modes and all temperatures. -/
theorem choose_spectrum {L κ m : ℝ} (hL : 0<L) (hκ : 0<κ) (hm : 0<m) (g : ℝ) :
    ∃ f : ℝ → SpectrumCode, AEMeasurable f (MeasureTheory.volume.restrict (Ioc 0 1)) ∧
      ∀ r : Depth, validSpectrum hL hκ m g r (f r) := by
  classical
  letI := occupation_separable
  let ret : ℝ → Depth := fun r => if h : r∈Depth then ⟨r,h⟩ else ⟨1,zero_lt_one,le_rfl⟩
  have hret : Measurable ret := Measurable.dite (f:=id)
    (g:=fun _ => (⟨1,zero_lt_one,le_rfl⟩:Depth)) measurable_id measurable_const (s:=Depth) measurableSet_Ioc
  let μ := MeasureTheory.volume.restrict (Ioc (0:ℝ) 1)
  obtain ⟨f,hf,h⟩ := ae_select (μ.map ret) _ (valid_graph_borel hL hκ m g)
    (fun r => (magnetic_graph_and_code hL hκ hm g r).2)
  refine ⟨f ∘ ret,hf.comp_measurable hret,?_⟩
  intro r
  have hr : ret r=r := by simp only [ret,dif_pos r.property]
  rw [Function.comp_apply,hr]
  exact h r

end Borel
end UV.ThermalPair.Smeared.Interaction.Cube
