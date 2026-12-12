import UV.ChordFinishGaussian
/-! Six successive integrations by parts, uniform on the base cell.
The inverse sixth-power decay is summable on a four-dimensional lattice. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open Set Real MeasureTheory Filter UV.HeatLinkMarks UV.FurtherCurvatureShell UV.SectorPlane
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {I : Type} [TopologicalSpace I] {u : I → V}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem powers {σ : ℝ} (hσ : 0<σ) {f : I → V → ℂ} {n : ℕ} (h : Jet u f n)
    (cu : Continuous u) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ∃ C : ℝ, 0≤C ∧ ∀ i q, |⟪u i,q⟫|^n*‖transform σ f i q‖ ≤ C := by
  induction n generalizing f with
  | zero => simpa using transform_bound hσ h.poly
  | succ n ih =>
    have hl := h.lower
    obtain ⟨hf,g,d,hg⟩ := h
    have a := ((disp n cu hu).map (innerSL ℝ)).ap (independent u n cu zero_le_one hu)
    let B := ContinuousLinearMap.mul ℝ ℝ (-(2*σ^2)⁻¹)
    have b : Jet u (fun i z => -(⟪z,u i⟫/(2*σ^2))) n := by
      convert a.map B using 1
      funext i z
      change -(⟪z,u i⟫/(2*σ^2)) = -(2*σ^2)⁻¹ * ⟪z,u i⟫
      ring
    have j := ((b.map Complex.ofRealCLM).mul hl).add hg
    obtain ⟨C,hC,H⟩ := ih j
    refine ⟨C,hC,fun i q => ?_⟩
    have e := transfer hσ hu hf j.poly (weighted_along hσ d) i q
    rw [pow_succ,mul_assoc,←e]
    exact H i q

def slashMap (i j : Fin 4) : V →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => diracSlash z i j
      map_add' := fun z w => by rw [diracSlash_add]; rfl
      map_smul' := fun t z => by rw [diracSlash_real_smul]; simp [Complex.real_smul] }

theorem decay {σ : ℝ} (hσ : 0<σ) {b : NormalReciprocalBasis} {A : V → V}
    (ha : ContDiff ℝ ∞ A) (hp : LatticePeriodic b A) (e : ℝ) (i j : Fin 4) :
    ∃ C : ℝ, 0≤C ∧ ∀ x q, ‖∫ z,phase q z*liftedEntry σ e A x z i j‖ ≤ C*normalPacketWeight q := by
  let U := V × {w : V // ‖w‖ ≤ 1}
  let v := fun p : U => p.2.val
  have cv : Continuous v := continuous_subtype_val.comp continuous_snd
  have hv (p : U) : ‖v p‖ ≤ 1 := p.2.property
  have a := phaseJet 6 ha hp e (x:=fun p : U => p.1) continuous_fst cv hv
  have j0 := a.mul ((fixed v 6 (((2*σ^2)⁻¹:ℝ):ℂ)).mul ((disp 6 cv hv).map (slashMap i j)))
  let f := fun (p : U) z => chordPhase e A p.1 z * ((((2*σ^2)⁻¹:ℝ):ℂ)*diracSlash z i j)
  have jf : Jet v f 6 := j0
  have eq p z : amp σ f p z = liftedEntry σ e A p.1 z i j := by
    simp only [amp,f,liftedEntry,spinKernel,Matrix.smul_apply,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_mul]
    ring
  obtain ⟨B,hB,L⟩ := transform_bound hσ jf.poly
  obtain ⟨C,hC,H⟩ := powers hσ jf cv hv
  refine ⟨2^6*(B+C),by positivity,fun x q => ?_⟩
  let h := ‖q‖⁻¹ • q
  have hh : ‖h‖ ≤ 1 := by
    simp only [h,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_le_one
  let p : U := (x,⟨h,hh⟩)
  have e' : |⟪v p,q⟫| = ‖q‖ := by
    change |⟪‖q‖⁻¹ • q,q⟫|=_
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    by_cases hz : ‖q‖=0
    · simp [hz]
    · rw [pow_two,←mul_assoc,inv_mul_cancel₀ hz,one_mul,abs_of_nonneg (norm_nonneg _)]
  have high := H p q
  rw [e'] at high
  have low := L p q
  have id : (∫ z,phase q z*liftedEntry σ e A x z i j) = transform σ f p q := by
    simp_rw [transform,eq]; rfl
  rw [id,normalPacketWeight,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  by_cases hq : ‖q‖ ≤ 1
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+‖q‖ ≤ 2) 6)
      (low.trans (le_add_of_nonneg_right hC)) (norm_nonneg _) (by positivity)
  · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by linarith : 1+‖q‖ ≤ 2*‖q‖) 6) (norm_nonneg _)).trans
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (high.trans (le_add_of_nonneg_left hB)) (by positivity)

open private reciprocalBasis physicalMode physicalMode_injective physicalMode_coe
  from UV.RelativeChordConstantDeterminant

private theorem cube_packet_sum {d : ℝ} (hd : 0<d) : Summable (fun k => normalPacketWeight (boxMomentum d k)) := by
  let b := reciprocalBasis hd
  obtain ⟨_,_,H⟩ := normal_lattice_scaled_packet_shifts b
  have hi : Integrable normalPacketWeight (normalLatticeMeasure b) := by simpa using (H 1 zero_lt_one le_rfl 0).1
  have mf : Measurable normalPacketWeight := by unfold normalPacketWeight; fun_prop
  have sum := (integrable_count_iff.mp
    ((integrable_map_measure mf.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hi)).comp_injective
      (physicalMode_injective hd)
  exact (by simpa only [Function.comp_def,physicalMode_coe] using sum : Summable (fun k => ‖normalPacketWeight (boxMomentum d k)‖)).of_norm

theorem packet_sum (hd : ChordFrame) : Summable (fun k => normalPacketWeight (hd.mom k)) := by
  refine (cube_packet_sum hd.gap_pos).of_nonneg_of_le (fun k => by unfold normalPacketWeight; positivity) ?_
  intro k
  have h := hd.lower k
  unfold normalPacketWeight boxMomentum
  rw [norm_smul,Real.norm_of_nonneg hd.gap_pos.le,ChargedDirichlet.mode_length]
  have hp := hd.gap_pos
  have hk := norm_nonneg (ChargedDirichlet.modeVector k)
  rw [ChargedDirichlet.mode_length] at hk
  gcongr

end UV.RelativeSoft.Chord
