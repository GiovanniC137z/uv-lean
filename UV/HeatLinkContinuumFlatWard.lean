import UV.ContinueNormalCoverConvolution
import UV.HeatLinkSoftNovOpen
import UV.HeatLinkSoftNovConvolution
import UV.HeatLinkWilsonPhaseCost

/-! Flat backgrounds in the continuum Wilson heat-link resolvent. The common
charged carrier momentum is integrated with Lebesgue measure. -/
noncomputable section

open Filter MeasureTheory Real UV.SectorPlane
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatLinkMarks

local instance instMeasurableSpaceHeatLinkContinuumFlatWard : MeasurableSpace DiracMatrix := borel _
local instance instBorelSpaceHeatLinkContinuumFlatWard : BorelSpace DiracMatrix := ⟨rfl⟩

private theorem phase_add_momentum (k b z : OSFourSpace) : phase (k+b) z = phase k z * phase b z := by
  simp [phase, inner_add_right, add_mul, Complex.exp_add]

/-- A real constant background multiplies the actual Wilson link by its
endpoint character, for arbitrary smooth bounded probes on the same chord. -/
theorem continuum_flat_chord (A : OSFourSpace → OSFourSpace) (hA : Continuous A)
    (e : ℝ) (b x z : OSFourSpace) :
    chordPhase e (fun y => A y + b) x z = chordPhase e A x z * phase (e • b) z := by
  have h : Continuous (fun t : ℝ => ⟪z,A (x+t • z)⟫) := by fun_prop
  have hh : (∫ t in (0:ℝ)..1, ⟪z,A (x+t • z)⟫ + ⟪z,b⟫) =
      (∫ t in (0:ℝ)..1, ⟪z,A (x+t • z)⟫) + ⟪z,b⟫ := by
    rw [intervalIntegral.integral_add (f := fun t : ℝ => ⟪z,A (x+t • z)⟫)
      (g := fun _ : ℝ => ⟪z,b⟫) (h.intervalIntegrable _ _) intervalIntegrable_const]
    simp
  simp only [chordPhase, phase, inner_add_right, hh, inner_smul_right, mul_add,
    Complex.ofReal_add, add_mul, Complex.exp_add]

/-- The active Fourier mark with the flat connection still in its
Wilson phase. The identity holds before the independent link fractions
are averaged, including multiple marks on one link. -/
theorem continuum_flat_mark {σ : ℝ} (hσ : 0 < σ) {n : ℕ}
    (u : Fin n → UnitVector OSFourSpace) (k b : OSFourSpace) :
    (∫ z, phase k z • (phase b z • ((∏ j, Complex.I*(⟪z,(u j).val⟫:ℝ)) • spinKernel σ z))) =
      mark σ u (k+b) := by
  rw [spin_mark_transform hσ]
  simp only [phase_add_momentum, smul_smul, mul_assoc]

def shiftVertex {n : ℕ} (b : OSFourSpace) (v : Vertex n) : Vertex n :=
  { v with incoming := v.incoming + b }

private theorem contact_shifted {n : ℕ} (v : Vertex n) (σ : ℝ) (k b : OSFourSpace) :
    (shiftVertex b v).contact σ k = v.contact σ (k+b) := by
  unfold Vertex.contact contactAverage
  congr 1
  funext t
  congr 1
  change k + ((v.incoming + b) + _) = (k+b) + (v.incoming + _)
  abel

private theorem block_shifted {n : ℕ} (v : Vertex n) (m σ : ℝ) (k b : OSFourSpace) :
    (shiftVertex b v).block m σ k = v.block m σ (k+b) := by
  unfold Vertex.block
  rw [contact_shifted]
  congr 2
  change k + (v.incoming+b) = (k+b)+v.incoming
  abel

private theorem chain_shifted {l : ℕ} {n : Fin l → ℕ} (v : (i : Fin l) → Vertex (n i))
    (m σ : ℝ) (k b : OSFourSpace) :
    chain (fun i => shiftVertex b (v i)) m σ k = chain v m σ (k+b) := by
  simp only [chain, block_shifted]

/-- A nonempty ordered term of the local mass-resolvent jet. The last
free inverse retains the total transfer of all probes even off conservation. -/
def continuumResolventWord {a l : ℕ} {n : Fin l → ℕ} (v₀ : Vertex a)
    (v : (i : Fin l) → Vertex (n i)) (last : OSFourSpace) (m σ : ℝ) (k : OSFourSpace) : ℂ :=
  (v₀.block m σ k * chain v m σ k * propagator m σ (k+last)).trace

theorem continuum_flat_resolvent_word {a l : ℕ} {n : Fin l → ℕ} (v₀ : Vertex a)
    (v : (i : Fin l) → Vertex (n i)) (last : OSFourSpace) (m σ : ℝ) (k b : OSFourSpace) :
    continuumResolventWord (shiftVertex b v₀) (fun i => shiftVertex b (v i)) (last+b) m σ k =
      continuumResolventWord v₀ v last m σ (k+b) := by
  unfold continuumResolventWord
  rw [block_shifted, chain_shifted]
  rw [show k+(last+b) = (k+b)+last by abel]

theorem continuum_contact (σ : ℝ) (hσ : 0<σ) {a : ℕ} (v : Vertex a) :
    Measurable (v.contact σ) ∧ Integrable (v.contact σ) ∧
      ∃ C : ℝ, 0≤C ∧ ∀ k, ‖v.contact σ k‖ ≤ C := by
  obtain ⟨C, hC, HC⟩ := marked_decay a 6
  let B := C * σ^a
  have hB : 0 ≤ B := mul_nonneg hC (pow_nonneg hσ.le _)
  let f := fun k : OSFourSpace => normalPacketWeight (σ • k)
  have hf : Integrable f := (integrable_comp_smul_iff volume normalPacketWeight hσ.ne').mpr
    normal_packet_weight_integrable
  have hb (k : OSFourSpace) : ‖mark σ v.directions k‖ ≤ B * f k := by
    change _ ≤ B * ((1+‖σ • k‖)^6)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact HC _ hσ _ _
  let F := fun s k => mark σ v.directions (k+s)
  have hI (s : OSFourSpace) : Integrable (F s) := by
    apply ((hf.comp_add_right s).const_mul B).mono'
    · exact ((mark_continuous _ _).comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · exact ae_of_all _ fun k => hb (k+s)
  have hU (k : OSFourSpace) : ‖mark σ v.directions k‖ ≤ B := by
    refine (hb k).trans (mul_le_of_le_one_right hB ?_)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  obtain ⟨hM, hu, hi, _⟩ := contact_average_bounds (twoBandPathFractions (a+1)) volume σ
    v.directions (chordShift v.incoming v.transfers) (chordShift_measurable ..)
    B (B * ∫ k, f k) (fun t => ⟨fun k => hU _, hI _, by
      calc
        _ ≤ ∫ k, B * f (k + chordShift v.incoming v.transfers t) :=
          integral_mono (hI _).norm ((hf.comp_add_right _).const_mul B) fun k => hb _
        _ = _ := by rw [integral_const_mul, integral_add_right_eq_self]⟩)
  exact ⟨hM, hi, B, hB, hu⟩

theorem flat_propagator_measurable {m : ℝ} (hm : 0<m) (σ : ℝ) :
    Measurable (propagator m σ) := by
  let q := fun k : OSFourSpace => exp (-(σ^2*‖k‖^2)) • k
  have hq : Measurable q :=
    ((measurable_const.mul (measurable_norm.pow_const (2:ℕ))).neg.exp).smul measurable_id
  have hN : Continuous (freeDiracNumerator m) := by
    unfold freeDiracNumerator diracSlash
    apply Continuous.add _ continuous_const
    apply continuous_const.smul
    apply continuous_finset_sum
    intro j _
    exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous).smul continuous_const
  have he (k) : propagator m σ k = freeDiracPropagator m (q k) := by
    simpa only [propagator,q,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map] using
      (locked_free_inverse hm σ (UV.HeatMaxwell.heatSectorCoordinates.symm k)).1
  change Measurable (fun k => propagator m σ k)
  simp_rw [he,freeDiracPropagator]
  exact (Complex.continuous_ofReal.measurable.comp ((hq.norm.pow_const 2).add_const (m^2))).inv.smul
    (hN.measurable.comp hq)

/-- A positive-mass continuum word integrates the full charged four-momentum
absolutely with arbitrary Wilson contacts and a final off-diagonal inverse. -/
theorem continuum_resolvent_word_integrable {a l : ℕ} {n : Fin l → ℕ} (v₀ : Vertex a)
    (v : (i : Fin l) → Vertex (n i)) (last : OSFourSpace) {m σ : ℝ} (hm : 0 < m) (hσ : 0 < σ) :
    Integrable (continuumResolventWord v₀ v last m σ) := by
  have hmR := flat_propagator_measurable hm σ
  have hM {d : ℕ} (b : Vertex d) : Measurable (b.block m σ) :=
    (hmR.comp (measurable_id.add_const _)).mul (continuum_contact σ hσ b).1
  have hC : Measurable (chain v m σ) := normal_ordered_measurable _ (fun i => hM (v i))
  have hF : Measurable (continuumResolventWord v₀ v last m σ) :=
    (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap.continuous.measurable.comp
      (((hM v₀).mul hC).mul (hmR.comp (measurable_id.add_const _)))
  choose B hB hb using fun i => (continuum_contact σ hσ (v i)).2.2
  let C := ∏ i, m⁻¹ * B i
  have hC0 : 0 ≤ C := Finset.prod_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr hm.le) (hB i)
  have hchain (k : OSFourSpace) : ‖chain v m σ k‖ ≤ C := by
    apply (List.norm_prod_le _).trans
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
    apply Finset.prod_le_prod (fun i _ => norm_nonneg _)
    intro i _
    exact (norm_mul_le ..).trans (mul_le_mul (propagator_norm hm _ _) (hb i k)
      (norm_nonneg _) (inv_nonneg.mpr hm.le))
  have hi := ((continuum_contact σ hσ v₀).2.1.norm.const_mul m⁻¹).mul_const C |>.mul_const m⁻¹ |>.const_mul 4
  refine hi.mono' hF.aestronglyMeasurable (ae_of_all _ fun k => ?_)
  apply (wilson_trace_le_opnorm _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (norm_mul_le ..).trans <| mul_le_mul
    ((norm_mul_le ..).trans <| mul_le_mul
      ((norm_mul_le ..).trans <| mul_le_mul_of_nonneg_right (propagator_norm hm _ _) (norm_nonneg _))
      (hchain k) (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hm.le) (norm_nonneg _)))
    (propagator_norm hm _ _) (norm_nonneg _) (mul_nonneg (mul_nonneg (inv_nonneg.mpr hm.le) (norm_nonneg _)) hC0)

/-- Without imposing conservation of the external transfers, the integrated
ordered mass-resolvent word is unchanged by any real flat background. -/
theorem continuum_flat_diagonal_integral {a l : ℕ} {n : Fin l → ℕ} (v₀ : Vertex a)
    (v : (i : Fin l) → Vertex (n i)) (last : OSFourSpace) {m σ : ℝ} (hm : 0<m) (hσ : 0<σ)
    (b : OSFourSpace) :
    Integrable (continuumResolventWord (shiftVertex b v₀) (fun i => shiftVertex b (v i))
      (last+b) m σ) ∧
    (∫ k, continuumResolventWord (shiftVertex b v₀) (fun i => shiftVertex b (v i)) (last+b) m σ k) =
        ∫ k, continuumResolventWord v₀ v last m σ k := by
  refine ⟨continuum_resolvent_word_integrable _ _ _ hm hσ, ?_⟩
  simp_rw [continuum_flat_resolvent_word]
  exact integral_add_right_eq_self _ b

/-- The derivative in a constant connection of each of the integrated,
already wave-marked words vanishes. No torus reindexing is used. -/
theorem continuum_flat_diagonal_derivative {a l : ℕ} {n : Fin l → ℕ} (v₀ : Vertex a)
    (v : (i : Fin l) → Vertex (n i)) (last : OSFourSpace) {m σ : ℝ} (hm : 0<m) (hσ : 0<σ)
    (b : OSFourSpace) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ k, continuumResolventWord (shiftVertex (s • b) v₀)
      (fun i => shiftVertex (s • b) (v i)) (last+s • b) m σ k) 0 t := by
  simp_rw [(continuum_flat_diagonal_integral v₀ v last hm hσ _).2]
  exact hasDerivAt_const _ _

end UV.HeatLinkMarks
