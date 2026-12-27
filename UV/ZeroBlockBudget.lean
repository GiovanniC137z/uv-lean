import UV.ZeroShiftedBlock

/-! Uniform budgets for the two ordinary comparisons. Summing
over both mode labels retains the full interaction, including its
off-diagonal entries. -/

noncomputable section
open MeasureTheory Filter Matrix UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology ContDiff
namespace UV.RelativeSpectrum.Twist

set_option maxHeartbeats 1600000

local notation "V" => OSFourSpace
variable (D : ChordFrame) {σ : ℝ} (hs : σ ∈ Set.Ioc (0:ℝ) 1) (a : V) (e : ℝ)
  {A : V → V} (ha : Continuous A)

def energy (Y : TorusMode → TorusMode → DiracMatrix)
    (p : TorusMode × TorusMode) := chargeInclusiveSquare (Y p.2 p.1)

def Budget (Y : TorusMode → TorusMode → DiracMatrix) (C : ℝ) : Prop :=
  Summable (energy Y) ∧ ∑' p, energy Y p ≤ C

theorem spin_nonneg (Y : DiracMatrix) : 0 ≤ chargeInclusiveSquare Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem energy_nn (Y : TorusMode → TorusMode → DiracMatrix) (p : TorusMode × TorusMode) :
    0 ≤ energy Y p := spin_nonneg _

theorem spin_sub (Y Z : DiracMatrix) :
    chargeInclusiveSquare (Y-Z) ≤ 2*chargeInclusiveSquare Y+2*chargeInclusiveSquare Z := by
  simp only [chargeInclusiveSquare,←Complex.sq_norm,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Y i j) (Z i j)) 2
  nlinarith [sq_nonneg (‖Y i j‖ - ‖Z i j‖)]

theorem sub_budget {Y Z : TorusMode → TorusMode → DiracMatrix} {C t : ℝ}
    (hy : Budget Y (C/t)) (hz : Budget Z (C/t)) :
    Budget (fun l k => Y l k - Z l k) (4*C/t) := by
  let U := fun l k => Y l k - Z l k
  let W := fun p => 2*energy Y p+2*energy Z p
  have s : Summable W := (hy.1.mul_left 2).add (hz.1.mul_left 2)
  have h (p) : energy U p ≤ W p := spin_sub _ _
  have u := s.of_nonneg_of_le (energy_nn U) h
  refine ⟨u,(u.tsum_le_tsum h s).trans ?_⟩
  unfold W
  rw [Summable.tsum_add (hy.1.mul_left 2) (hz.1.mul_left 2),tsum_mul_left,tsum_mul_left]
  have hh : 4*C/t = 2*(C/t)+2*(C/t) := by ring
  rw [hh]
  exact add_le_add (by gcongr; exact hy.2) (by gcongr; exact hz.2)

theorem raw_budget :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ (h : σ ∈ Set.Ioc (0:ℝ) 1) (a : V) (e : ℝ)
      {A : V → V} (ha : Continuous A), Budget (block D h a e ha) (C/σ^6) := by
  obtain ⟨B,hB,cols⟩ := relative_chord_fourier_columns D
  refine ⟨4*B,by positivity,?_⟩
  intro σ h a e A ha
  have single (r : ℝ) : Budget (relativeFourierBlock D h 1 (phaseField_cont a r ha)) (B/σ^6) := by
    obtain ⟨hc,_,ho,ht⟩ := cols σ h 1 (phaseField_cont a r ha)
    have su := (summable_prod_of_nonneg (energy_nn
      (relativeFourierBlock D h 1 (phaseField_cont a r ha)))).mpr ⟨hc,ho⟩
    exact ⟨su,by rw [su.tsum_prod]; exact ht⟩
  exact sub_budget (single e) (single 0)

theorem periodic_budget {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ (h : σ ∈ Set.Ioc (0:ℝ) 1) (a : V) (e : ℝ)
      {A : V → V} (ha : Continuous A),
      Budget (fun l k => block D h a e ha l k * freeDiracPropagator m (D.mom k)) (C/σ^4) := by
  obtain ⟨B,hB,cols⟩ := relative_chord_fourier_hilbert_schmidt D hm
  refine ⟨4*B,by positivity,?_⟩
  intro σ h a e A ha
  let Y := fun r l k => relativeFourierBlock D h 1 (phaseField_cont a r ha) l k *
    freeDiracPropagator m (D.mom k)
  have single (r : ℝ) : Budget (Y r) (B/σ^4) := by
    obtain ⟨hc,ho,ht⟩ := cols σ h 1 (phaseField_cont a r ha)
    have su := (summable_prod_of_nonneg (energy_nn (Y r))).mpr ⟨hc,ho⟩
    exact ⟨su,by rw [su.tsum_prod]; exact ht⟩
  simpa only [block,sub_mul,Y] using sub_budget (single e) (single 0)

end UV.RelativeSpectrum.Twist