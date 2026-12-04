import UV.HeatLinkSourceRouting
import UV.HeatLinkSourceJets

/-! A Wick graph of the charged source, as a product of the Fourier
coefficients of its original position-space chords, including the exact
spin trace or endpoint indices and the harmonic-mode convention. -/
noncomputable section
open Classical MeasureTheory MeasureTheory.Measure Real Finset Set UV.SectorPlane
open scoped Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks.ChordGraph

variable {G : Shape} {b : NormalReciprocalBasis} {x : ℕ} (D : ChordGraph G b x)

def externalFactor (r : ℝ) := exp (-r*∑ j, ‖(D.probe j : OSFourSpace)‖)

def bareAmplitude (m σ r : ℝ) (z : G.Modes b) : ℂ := by
  classical
  let p := z.1
  let W := fun i => (D.sourceVertex (.inl ⟨i,0⟩) p (z.2 i) m σ *
    normalOrderedWord (fun j : Fin (G.cycleLength i) => D.sourceVertex (.inl ⟨i,j.succ⟩) p
      ((z.2 i:OSFourSpace)+(D.closedShift p i j.succ:OSFourSpace)) m σ)).trace
  let O := fun i => (normalOrderedWord (fun j : Fin (G.openLength i) => D.sourceVertex (.inr ⟨i,j⟩) p
      ((D.source i:OSFourSpace)+(D.openShift p i j:OSFourSpace)) m σ) *
      propagator m σ (D.sink i)) (D.row i) (D.column i)
  let edge := fun i => ((wilsonTransverseEntry (D.direction (.inl (i,true))) (D.direction (.inl (i,false))) (p i) *
    photon r (p i):ℝ):ℂ)
  exact if D.conserved p then (D.externalFactor r:ℂ) * ((∏ i,edge i)*(∏ i,O i))*(∏ i,W i) else 0

theorem amplitude_eq {σ : ℝ} (hσ : 0<σ) (m r : ℝ) (z : G.Modes b) :
    D.bareAmplitude m σ r z = if D.conserved z.1 then
      (D.externalFactor r:ℂ)*D.routing.term m σ r z else 0 := by
  classical
  unfold bareAmplitude
  dsimp only
  split_ifs
  · simp only [Routing.term,wilsonJointFactors,Routing.outer,cycle,chain,openEntry,routing]
    have atZero (i : Fin G.cycles) := D.vertex_read hσ (.inl ⟨i,0⟩) z.1 (z.2 i) 0 m
    simp only [add_zero] at atZero
    simp_rw [atZero,D.vertex_read hσ]
    ring
  · rfl

theorem amplitude_le {σ r : ℝ} (hσ : 0<σ) (hr : 0≤r) (m : ℝ) (z : G.Modes b) :
    ‖D.bareAmplitude m σ r z‖≤‖D.routing.term m σ r z‖ := by
  rw [D.amplitude_eq hσ]; split_ifs
  · rw [norm_mul,Complex.norm_real,externalFactor,Real.norm_of_nonneg (exp_pos _).le]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (sum_nonneg fun _ _ => norm_nonneg _))
  · simp

theorem joint_sum {m σ r : ℝ} (hm : 0<m) (hσ : 0<σ) (hr : 0<r) :
    Summable (fun z => ‖D.bareAmplitude m σ r z‖) ∧
    (∑' z,‖D.bareAmplitude m σ r z‖)≤graphMass D.routing m σ r := by
  obtain ⟨_,_,bd⟩ := routed_graph_absolute b hm G
  have S := (bd D.routing σ r hσ hr).1
  have S' := S.of_nonneg_of_le (fun _ => norm_nonneg _) (D.amplitude_le hσ hr.le m)
  exact ⟨S',S'.tsum_le_tsum (D.amplitude_le hσ hr.le m) S⟩

theorem measurable_amplitude_norm {Y : Type*} [MeasurableSpace Y] {m : ℝ} (hm : 0<m) {s r : Y→ℝ}
    (ms : Measurable s) (ps : ∀ y,0<s y) (mr : Measurable r) (z : G.Modes b) :
    Measurable (fun y => ‖D.bareAmplitude m (s y) (r y) z‖) := by
  classical
  simp_rw [D.amplitude_eq (ps _)]
  by_cases h : D.conserved z.1
  · simp only [if_pos h]
    exact ((Complex.measurable_ofReal.comp (Real.measurable_exp.comp (mr.neg.mul_const _))).mul
      (routed_term_param D.routing hm ms ps mr z)).norm
  · simp [h]

theorem measurable_mass {Y : Type*} [MeasurableSpace Y] {m : ℝ} (hm : 0<m) {s r : Y→ℝ}
    (ms : Measurable s) (ps : ∀ y,0<s y) (mr : Measurable r) (pr : ∀ y,0<r y) :
    Measurable (fun y => ∑' z, ‖D.bareAmplitude m (s y) (r y) z‖) := by
  classical
  have term (z : G.Modes b) : Measurable (fun y => ‖D.bareAmplitude m (s y) (r y) z‖) := by
    exact D.measurable_amplitude_norm hm ms ps mr z
  have joint : Measurable (fun z : Y × G.Modes b => ‖D.bareAmplitude m (s z.1) (r z.1) z.2‖) :=
    measurable_from_prod_countable_left term
  have eq (y) : (∫ z,‖D.bareAmplitude m (s y) (r y) z‖ ∂count)=∑' z,‖D.bareAmplitude m (s y) (r y) z‖ := by
    have hi : Integrable (D.bareAmplitude m (s y) (r y)) count := integrable_count_iff.mpr (D.joint_sum hm (ps y) (pr y)).1
    simpa only [measureReal_def,count_singleton,ENNReal.toReal_one,one_smul] using integral_countable' hi.norm
  simp_rw [←eq]
  exact (joint.stronglyMeasurable.integral_prod_right' (ν:=count)).measurable

end UV.HeatLinkMarks.ChordGraph
