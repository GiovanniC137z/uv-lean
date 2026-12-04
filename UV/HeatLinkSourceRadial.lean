import UV.HeatLinkSourceGraphs
import UV.HeatLinkInternalCutoff
import UV.PowerRadialLaw

/-! The charged ground state, the free determinant and absolute sums of
position-space Wilson graphs under one radial draw. A mask acts on the full
joint momentum lattice and may restrict several proper times at once. -/
noncomputable section
open Classical MeasureTheory MeasureTheory.Measure Real Set Filter Finset UV.HeatLinkGround UV.HeatLinkDeterminant
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.HeatLinkMarks
namespace ChordGraph
variable {G : Shape} {b : NormalReciprocalBasis} {x : ℕ} (D : ChordGraph G b x)

def mass (W : G.Modes b → ℝ) (m σ r : ℝ) := ∑' z,W z*‖D.bareAmplitude m σ r z‖

theorem masked_sum {m σ r : ℝ} (hm : 0<m) (hs : 0<σ) (hr : 0<r) {W : G.Modes b→ℝ}
    (h0 : ∀ z,0≤W z) (h1 : ∀ z,W z≤1) :
    Summable (fun z => W z*‖D.bareAmplitude m σ r z‖) ∧ D.mass W m σ r≤graphMass D.routing m σ r := by
  have H := D.joint_sum hm hs hr
  have pt z := mul_le_of_le_one_left (norm_nonneg (D.bareAmplitude m σ r z)) (h1 z)
  have S := H.1.of_nonneg_of_le (fun z => mul_nonneg (h0 z) (norm_nonneg _)) pt
  exact ⟨S,(S.tsum_le_tsum pt H.1).trans H.2⟩

theorem measurable_mask {Y : Type*} [MeasurableSpace Y] {m : ℝ} (hm : 0<m) {s r : Y→ℝ}
    (ms : Measurable s) (ps : ∀ y,0<s y) (mr : Measurable r) {W : G.Modes b→ℝ}
    (pr : ∀ y,0<r y) (h0 : ∀ z,0≤W z) (h1 : ∀ z,W z≤1) : Measurable (fun y => D.mass W m (s y) (r y)) := by
  have term z := (D.measurable_amplitude_norm hm ms ps mr z).const_mul (W z)
  let f := fun z y => ENNReal.ofReal (W z*‖D.bareAmplitude m (s y) (r y) z‖)
  have me := (Measurable.ennreal_tsum (f:=f) (fun z => (term z).ennreal_ofReal)).ennreal_toReal
  convert me using 1
  funext y
  dsimp only [f]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (h0 z) (norm_nonneg _))
    (D.masked_sum hm (ps y) (pr y) h0 h1).1,ENNReal.toReal_ofReal (tsum_nonneg (fun z => mul_nonneg (h0 z) (norm_nonneg _)))]
  rfl

private def posArg (r : ℝ) := if 0<r then r else 1
private theorem posArg_meas : Measurable posArg :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const
private theorem posArg_pos (r) : 0<posArg r := by dsimp [posArg]; split <;> positivity

theorem free_iff {d m α : ℝ} (hd : 1<d) (J : Charge) (hm : 0<m) (hα : 0<α) :
    IntegrableOn (tiltedDensity b m α 0 (lowest hd J).u) (Ioc 0 1) ↔ 2*α<d-1 :=
  let s := lowest hd J
  (free_normalization_threshold b hm hα hd (zero_lt_one.trans_le (charge_ge_one J)) s.u s.gradient
    s.continuous.continuousOn s.zero s.positive s.first s.second).1

theorem normalized_source_graph {d m α : ℝ} (hd : 1<d) (J : Charge) (hm : 0<m) (hα : 0<α)
    (h : 2*α<d-1) {W : G.Modes b→ℝ} (h0 : ∀ z,0≤W z) (h1 : ∀ z,W z≤1) :
    let μ := commonLaw b m α (lowest hd J).u
    IsProbabilityMeasure μ ∧ Integrable (fun r => D.mass W m (sqrt (r^α)) r) μ := by
  let s := lowest hd J
  let μ := commonLaw b m α s.u
  have H := normalized_graph D.routing hm hα hd (zero_lt_one.trans_le (charge_ge_one J)) s.u s.gradient
    s.continuous.continuousOn s.zero s.positive s.first s.second h
  have aePos : ∀ᵐ r ∂μ, r∈Ioc (0:ℝ) 1 := by
    apply ae_smul_measure
    apply withDensity_absolutelyContinuous _ _ |>.ae_le
    exact ae_restrict_mem measurableSet_Ioc
  have meas := D.measurable_mask hm (continuous_sqrt.measurable.comp (posArg_meas.pow_const α))
    (fun r => sqrt_pos.mpr (rpow_pos_of_pos (posArg_pos r) _)) posArg_meas posArg_pos h0 h1
  refine ⟨H.1,H.2.mono' (meas.aestronglyMeasurable.congr ?_) ?_⟩
  · filter_upwards [aePos] with r hr
    simp [posArg,hr.1]
  · filter_upwards [aePos] with r hr
    rw [Real.norm_of_nonneg (show 0≤D.mass W m (sqrt (r^α)) r from tsum_nonneg (fun z => mul_nonneg (h0 z) (norm_nonneg _)))]
    exact (D.masked_sum hm (sqrt_pos.mpr (rpow_pos_of_pos hr.1 _)) hr.1 h0 h1).2

theorem quartic_sextic {d α m : ℝ} (chart : (d=4 ∧ α=1) ∨ (d=6 ∧ α=2))
    (J : Charge) (hm : 0<m) :
    ∃ hd : 1<d, let μ := commonLaw b m α (lowest hd J).u
      IsProbabilityMeasure μ ∧ Integrable (fun r => ∑' z,‖D.bareAmplitude m (sqrt (r^α)) r z‖) μ := by
  have H : 1<d ∧ 0<α ∧ 2*α<d-1 := by rcases chart with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  refine ⟨H.1,?_⟩
  simpa only [mass,one_mul] using D.normalized_source_graph H.1 J hm H.2.1 H.2.2
    (W:=fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)

end ChordGraph
end UV.HeatLinkMarks
