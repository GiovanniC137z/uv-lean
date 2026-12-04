import UV.HeatLinkSourceSewing
import UV.HeatLinkSourceMatrixEntries
import UV.HeatLinkSourceExhaustion
import UV.HeatLinkSourceGibbs

/-! Bare coefficients indexed by the terms of the finite Berezin and Wick
expansions. The graph, its signed incidence, all Taylor factorials and the
fixed boundary covariance factors are determined by these finite data. -/
noncomputable section
open Classical MeasureTheory MeasureTheory.Measure Real Finset Set Filter UV.SectorPlane UV.HeatLinkGround
open UV.ChargedBridge (AngularCharge chargedBasis)
open UV.ContinueCollarHSIdentity (radialMeasure RadialL2)
namespace UV.HeatLinkMarks.ElectricOrders

structure Pattern (b : NormalReciprocalBasis) where
  visits : ℕ
  chains : ℕ
  tests : ℕ
  permutation : Equiv.Perm (Fin visits)
  endpoints : Equiv.Perm (Fin chains)
  length : Fin chains→ℕ
  order : NativeVisit visits length→ℕ
  directions : Slots length order→UnitVector OSFourSpace
  tester : Fin tests→UnitVector OSFourSpace
  momenta : Fin tests→NormalReciprocalLattice b
  incoming : Fin chains→NormalReciprocalLattice b
  outgoing : Fin chains→NormalReciprocalLattice b
  firstSpin : Fin chains→Fin 4
  lastSpin : Fin chains→Fin 4
  pairs : List (Fin (Fintype.card (Slots length order ⊕ Fin tests))×Fin (Fintype.card (Slots length order ⊕ Fin tests)))
  occurs : pairs∈UV.CurvatureWick.matchings (Fintype.card (Slots length order ⊕ Fin tests))
    (List.ofFn fun i : Fin (Fintype.card (Slots length order ⊕ Fin tests)) => i)

namespace Pattern
variable {b : NormalReciprocalBasis} (p : Pattern b)
abbrev ends := matchingWord p.occurs
abbrev topology := sourceShape p.permutation⁻¹ (Fintype.card (Internal p.ends)) p.length p.order
abbrev graph : ChordGraph p.topology b (Fintype.card (External p.ends)) :=
  graphOfWord p.permutation⁻¹ p.ends p.directions p.momenta (p.incoming ∘ p.endpoints) p.outgoing
    (p.firstSpin ∘ p.endpoints) p.lastSpin

/-- Constants in one labelled term; separate assignments with the same
numerical momenta retain their multiplicity in the finite coefficient sum. -/
def scalar : ℂ :=
  (((Equiv.Perm.sign p.permutation : ℤ) : ℂ)*((Equiv.Perm.sign p.endpoints : ℤ):ℂ)) *
  (-1)^(∑ i,p.length i)*(p.visits.factorial:ℂ)⁻¹ *
  (∏ a : NativeVisit p.visits p.length,((p.order a+1).factorial:ℂ)⁻¹) *
  (∏ i : {i : Fin p.pairs.length // ¬internalPair p.ends i},
    (testCov p.ends (Sum.elim p.directions p.tester) p.momenta i.val:ℂ))

def term (m σ r : ℝ) (y : ChordGraph.WordModes p.topology b) := p.scalar*p.graph.wordCoefficient m σ r y

theorem full_sum {m σ r : ℝ} (hm : 0<m) (hs : 0<σ) (hr : 0<r) :
    Summable (fun y => ‖p.term m σ r y‖) ∧
    (∑' y,‖p.term m σ r y‖)=‖p.scalar‖*(∑' z,‖p.graph.bareAmplitude m σ r z‖) := by
  have S := p.graph.word_sum hm hs hr
  simp only [term,norm_mul,tsum_mul_left,S.2]
  exact ⟨S.1.mul_left _,True.intro⟩

/-- The entire lattice of the original (uneliminated) intermediate labels
is summed at a single charged ground-state radius drawn from the free law. -/
theorem normalized_order {d m α : ℝ} (hd : 1<d) (J : Charge) (hm : 0<m) (hα : 0<α) (gap : 2*α<d-1) :
    let μ := commonLaw b m α (lowest hd J).u
    IsProbabilityMeasure μ ∧ Integrable (fun r => ∑' y,‖p.term m (sqrt (r^α)) r y‖) μ := by
  intro μ
  have H := p.graph.normalized_source_graph hd J hm hα gap (W:=fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  have hi : Integrable (fun r => ‖p.scalar‖*∑' z,‖p.graph.bareAmplitude m (sqrt (r^α)) r z‖) μ := by
    simpa only [ChordGraph.mass,one_mul] using H.2.const_mul ‖p.scalar‖
  refine ⟨H.1,hi.congr ?_⟩
  have support : ∀ᵐ r ∂μ,r∈Ioc (0:ℝ) 1 := by
    apply ae_smul_measure
    apply withDensity_absolutelyContinuous _ _ |>.ae_le
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [support] with r hr
  exact (p.full_sum hm (sqrt_pos.mpr (rpow_pos_of_pos hr.1 α)) hr.1).2.symm

theorem two_charts {d α m : ℝ} (h : (d=4 ∧ α=1)∨(d=6 ∧ α=2)) (J : Charge) (hm : 0<m) :
    ∃ hd : 1<d, let μ := commonLaw b m α (lowest hd J).u
      IsProbabilityMeasure μ ∧ Integrable (fun r => ∑' y,‖p.term m (sqrt (r^α)) r y‖) μ := by
  have H : 1<d ∧ 0<α ∧ 2*α<d-1 := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  exact ⟨H.1,p.normalized_order H.1 J hm H.2.1 H.2.2⟩

/-- The geometric cutoff and every photon time window stay inside the same
positive integral, while the determinant signs and probe factors are constant. -/
theorem order_tail {d m α c : ℝ} (hd : 1<d) (J : Charge) (hm : 0<m) (hα : 0<α)
    (gap : 2*α<d-1) (hc : 0<c) (hc' : c<2*charge J/(d-1)) {l : ℕ}
    (a : Fin l→InternalLine p.topology) (M : ℝ) :
    ∃ B C : ℝ, 0≤B ∧ 0≤C ∧ ∀ E δ, (∀ i∈E,0≤δ i) → ∀ R : ℝ,0≤R → ∀ η : ℝ,0<η → η≤1 →
      let S := Ioc (0:ℝ) 1 ∩ {r | r^α<η}
      let density := fun W r => ‖p.scalar‖*p.graph.slicedDensity m α (lowest hd J).u E δ W r
      (∫ r in S,density (hardInternal a R) r) ≤ B*(1+R)^(-M)*exp (-c*η^(-(d-1)/α))*(∏ i∈E,δ i) ∧
      (∫ r in S,density (fun _ => 1) r) ≤ C*exp (-c*η^(-(d-1)/α))*(∏ i∈E,δ i) := by
  obtain ⟨B,C,b0,c0,H⟩ := p.graph.short_durations hd J hm hα gap hc hc' a M
  refine ⟨‖p.scalar‖*B,‖p.scalar‖*C,mul_nonneg (norm_nonneg _) b0,mul_nonneg (norm_nonneg _) c0,?_⟩
  intro E δ hδ R hR η hη h1 S density
  have K := H E δ hδ R hR η hη h1
  dsimp only [density,S]
  simp only [integral_const_mul,mul_assoc]
  exact ⟨by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left K.1 (norm_nonneg p.scalar),
    by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left K.2 (norm_nonneg p.scalar)⟩

theorem gibbs_order (J : AngularCharge) {m κ β : ℝ} (hm : 0<m) (hκ : 0<κ) (hβ : 0<β) :
    Summable (fun i => exp (-β*(chargedBasis J).energy i)*
      ∫ r,‖p.scalar‖*(p.graph.collarDensity m κ r*‖ChordGraph.basis J i r‖^2) ∂radialMeasure) := by
  simp only [integral_const_mul,mul_left_comm _ ‖p.scalar‖]
  exact (p.graph.gibbs_graph J hm hκ hβ).mul_left _

end Pattern
end UV.HeatLinkMarks.ElectricOrders
