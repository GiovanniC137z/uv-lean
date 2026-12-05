import UV.MarkedRootDuhamelAdapter

/-! The complete absolute source graph associated with each actual nonzero
Wick summand, with common radial and proper-time laws. -/

noncomputable section
open MeasureTheory Set Real UV.SectorPlane Filter
open scoped Classical Topology
namespace UV.MarkedRoot.OrderedAction
variable {b : NormalReciprocalBasis} {L : ℕ} {A B : Type*}
variable (R : RawOccurrenceWord L (A ⊕ B))
variable (P : List (Fin R.internalList.length × Fin R.internalList.length))
  (hP : P ∈ UV.CurvatureWick.matchings R.internalList.length (List.ofFn (fun i : Fin R.internalList.length => i)))

theorem RawOccurrenceWord.nonzero_pair_momentum (T : Probes b (A ⊕ B))
    (hn : UV.CurvatureWick.matchingWeight (R.wickCovariance T) P ≠ 0) (j : Fin P.length) :
    R.pairMomentum P T j ≠ 0 := by
  rw [R.nonzero_wick_pair_product P T hn] at hn
  have hp := Finset.prod_ne_zero_iff.mp hn j (Finset.mem_univ j)
  intro hz
  apply hp
  simp [barePair,hz]

/-- Each nonzero actual positional Wick term is transported to its sewn
coefficient including the deterministic per-port probe amplitudes. The
extension in the independent photon momenta is fully integrable, including
all independent proper times, charged momenta, and the common lowest
nonzero-angular-mode radial law. The common normalization is strictly
positive. In particular, these are actual raw source terms, not an
arbitrary pre-assumed Marks envelope. -/
theorem RawOccurrenceWord.actual_raw_ground_graph (T : Probes b (A ⊕ B))
    (hn : UV.CurvatureWick.matchingWeight (R.wickCovariance T) P ≠ 0)
    (hg : ∀ i, R.vector i=false → R.slots i 0=none)
    (a : OSFourSpace) (ha : a∉NormalReciprocalLattice b)
    {d : ℝ} (hd : 1<d) (J : UV.HeatLinkGround.Charge)
    (hcrit : 6 < d-1 ∨ (d-1=6 ∧ 3*torusVolume b/(16*π^3)<2*UV.HeatLinkGround.charge J/(d-1))) :
    let W := R.sew P hP
    let u := (UV.HeatLinkGround.lowest hd J).u
    let Z := ∫ r in Ioc 0 1,weighted (freeLog (basisTrace b a)) u 0 r
    let F := fun s : ℝ × Samples P.length L b W.SimplexSpace =>
      R.probeAmplitude P hP T * ((weighted (freeLog (basisTrace b a)) u 0 s.1 *
        W.sewnCoefficient a (R.externalMomentum T) (R.externalAxis T)
          s.2.2.1 (R.pairIn P T) (R.pairOut P T) s.1 s.2.2.2
          (W.simplexFractions s.2.1)) / Z)
    (∀ j, R.pairMomentum P T j ≠ 0) ∧
    (∀ r x z, F (r,x,R.pairMomentum P T,z) =
      weighted (freeLog (basisTrace b a)) u 0 r * R.rawSewnTerm P hP T a r z (W.simplexFractions x) / Z) ∧
    0<Z ∧ Integrable F (graphLaw P.length L b W.simplexMeasure) := by
  intro W u Z F
  have H := W.actual_ground_sewn_integrable (R.sew_allEnds P hP) a ha
    (R.externalMomentum T) (R.externalAxis T) (R.pairIn P T) (R.pairOut P T) hd J hcrit
  refine ⟨R.nonzero_pair_momentum P T hn,?_,H.1,H.2.2.const_mul _⟩
  intro r x z
  rw [R.rawSewnTerm_eq P hP T hn hg a r z (W.simplexFractions x)]
  dsimp only [F]
  ring

end UV.MarkedRoot.OrderedAction
