import UV.OperationalProjector

/-! Matrix elements of the operational replacement on the normalized locked channel. The full arrow pushforward transports both endpoint wave packets. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace InnerProduct ENNReal Topology ComplexConjugate
namespace UV.SectorPlane
variable {E F K : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [MeasurableSpace K] {μ : Measure K}



variable {d : Plane E} (L : OrientedLine d) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*}

variable [Countable ι]

theorem OrientedLine.complete
    (J : MassiveMomentum → F →L[ℂ] H) (hj : ∀ k, ((J k)†).comp (J k)=1)
    (b : MassiveMomentum → HilbertBasis ι ℂ F)
    (hb : ∀ i, AEStronglyMeasurable (fun q => b q i) L.measure)
    (x y : MassiveMomentum → H)
    (hx : Continuous fun q => ((J q)†) (x q))
    (hy : Continuous fun q => ((J q)†) (y q))
    (hs : HasCompactSupport fun q => ((J q)†) (x q))
    (ht : HasCompactSupport fun q => ((J q)†) (y q)) :
    let P := fun k => locked (J k)
    (∀ k, (P k)† = P k ∧ P k*P k=P k) ∧
    (∀ k, HasSum (fun i => conj ((InnerProductSpace.toDual ℂ H (J k (b k i))) (x k)) *
        ((InnerProductSpace.toDual ℂ H (J k (b k i))) (y k))) (inner ℂ (x k) (P k (y k)))) ∧
    ∃ z : ℂ,
      Tendsto (fun h => complexSelector (d.eta L.side) L.mass h
        (fun k => inner ℂ (x k) (P k (y k)))) (𝓝[>] 0) (𝓝 z) ∧
      HasSum (fun i => ∫ k, inner ℂ (x k) (J k (b k i)) * inner ℂ (J k (b k i)) (y k)
        ∂L.measure) z ∧
      z=∫ p, let k := cutArrow L.side p
             inner ℂ (x k) (P k (y k)) ∂d.positiveShellMeasure L.mass := by
  dsimp only
  refine ⟨fun k => ⟨locked_selfadjoint _,(locked_resolution _ (hj k)).1⟩,
    fun k => locked_adjoint_sum _ _ _ _,?_⟩
  obtain ⟨z,hz,hi,he⟩ := L.positive_resolution b hb hx hy hs ht
  refine ⟨z,?_,?_,?_⟩
  · have e : (fun k => inner ℂ (x k) (locked (J k) (y k))) =
        fun k => inner ℂ (((J k)†) (x k)) (((J k)†) (y k)) :=
      funext fun k => ((J k).adjoint_inner_left _ _).symm
    rw [e]
    exact hz
  · apply hi.congr_fun
    intro i
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    change _ = inner ℂ (((J k)†) (x k)) (b k i) * inner ℂ (b k i) (((J k)†) (y k))
    rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  · refine he.trans <| integral_congr_ae (Eventually.of_forall fun p => ?_)
    exact (J (cutArrow L.side p)).adjoint_inner_left _ _

end UV.SectorPlane
