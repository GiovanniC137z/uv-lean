import UV.PhysicalHoppingLabels

/-! Position-space identifications for the very same labels and slots as
the joint bounds. In the box the carrier closes, but the lifted spatial
displacements need not add to zero. -/

noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

theorem placement_slot_product {N : ℕ} (A : HoppingPlacement N) (z : Fin N → OrderedHopStep) :
    A.coefficient * (∏ j, A.slotFactors j (z j)) = A.eval z := by
  simp only [slotFactors_eq,eval]
  congr 1
  induction A.insertions with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons,List.prod_cons,prod_mul_distrib,ih]
    simp

theorem placed_position_density {n : ℕ} (A : HoppingPlacement (n+2)) (σ : ℝ)
    (s : Fin (n+2) → ℝ) (z : Fin (n+2) → OrderedHopStep) :
    let L := A.chargedLoop s
    A.eval z * (∏ j, hoppingSlotDensity (barePair (s j)) σ (z j)) =
      A.coefficient * ∏ j, (L.time j).positionDensity (z j).1 * (L.space j).positionDensity σ (z j).2 := by
  intro L
  have h (j) : (L.time j).positionDensity (z j).1 * (L.space j).positionDensity σ (z j).2 =
      A.slotFactors j (z j) * hoppingSlotDensity (barePair (s j)) σ (z j) :=
    hopping_placed_density (atIndex A.insertions j) (barePair (s j)) σ (z j)
  simp_rw [h]
  rw [prod_mul_distrib,←mul_assoc,placement_slot_product]

private theorem lifted_bands {n : ℕ} {m : ℝ} (hm : 0<m) (σ g : ℝ)
    (z : Fin (n+2) → OrderedHopStep) (hz : ∀ j, (z j).1 ≠ 0) :
    liftedLogWord m σ g z = evenLogFactor n * (g:ℂ)^(n+2) *
      ∑ s : Bool, ∏ j, hoppingSlotDensity (barePair (bandMass n s m j)) σ (z j) := by
  let l := List.ofFn (id : Fin (n+2) → Fin (n+2))
  have hl : l.length=n+2 := List.length_ofFn
  unfold liftedLogWord evenLogFactor
  split
  next he =>
    rw [orderedHop_even_trace _ l (by rw [hl]; exact he)]
    congr 1
    · push_cast; ring
    · apply sum_congr rfl
      intro s _
      let e := finCongr hl
      apply Fintype.prod_equiv e
      intro j
      have hj : l.get j = e j := by simp only [l,List.get_eq_getElem,List.getElem_ofFn,id_eq]; rfl
      rw [hj,bandMass,orderedHop_bare_oriented hm σ _ _ (hz (e j))]
      rfl
  next he =>
    rw [orderedHop_odd_trace_zero _ l (by omega)]
    ring

/-- Both alternating band assignments and all allowed marks occur in the
ordinary logarithm. This identity is on lifted displacements, before taking
the carrier return and the spatial Fourier trace. -/
theorem lifted_marked_bands {M n : ℕ} (mk : Fin M → ElectricMark)
    {m : ℝ} (hm : 0<m) (σ g : ℝ) (z : Fin (n+2) → OrderedHopStep) (hz : ∀ j, (z j).1 ≠ 0) :
    (∏ i, liftedCurrent (mk i) z) * liftedLogWord m σ g z =
      evenLogFactor n * (g:ℂ)^(n+2) * ∑ s : Bool, ∑ a : Fin M → Fin (n+2),
        let A := straightPlacement a mk
        let L := A.chargedLoop (bandMass n s m)
        A.coefficient * ∏ j, (L.time j).positionDensity (z j).1 * (L.space j).positionDensity σ (z j).2 := by
  rw [lifted_current_expansion,lifted_bands hm σ g z hz,mul_left_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  rw [sum_mul]
  exact sum_congr rfl fun a _ => placed_position_density (straightPlacement a mk) σ (bandMass n s m) z

def positionEquiv (n M : ℕ) :
    ((a : Fin M → Fin (n+2)) × ((i : Fin M) → EndpointChoice (a i))) ≃ (Fin M → EndPosition n) :=
  ⟨fun a i => ⟨a.1 i,a.2 i⟩,fun f => ⟨fun i => (f i).1,fun i => (f i).2⟩,fun _ => rfl,fun _ => rfl⟩

theorem continuum_position_sum {n M : ℕ} (mk : Fin M → ElectricMark)
    (d : Fin (n+1) → OrderedHopStep) :
    (∏ i, (mk i).current (returnPath d)) = (∏ i, ((min 1 (mk i).routingRadius : ℝ):ℂ)) *
      ∑ f : Fin M → EndPosition n,
        ∫ r, (combinedTerm mk (fun i => (f i).1) (fun i => (f i).2) r).eval (orderedHopStepAt d)
          ∂hoppingInterpolationCube M := by
  rw [return_current_placement_expansion]
  congr 1
  rw [←(positionEquiv n M).sum_comp, Fintype.sum_sigma]
  rfl

/-- The exact per-loop Fourier integrals with the position indexing used
in the joint estimate. The coupling power is in the Fourier word. -/
theorem continuum_position_log {n M : ℕ} (mk : Fin M → ElectricMark) (m σ g : ℝ) :
    markedLogFourier mk m σ g (n+1) = evenLogFactor n *
      ∑ s : Bool, (∏ i, ((min 1 (mk i).routingRadius : ℝ):ℂ)) *
        ∑ f : Fin M → EndPosition n, ∫ r,
          let A := combinedTerm mk (fun i => (f i).1) (fun i => (f i).2) r
          A.coefficient * (((2*Real.pi)^4)⁻¹ •
            (∫ p, (A.chargedLoop (bandMass n s m)).word g σ p)) ∂hoppingInterpolationCube M := by
  rw [evenLogFactor_band,mul_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro s _
  unfold markedBandFourier
  rw [mul_left_comm]
  congr 1
  rw [←(positionEquiv n M).sum_comp,Fintype.sum_sigma,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  rw [←integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [HoppingFourierLoop.word,Complex.ofReal_one,one_pow,one_mul,integral_const_mul,
    positionEquiv,Equiv.coe_fn_mk,show bandMass n s m = fun j : Fin (n+2) => orderedHopSignedMass m (orderedHopBand s j) from rfl,
    Complex.real_smul]
  ring

end UV.SectorPlane.OrderedTwoBandPath
