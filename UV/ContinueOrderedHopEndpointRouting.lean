import UV.ContinueOrderedHopEndpointTerms

/-! Complete labelled endpoint representatives whose integrands are actual
finite placement words on the original charged slots. -/

noncomputable section
open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

def scalarPulseTerm {N : ℕ} (j : Fin N) (ν : ℝ) : HoppingPlacement N :=
  (alongPrefix j.val j.isLt.le (fun _ => .timeShift ν)).combine (atSlot j (.pulse ν))

private theorem pulse_eval (P : OrderedTwoBandPath) (j : Fin P.hops) (ν : ℝ) :
    P.pulse j ν = openingFourierWave ν (P.time 0) * (scalarPulseTerm j ν).eval P.hopVector := by
  rw [P.scalar_interval_mark,P.temporal_vertex_phases j]
  simp only [scalarPulseTerm,eval_combine,eval_prefix,eval_atSlot,hopVector,HoppingSlotInsertion.factor,Fin.coe_castLE]
  rw [Fin.prod_univ_eq_prod_range (fun x => openingFourierWave ν (P.duration x)) j.val,mul_assoc]

def zeroLinkTerm {N : ℕ} (j : Fin N) (e : UnitVector Spatial) : HoppingPlacement N :=
  (atSlot j (.link e 0)).scale (-Complex.I)

private theorem zero_link_eval (P : OrderedTwoBandPath) (j : Fin P.hops) (e : UnitVector Spatial) :
    (zeroLinkTerm j e).eval P.hopVector = (⟪e.val,P.step j⟫:ℂ) := by
  simp only [zeroLinkTerm,eval_scale,eval_atSlot,hopVector,HoppingSlotInsertion.factor,orderedHop_zero_spatial_mark]
  rw [real_inner_comm e.val,←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

def softScalarTerm {N : ℕ} (j : Fin N) (i : Fin (j.val+1)) (t : Bool)
    (ν : ℝ) (p : Spatial) (θ : ℝ) : HoppingPlacement N :=
  (differenceTerm j i t 0 θ 0 1 0 p (orderedHopSoftDirection p)).combine (scalarPulseTerm j ν)

def softTransverseTerm {N : ℕ} (j : Fin N) (i : Fin (j.val+1)) (t : Bool)
    (ν : ℝ) (p : Spatial) (e : UnitVector Spatial) (s θ : ℝ) : HoppingPlacement N :=
  let Q := Real.sqrt (ν^2+‖p‖^2)
  (differenceTerm j i t s θ (ν/Q) (‖p‖/Q) ν p (orderedHopSoftDirection p)).combine (zeroLinkTerm j e)

theorem soft_scalar_terms (P : OrderedTwoBandPath) (j : Fin P.hops) (ν : ℝ) (p : Spatial) :
    P.routedDifference j 0 0 1 0 p (orderedHopSoftDirection p)*P.pulse j ν =
      P.baseWave ν p * ∫ θ in (0:ℝ)..1, ∑ i : Fin (j.val+1),
        ((softScalarTerm j i true ν p θ).eval P.hopVector+(softScalarTerm j i false ν p θ).eval P.hopVector) := by
  rw [P.difference_terms,P.pulse_eval]
  simp only [softScalarTerm,eval_combine,←add_mul,←sum_mul,intervalIntegral.integral_mul_const]
  have hb : P.baseWave 0 p * openingFourierWave ν (P.time 0) = P.baseWave ν p := by
    simp [baseWave,openingFourierWave,mul_comm]
  rw [←hb]
  ac_rfl

theorem soft_transverse_terms (P : OrderedTwoBandPath) (j : Fin P.hops) (ν : ℝ) (p : Spatial)
    (e : UnitVector Spatial) :
    let Q := Real.sqrt (ν^2+‖p‖^2)
    (⟪e.val,P.step j⟫:ℂ)*(∫ s in (0:ℝ)..1,
      P.routedDifference j s (ν/Q) (‖p‖/Q) ν p (orderedHopSoftDirection p)) =
      P.baseWave ν p * ∫ s in (0:ℝ)..1, ∫ θ in (0:ℝ)..1, ∑ i : Fin (j.val+1),
        ((softTransverseTerm j i true ν p e s θ).eval P.hopVector+
          (softTransverseTerm j i false ν p e s θ).eval P.hopVector) := by
  intro Q
  simp_rw [P.difference_terms j]
  simp only [softTransverseTerm,eval_combine,P.zero_link_eval,←add_mul,←sum_mul,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
  ac_rfl

/-- One coefficient of the hard or soft gauge-current representative. Both
soft and hard branches use only physical slot insertions. -/
def ElectricMark.routedRepresentative (m : ElectricMark) {N : ℕ} (j : Fin N)
    (z : Fin N → OrderedHopStep) : ℂ :=
  let ν := m.frequency
  let p := m.momentum
  if m.routingRadius ≤ 1 then
    match m.polarization with
    | .density => ∫ θ in (0:ℝ)..1, ∑ i : Fin (j.val+1),
        ((softScalarTerm j i true ν p θ).eval z + (softScalarTerm j i false ν p θ).eval z)
    | .spatial e => ∫ s in (0:ℝ)..1, ∫ θ in (0:ℝ)..1, ∑ i : Fin (j.val+1),
        ((softTransverseTerm j i true ν p e s θ).eval z + (softTransverseTerm j i false ν p e s θ).eval z)
  else (ordinaryTerm j m).eval z

theorem ElectricMark.routed_slot_representation (m : ElectricMark) (P : OrderedTwoBandPath) (j : Fin P.hops) :
    m.routedSlot P j = P.baseWave m.frequency m.momentum * m.routedRepresentative j P.hopVector := by
  rcases m with ⟨ν,p,_|e⟩
  · by_cases h : ‖p‖ ≤ 1
    · simpa only [routedSlot,routedRepresentative,routingRadius,if_pos h] using P.soft_scalar_terms j ν p
    · simpa only [routedSlot,routedRepresentative,routingRadius,if_neg h] using P.hard_term j ⟨ν,p,.density⟩
  · by_cases h : Real.sqrt (ν^2+‖p‖^2) ≤ 1
    · simpa only [routedSlot,routedRepresentative,routingRadius,if_pos h] using P.soft_transverse_terms j ν p e
    · simpa only [routedSlot,routedRepresentative,routingRadius,if_neg h] using P.hard_term j ⟨ν,p,.spatial e⟩

/-- The exact source-derived product of currents on a based complete path,
now expressed entirely in terms of the finite placements that have the
proved charged Fourier images. -/
theorem return_current_representative {n : ℕ} (d : Fin n → OrderedHopStep)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ElectricMark) :
    (∏ i, (m i).current (returnPath d)) = (∏ i, ((min 1 (m i).routingRadius : ℝ):ℂ)) *
      ∑ a : ι → Fin (n+1), ∏ i, (m i).routedRepresentative (a i) (orderedHopStepAt d) := by
  rw [orderedHop_current_product_routing]
  simp_rw [ElectricMark.routed_slot_representation,return_baseWave,one_mul,
    show (returnPath d).hopVector = orderedHopStepAt d from funext (return_hopVector d)]
  rfl

end UV.SectorPlane.OrderedTwoBandPath
