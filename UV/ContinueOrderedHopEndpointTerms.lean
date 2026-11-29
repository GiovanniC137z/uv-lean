import UV.ContinueOrderedHopPlacedMonomial

/-! Explicit insertion lists for the ordinary source phases and the
interpolated basepoint differences. The lists depend on incident momenta,
parameters, and hop labels alone. -/

noncomputable section
open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

def baseWave (P : OrderedTwoBandPath) (ν : ℝ) (p : Spatial) :=
  openingFourierWave ν (P.time 0)*twoBandDisplacementWave p (P.position 0)

theorem return_baseWave {n : ℕ} (d : Fin n → OrderedHopStep) (ν : ℝ) (p : Spatial) :
    (returnPath d).baseWave ν p = 1 := by
  have ht : (returnPath d).time 0 = 0 := by rfl
  have hx : (returnPath d).position 0 = 0 := by rfl
  simp [baseWave,ht,hx,openingFourierWave,twoBandDisplacementWave]

theorem base_wave_phase (P : OrderedTwoBandPath) (ν : ℝ) (p : Spatial) :
    openingFourierWave 1 (P.basePhase ν p) = P.baseWave ν p := by
  simp only [basePhase,baseWave,openingFourierWave,twoBandDisplacementWave,Complex.ofReal_one,one_mul,
    Complex.ofReal_add,Complex.ofReal_mul,add_mul,Complex.exp_add]

def ordinaryTerm {N : ℕ} (j : Fin N) (m : ElectricMark) : HoppingPlacement N :=
  let T := alongPrefix j.val j.isLt.le (fun _ => .timeShift m.frequency)
  let S := alongPrefix j.val j.isLt.le (fun _ => .spaceShift m.momentum)
  match m.polarization with
  | .density => (T.combine S).combine (atSlot j (.pulse m.frequency))
  | .spatial e => ((((T.combine S).combine (atSlot j (.timeShift m.frequency))).combine
      (atSlot j (.link e m.momentum))).scale (-Complex.I))

theorem hard_term (P : OrderedTwoBandPath) (j : Fin P.hops) (m : ElectricMark) :
    (match m.polarization with
      | .density => spatialWave m.momentum (P.position j)*P.pulse j m.frequency
      | .spatial e => (⟪e.val,P.step j⟫:ℂ)*P.hopWave j m.frequency m.momentum) =
      P.baseWave m.frequency m.momentum * (ordinaryTerm j m).eval P.hopVector := by
  have htime (ν : ℝ) : (∏ x : Fin j.val, openingFourierWave ν (P.duration x)) =
      ∏ x ∈ range j.val, openingFourierWave ν (P.duration x) :=
    Fin.prod_univ_eq_prod_range (fun x => openingFourierWave ν (P.duration x)) _
  have hspace (p : Spatial) : (∏ x : Fin j.val, twoBandDisplacementWave p (P.step x)) =
      ∏ x ∈ range j.val, twoBandDisplacementWave p (P.step x) :=
    Fin.prod_univ_eq_prod_range (fun x => twoBandDisplacementWave p (P.step x)) _
  rcases m with ⟨ν,p,_|e⟩ <;> dsimp only
  · rw [P.hard_scalar_placement]
    simp only [baseWave,ordinaryTerm,eval_combine,eval_prefix,eval_atSlot,HoppingSlotInsertion.factor,hopVector,
      Fin.coe_castLE,htime,hspace,prod_mul_distrib]
    ring
  · rw [P.hard_transverse_placement]
    simp only [baseWave,ordinaryTerm,eval_combine,eval_scale,eval_prefix,eval_atSlot,HoppingSlotInsertion.factor,
      hopVector,Fin.coe_castLE,htime,hspace,prod_range_succ]
    ring

def interpolatedPhases {N : ℕ} (j : Fin N) (s θ ν : ℝ) (p : Spatial) : HoppingPlacement N :=
  (alongPrefix (j.val+1) j.isLt (fun _ => .timeShift (θ*ν))).combine
    (alongPrefix (j.val+1) j.isLt (fun i => .spaceShift ((θ*segmentWeight s i) • p)))

def interpolatedDerivative {N : ℕ} (j : Fin N) (i : Fin (j.val+1)) (isTime : Bool)
    (s η μ : ℝ) (v : UnitVector Spatial) : HoppingPlacement N :=
  let k := Fin.castLE j.isLt i
  if isTime then (atSlot k .timeDerivative).scale η
  else (atSlot k (.link v 0)).scale (μ*segmentWeight s i)

def differenceTerm {N : ℕ} (j : Fin N) (i : Fin (j.val+1)) (isTime : Bool)
    (s θ η μ ν : ℝ) (p : Spatial) (v : UnitVector Spatial) :=
  (interpolatedDerivative j i isTime s η μ v).combine (interpolatedPhases j s θ ν p)

/-- The basepoint difference equals the explicit finite directional
derivative placement sum at each interpolation point. -/
theorem difference_terms (P : OrderedTwoBandPath) (j : Fin P.hops) (s η μ ν : ℝ)
    (p : Spatial) (v : UnitVector Spatial) :
    P.routedDifference j s η μ ν p v = P.baseWave ν p *
      ∫ θ in (0:ℝ)..1, ∑ i : Fin (j.val+1),
        ((differenceTerm j i true s θ η μ ν p v).eval P.hopVector +
          (differenceTerm j i false s θ η μ ν p v).eval P.hopVector) := by
  simp only [routedDifference,differenceTerm,eval_combine,interpolatedDerivative,Bool.false_eq_true,if_true,if_false,
    eval_scale,eval_atSlot,interpolatedPhases,eval_prefix,Fin.coe_castLE,hopVector,HoppingSlotInsertion.factor,
    ←prod_mul_distrib,←add_mul,←Finset.sum_mul]
  rw [intervalIntegral.integral_const_mul,P.base_wave_phase]
  push_cast
  ac_rfl

end UV.SectorPlane.OrderedTwoBandPath
