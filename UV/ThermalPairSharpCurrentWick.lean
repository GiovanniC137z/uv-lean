import UV.ThermalPairProjectedCurrentSeries
import UV.ThermalPairCurrentTrace
import UV.ThermalPairPhysicalModeIntegral

/-! A sharp charged current vertex is a scalar times two consecutive
CAR operators. This is the mode series obtained from the physical
standing-wave projection. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real UV.SectorPlane Occupation MeasureTheory
open scoped ComplexConjugate NNReal

abbrev SharpCurrentLabel := ((Fin 2 × Fin 2) × Bool) × (OrderedHopWinding × OrderedHopWinding)

def sharpCurrentLetters (a : SharpCurrentLabel) : CARTrace.Letter × CARTrace.Letter :=
  let b : PairFermionMode := (a.1.1.1.castAdd 2,a.2.1)
  let d : PairFermionMode := (Fin.natAdd 2 a.1.1.2,a.2.2)
  if a.1.2 then ((true,b),(true,d)) else ((false,d),(false,b))

def sharpCurrentScalar {d : ℝ} (hd : 0<d) (L κ r : ℝ) (j : MaxwellMode)
    (a : SharpCurrentLabel) : ℂ :=
  let c := standingPairVertex hd L κ r j a.1.1.1 a.1.1.2 a.2
  if a.1.2 then c else conj c

def sharpCurrentOp {d : ℝ} (hd : 0<d) (L κ r : ℝ) (j : MaxwellMode)
    (a : SharpCurrentLabel) : EndOp :=
  sharpCurrentScalar hd L κ r j a • (CARTrace.operator (sharpCurrentLetters a).1*
    CARTrace.operator (sharpCurrentLetters a).2)

private local instance : LinearOrder PairFermionMode :=
  let e := Countable.exists_injective_nat PairFermionMode
  LinearOrder.lift' e.choose e.choose_spec

private theorem adjoint_creator (i : PairFermionMode) :
    (creator (Γ := MaxwellMode →₀ ℕ) i).adjoint=annihilator i := by
  rw [←occupation_adjoint,ContinuousLinearMap.adjoint_adjoint]

theorem sharp_current_op {d : ℝ} (hd : 0<d) (L κ r : ℝ) (j : MaxwellMode)
    (s t : Fin 2) (b : Bool) (p : OrderedHopWinding × OrderedHopWinding) :
    let C := standingPairVertex hd L κ r j s t p • sharpPair s t p
    sharpCurrentOp hd L κ r j (((s,t),b),p)=if b then C else C.adjoint := by
  intro C
  cases b
  · simp only [sharpCurrentOp,sharpCurrentScalar,sharpCurrentLetters,Bool.false_eq_true,if_false,
      CARTrace.operator,CARTrace.mode]
    change _ = (standingPairVertex hd L κ r j s t p • sharpPair s t p).adjoint
    rw [←ContinuousLinearMap.star_eq_adjoint,star_smul,sharpPair_car,star_mul]
    simp only [CARTrace.mode,if_true,ContinuousLinearMap.star_eq_adjoint,adjoint_creator,Complex.star_def]
  · simp only [sharpCurrentOp,sharpCurrentScalar,sharpCurrentLetters,if_true,CARTrace.operator,
      sharpPair_car,C]

set_option maxHeartbeats 650000 in
/-- The full Hermitian current is an absolutely convergent sum over all
sharp charged pairs, with both orders of the CAR slots retained. -/
theorem standing_current_sharp_sum {L κ r : ℝ} (hL : 0<L) (hκ : 0<κ*r) (j : MaxwellMode) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let J := projection d (L^3) κ r (position L) direction (standingMode hd L j)
    let A := sharpCurrentOp hd L κ r j
    Summable (fun a => ‖A a‖) ∧ (∑' a,A a)=J := by
  intro d hd J A
  let C (p : Fin 2 × Fin 2) (q : OrderedHopWinding × OrderedHopWinding) :=
    standingPairVertex hd L κ r j p.1 p.2 q • sharpPair p.1 p.2 q
  have bound (p : Fin 2 × Fin 2) : Summable (fun q => ‖C p q‖) :=
    (standing_spin_creation_series hL hκ j p.1 p.2).2.1
  have fiber (a : (Fin 2 × Fin 2) × Bool) : Summable (fun q => ‖A (a,q)‖) := by
    rcases a with ⟨⟨s,t⟩,b⟩
    apply (bound (s,t)).congr
    intro q
    change ‖C (s,t) q‖=‖sharpCurrentOp hd L κ r j (((s,t),b),q)‖
    rw [sharp_current_op]
    cases b
    · simp [C]
    · rfl
  have sm : Summable (fun a => ‖A a‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fiber,summable_of_ne_finset_zero (s := Finset.univ) (by simp)⟩
  refine ⟨sm,?_⟩
  rw [sm.of_norm.tsum_prod' (fun a => (fiber a).of_norm),tsum_fintype,Fintype.sum_prod_type]
  have rows (p : Fin 2 × Fin 2) : (∑ b : Bool, ∑' q,A ((p,b),q))=
      (∑' q,C p q)+(∑' q,C p q).adjoint := by
    rcases p with ⟨s,t⟩
    rw [Fintype.sum_bool]
    simp only [A,sharp_current_op,Bool.false_eq_true,if_false,if_true]
    change (∑' q,C (s,t) q)+(∑' q,(C (s,t) q).adjoint)=_
    simp only [←ContinuousLinearMap.star_eq_adjoint,tsum_star]
  simp only [rows,Finset.sum_add_distrib]
  have e := standing_current_series hL hκ j
  change J=standingCurrentCreation hd L κ r j+(standingCurrentCreation hd L κ r j).adjoint at e
  rw [e,standingCurrentCreation,Fintype.sum_prod_type]
  congr 1
  simp only [←ContinuousLinearMap.star_eq_adjoint,star_sum]
  rw [Fintype.sum_prod_type]


/-- The two charged fields at a vertex are simultaneous. Only its
second slot is followed by the physical gap to the next vertex. -/
def sharpCurrentTimes {n : ℕ} (a : Fin n → SharpCurrentLabel) (u : Fin n → ℝ)
    (hu : ∀ i, 0≤u i) : List CARTrace.Timed :=
  (List.ofFn (fun i => ((a i,⟨u i,hu i⟩) : SharpCurrentLabel × ℝ≥0))).flatMap
    (fun x => [((sharpCurrentLetters x.1).1,0),((sharpCurrentLetters x.1).2,x.2)])

theorem sharp_current_duration :
    ∀ {n : ℕ} (a : Fin n → SharpCurrentLabel) (u : Fin n → ℝ) (hu : ∀ i, 0≤u i),
      (CARTrace.duration (sharpCurrentTimes a u hu):ℝ)=∑ i,u i := by
  intro n
  induction n with
  | zero => intro a u hu; simp [sharpCurrentTimes,CARTrace.duration]
  | succ n ih =>
    intro a u hu
    simp only [sharpCurrentTimes,List.ofFn_succ,List.flatMap_cons,List.cons_append,List.nil_append,
      CARTrace.duration,List.map_cons,List.sum_cons,zero_add,NNReal.coe_add,Fin.sum_univ_succ]
    congr 1
    exact ih (fun i => a i.succ) (fun i => u i.succ) fun i => hu i.succ

private theorem car_heat_zero (d m : ℝ) : CARTrace.freeHeat (s := 0) le_rfl d m=1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext z
  simp [CARTrace.freeHeat_apply,CARTrace.boltzmann]

theorem sharp_current_time_word (d m : ℝ) :
    ∀ {n : ℕ} (a : Fin n → SharpCurrentLabel) (u : Fin n → ℝ) (hu : ∀ i, 0≤u i),
      Duhamel.word (fun i => (CARTrace.operator (sharpCurrentLetters (a i)).1*
        CARTrace.operator (sharpCurrentLetters (a i)).2)*CARTrace.freeHeat (hu i) d m)=
      CARTrace.operatorWord d m (sharpCurrentTimes a u hu) := by
  intro n
  induction n with
  | zero => intro a u hu; simp [Duhamel.word,CARTrace.operatorWord,sharpCurrentTimes]
  | succ n ih =>
    intro a u hu
    simp only [Duhamel.word,sharpCurrentTimes,List.ofFn_succ,List.flatMap_cons,List.cons_append,List.nil_append,
      CARTrace.operatorWord,List.map_cons,List.prod_cons,car_heat_zero,mul_one]
    have step := ih (fun i => a i.succ) (fun i => u i.succ) (fun i => hu i.succ)
    unfold CARTrace.operatorWord sharpCurrentTimes at step
    rw [step]
    simp only [mul_assoc]


def chargedWickTerm (β d m L κ r : ℝ) (hd : 0<d)
    {n : ℕ} (j : Fin n → MaxwellMode) (u : Fin n → ℝ) (hu : ∀ i, 0≤u i)
    (a : Fin n → SharpCurrentLabel) : ℂ :=
  let w := sharpCurrentTimes a u hu
  (∏ i,sharpCurrentScalar hd L κ r (j i) (a i)) *
    ((CARTrace.partition β d m:ℂ) * (CARTrace.phases d m w *
      CARTrace.wickValue β d m w.length (w.map Prod.fst)))

set_option maxHeartbeats 850000 in
/-- For each fixed assignment of standing modes, the actual charged
trace in the free coefficient equals the absolutely convergent sum
of its sharp CAR Wick values at the physical ordered gaps. -/
theorem standing_current_word_wick {L m κ r β : ℝ} (hL : 0<L) (hm : 0<m) (hκ : 0<κ*r)
    (hβ : 0<β) {n : ℕ} (j : Fin n → MaxwellMode) {u : Fin n → ℝ} (hu : u∈Duhamel.simplex n β) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let J := fun a => projection d (L^3) κ r (position L) direction (standingMode hd L a)
    let H := CARTrace.freeHeat (sub_nonneg.mpr hu.2.le) d m
    let B := Duhamel.word (fun i => J (j i)*CARTrace.freeHeat (hu.1 i).le d m)
    let F := chargedWickTerm β d m L κ r hd j u (fun i => (hu.1 i).le)
    Summable (fun a => ‖F a‖) ∧
      (∑' z : JointOccupation, ((H*B) (CARTrace.ket z)) z)=∑' a,F a := by
  classical
  intro d hd J H B F
  letI : Nontrivial MatterOccupation := by
    let z : JointOccupation := (∅,0)
    refine ⟨⟨CARTrace.ket z,0,?_⟩⟩
    intro h
    have e := congrArg (fun v : MatterOccupation => v z) h
    simp [CARTrace.ket] at e
  let s := β-∑ i,u i
  let A (i : Fin n) := sharpCurrentOp hd L κ r (j i)
  let Q (i : Fin n) (a : SharpCurrentLabel) := A i a*CARTrace.freeHeat (hu.1 i).le d m
  have Aseries (i : Fin n) : Summable (fun a => ‖A i a‖) ∧ (∑' a,A i a)=J (j i) :=
    standing_current_sharp_sum hL hκ (j i)
  have smQ (i : Fin n) : Summable (fun a => ‖Q i a‖) :=
    (((Aseries i).1).mul_right ‖CARTrace.freeHeat (hu.1 i).le d m‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun a => norm_mul_le ..)
  have sumQ (i : Fin n) : (∑' a,Q i a)=J (j i)*CARTrace.freeHeat (hu.1 i).le d m := by
    rw [←(Aseries i).2]
    exact (((ContinuousLinearMap.mul ℂ EndOp).flip (CARTrace.freeHeat (hu.1 i).le d m)).map_tsum
      (Aseries i).1.of_norm).symm
  let E (i : FreeOccupation) := physicalFreeEnergy d m (freeOccupationEquiv.symm i)
  have eig (i : FreeOccupation) : H (comparisonBasis i)=(exp (-s*E i):ℂ) • comparisonBasis i := by
    rw [comparison_basis_ket]
    apply lp.ext
    funext z
    simp only [H,CARTrace.freeHeat_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    by_cases hz : z=freeOccupationEquiv.symm i
    · subst z; rfl
    · rw [show CARTrace.ket (freeOccupationEquiv.symm i) z=0 from lp.single_apply_ne _ _ _ hz,
        mul_zero,mul_zero]
  have hE : Summable (fun i => exp (-s*E i)) :=
    freeOccupationEquiv.symm.summable_iff.mpr (CARTrace.boltzmann_summable (sub_pos.mpr hu.2) hd hm)
  have nuclear := Duhamel.heat_nuclear comparisonBasis H E s eig hE
  obtain ⟨sm,eq⟩ := Duhamel.nuclear_word_mode_sum nuclear comparisonBasis Q smQ
  have traceEq (a : Fin n → SharpCurrentLabel) :
      Duhamel.diagonalTrace comparisonBasis (H*Duhamel.word (fun i => Q i (a i)))=F a := by
    let c (i : Fin n) := sharpCurrentScalar hd L κ r (j i) (a i)
    let w := sharpCurrentTimes a u (fun i => (hu.1 i).le)
    let P (i : Fin n) := (CARTrace.operator (sharpCurrentLetters (a i)).1*
      CARTrace.operator (sharpCurrentLetters (a i)).2)*CARTrace.freeHeat (hu.1 i).le d m
    have wordEq : Duhamel.word (fun i => Q i (a i)) =
        (∏ i,c i) • CARTrace.operatorWord d m w := by
      rw [←sharp_current_time_word d m a u (fun i => (hu.1 i).le),←Duhamel.word_smul]
      have e (i : Fin n) : Q i (a i)=c i • P i := by
        dsimp only [Q,A,sharpCurrentOp,c,P]
        exact Algebra.smul_mul_assoc ..
      simp only [e,P]
    have time : (CARTrace.duration w:ℝ)=∑ i,u i := sharp_current_duration a u _
    have hw : (CARTrace.duration w:ℝ)≤β := time.trans_le hu.2.le
    have h0 : CARTrace.freeHeat (sub_nonneg.mpr hw) d m=H := by
      unfold H
      congr 1
      rw [time]
    have cTrace := CARTrace.ordered_word_wick hβ hd hm w hw
    rw [h0] at cTrace
    have rTrace := (div_eq_iff (Complex.ofReal_ne_zero.mpr (CARTrace.partition_pos hβ hd hm).ne')).mp cTrace
    rw [wordEq,free_basis_diagonal,Algebra.mul_smul_comm]
    simp only [ContinuousLinearMap.smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,tsum_mul_left]
    rw [rTrace]
    dsimp only [F,chargedWickTerm]
    ring
  simp_rw [sumQ] at eq
  change Duhamel.diagonalTrace comparisonBasis (H*B)=_ at eq
  simp only [traceEq] at sm eq
  rw [free_basis_diagonal] at eq
  exact ⟨sm,eq⟩


set_option maxHeartbeats 600000 in
/-- At unit interaction strength, the integrated vacuum coefficient is
the sum over standing modes of the product of the independent charged
and photon Wick evaluations. Each charged sum is taken at its fixed
mode assignment and time before the outer mode sum and integral. -/
theorem cube_standing_integrated_both_wick {L m κ r β : ℝ} (hL : 0<L) (hm : 0<m)
    (hκ : 0<κ) (hr : 0<r) (hβ : 0<β)
    (T : OccupationDynamics (2*π/L) m β 0) (K : CARTrace.Op) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let v := standingMode hd L
    let W := projectedInteraction (V := L^3) hd (pow_pos hL 3) hκ hr 1
      (position L) direction v (standing_modes_orthonormal hd hL)
    let U := occupationInFreeBasis T hd hm hβ
    (∀ i, K (U.basis i)=((sqrt (1+(U.energy i+U.cost)))⁻¹:ℝ) •
      W ⟨U.basis i,U.photon (U.eigen i).choose⟩) →
    ∀ n : ℕ,
      let F := fun (a : Fin n → MaxwellMode) (u : Fin n → ℝ) => by
        classical
        exact if hu : u∈Duhamel.simplex n β then
          (∑' c,chargedWickTerm β d m L κ r hd a u (fun i => (hu.1 i).le) c)*
            PhotonTrace.readoutWick β d r (PhotonTrace.timedAssignment a u (fun i => (hu.1 i).le))
        else 0
      Summable (fun a => ∫ u in Duhamel.simplex n β, ‖F a u‖) ∧
        (∫ u in Duhamel.simplex n β, Duhamel.diagonalTrace U.basis
          (Duhamel.insertionWord (fun s => K.comp (occupationGraphHeat U s)) (occupationHeat U) β u)) =
          ∑' a, ∫ u in Duhamel.simplex n β,F a u := by
  classical
  intro d hd v W U cols n F
  let J := fun j => projection d (L^3) κ r (position L) direction (v j)
  let G := fun (a : Fin n → MaxwellMode) (u : Fin n → ℝ) =>
    if hu : u∈Duhamel.simplex n β then PhotonTrace.modeWickCoefficient d m r 1 J hu a else 0
  have hf (j : MaxwellMode) : Fiber (J j) :=
    (projection_fibers hd (pow_pos hL 3) (mul_pos hκ hr) (position_measurable L)
      direction_measurable (v j)).1
  have eq (a : Fin n → MaxwellMode) (u : Fin n → ℝ) : G a u=F a u := by
    unfold G F
    by_cases hu : u∈Duhamel.simplex n β
    · rw [dif_pos hu,dif_pos hu]
      have matter := PhotonTrace.modeWickCoefficient_eq_car (r:=r) hβ hd hm 1 J hf hu a
      have sharp := (standing_current_word_wick hL hm (mul_pos hκ hr) hβ a hu).2
      simp only [Complex.ofReal_one,one_smul] at matter
      rw [matter,sharp]
    · rw [dif_neg hu,dif_neg hu]
  have result := PhotonTrace.cube_standing_integrated_wick hL hm hκ hr hβ 1 T K cols n
  change (Summable (fun a => ∫ u in Duhamel.simplex n β, ‖G a u‖)) ∧ _=∑' a,∫ u in Duhamel.simplex n β,G a u at result
  simpa only [eq] using result

end UV.ThermalPair.Smeared.Interaction.Cube
