import UV.ThermalPairStandingResponse

/-! Collapse both real standing-wave windings and perform the unit
polarization spin trace. The resulting free-current formula sums one
independent spatial momentum over the full reciprocal lattice. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real MeasureTheory UV.SectorPlane CARTrace
open scoped ComplexConjugate

theorem standing_transfer_square (k : NonzeroWave) (p : OrderedHopWinding) :
    ‖standingTransfer k p‖^2 = ((if p=k.val then 1 else 0)+(if p= -k.val then 1 else 0):ℝ)/2 := by
  have distinct : k.val ≠ -k.val := by
    intro h
    apply k.property
    funext a
    have eq := congrFun h a
    change k.val a = -k.val a at eq
    change k.val a = 0
    omega
  have amp : ‖amplitude k.val‖^2 = (2:ℝ)⁻¹ := by
    obtain w | w := amplitude_opposite k
    all_goals
      rw [w.1]
      simp only [norm_mul,Complex.norm_I,one_mul,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg (sqrt_nonneg _),inv_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold standingTransfer
  by_cases h : p=k.val
  · subst p
    simpa only [if_true,if_neg distinct,mul_one,mul_zero,add_zero,one_div] using amp
  · by_cases opposite : p= -k.val
    · simpa only [if_neg h,if_pos opposite,mul_one,mul_zero,zero_add,Complex.norm_conj,one_div] using amp
    · simp [h,opposite]

private theorem radius_neg (d : ℝ) (p : OrderedHopWinding) : Graph.radius d (-p) = Graph.radius d p := by
  have eq : orderedTorusMomentum (fun _ => d) (-p) = -orderedTorusMomentum (fun _ => d) p := by
    ext i
    change d * (((-p i : ℤ) : ℝ)) = -(d * (p i : ℝ))
    push_cast
    ring
  rw [Graph.radius,eq,norm_neg,Graph.radius]

/-- Fermi energy at exactly the spatial lattice spacing of the box. -/
def windingEnergy (d m : ℝ) (p : OrderedHopWinding) := sqrt (m^2 + Graph.radius d p^2)

def vacuumPairLine (d u m ν : ℝ) (p q : OrderedHopWinding) : ℝ :=
  let D := windingEnergy d m p + windingEnergy d m q
  (Graph.heat d u p * Graph.heat d u q)^2 * (2*D/(ν^2+D^2))

def thermalPairLine (β d u m ν : ℝ) (p q : OrderedHopWinding) : ℝ :=
  let A := windingEnergy d m p
  let B := windingEnergy d m q
  (1-exp (-β*(A+B)))/((1+exp (-β*A))*(1+exp (-β*B))) * vacuumPairLine d u m ν p q

private theorem line_even (β d u m ν : ℝ) (p q : OrderedHopWinding) :
    thermalPairLine β d u m ν (-p) (-q) = thermalPairLine β d u m ν p q := by
  simp only [thermalPairLine,vacuumPairLine,windingEnergy,Graph.heat,radius_neg]

private theorem summed_spins {L : ℝ} (hL : 0<L) (κ r β m ν : ℝ) (j : MaxwellMode)
    (p : OrderedHopWinding × OrderedHopWinding) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let A := thermalPairLine β d (κ*r) m ν p.1 p.2
    (∑ st : Fin 2 × Fin 2, freePairResponse hd β m L κ r j ν (st,p)) =
      (2/L^3) * (‖standingTransfer j.2 (p.1+p.2)‖^2 * A) := by
  intro d hd A
  let W := ‖standingTransfer j.2 (p.1+p.2)‖^2
  let spin (st : Fin 2 × Fin 2) := Complex.normSq (spinPair (polarization hd j) st.1 st.2)
  have val (st : Fin 2 × Fin 2) : freePairResponse hd β m L κ r j ν (st,p) =
      W*A/L^3 * spin st := by
    simp only [freePairResponse,standingWeight,standingPairVertex,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,mul_pow,div_pow,sq_sqrt (pow_nonneg hL.le 3),Complex.sq_norm]
    dsimp only [W,A,thermalPairLine,vacuumPairLine,spin,pairParticle,pairAntiparticle,
      pairPopulation,pairGap,energy,referenceEnergy,windingEnergy,Graph.radius]
    simp only [Complex.sq_norm]
    ring
  rw [Finset.sum_congr rfl (fun st _ => val st),←Finset.mul_sum,show (∑ st,spin st) = 2 from
    (Fintype.sum_prod_type _).trans (unit_spin_pair_weight (polarization hd j))]
  ring

private theorem winding_sum (k : NonzeroWave) (A : OrderedHopWinding → OrderedHopWinding → ℝ)
    (even : ∀ p q, A (-p) (-q) = A p q)
    (S : Summable (fun z : OrderedHopWinding × OrderedHopWinding => ‖standingTransfer k (z.1+z.2)‖^2 * A z.1 z.2))
    (Apos : ∀ p q, 0 ≤ A p q) :
    Summable (fun p => A p (k.val-p)) ∧
      (∑' z : OrderedHopWinding × OrderedHopWinding, ‖standingTransfer k (z.1+z.2)‖^2*A z.1 z.2) =
        ∑' p,A p (k.val-p) := by
  let f (p q : OrderedHopWinding) := ‖standingTransfer k (p+q)‖^2*A p q
  have delta (p q v : OrderedHopWinding) : p+q=v ↔ q=v-p := by
    rw [eq_sub_iff_add_eq,add_comm p q]
  have single (p v : OrderedHopWinding) :
      (∑' q,(if q = v-p then A p q else 0)) = A p (v-p) := by
    rw [tsum_eq_single (v-p) (fun q h => by rw [if_neg h]),if_pos rfl]
  have sm (p v : OrderedHopWinding) : Summable (fun q => if q=v-p then A p q else 0) :=
    summable_of_ne_finset_zero (s := {v-p}) (fun q h => if_neg (by simpa using h))
  have evaluate (p : OrderedHopWinding) : (∑' q,f p q) = (A p (k.val-p) + A p (-k.val-p)) / 2 := by
    have row (q : OrderedHopWinding) : f p q =
        ((if q=k.val-p then A p q else 0) + (if q= -k.val-p then A p q else 0))/2 := by
      simp only [f,standing_transfer_square,delta]
      split_ifs <;> ring
    simp_rw [row]
    rw [tsum_div_const,(sm p k.val).tsum_add (sm p (-k.val)),single,single]
  have sums := S.prod
  change Summable (fun p => ∑' q, f p q) at sums
  have bound : Summable (fun p => A p (k.val-p)) := by
    apply (sums.mul_right 2).of_nonneg_of_le (fun p => Apos ..)
    intro p
    rw [evaluate]
    linarith only [Apos p (-k.val-p)]
  have flip (p : OrderedHopWinding) : A p (-k.val-p) = A (-p) (k.val-(-p)) := by
    rw [←even p (-k.val-p)]
    congr 1
    abel
  have other : Summable (fun p => A p (-k.val-p)) := by
    simp_rw [flip]
    exact (Equiv.neg OrderedHopWinding).summable_iff (f:=fun p => A p (k.val-p)) |>.mpr bound
  refine ⟨bound,?_⟩
  rw [S.tsum_prod]
  change (∑' p,∑' q, f p q) = _
  simp_rw [evaluate]
  rw [tsum_div_const,bound.tsum_add other]
  simp_rw [flip]
  rw [show (∑' p,A (-p) (k.val-(-p))) = ∑' p,A p (k.val-p) from (Equiv.neg OrderedHopWinding).tsum_eq (fun p => A p (k.val-p))]
  ring

/-- The absolute finite-temperature sum for a unit standing mode, after
both species' spin slots and both signed windings have been summed. -/
theorem standing_response_momentum {β L m κ r : ℝ} (hβ : 0<β) (hL : 0<L) (hm : 0<m)
    (hu : 0<κ*r) (j : MaxwellMode) (ν : ℝ) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let R := freePairResponse hd β m L κ r j ν
    let A := thermalPairLine β d (κ*r) m ν
    Summable R ∧ Summable (fun p => A p (j.2.val-p)) ∧
      (∑' v,R v) = (2/L^3) * ∑' p,A p (j.2.val-p) := by
  intro d hd R A
  have W := standing_weight_summable hL hu j
  have smR : Summable R := by
    apply (W.mul_right m⁻¹).of_nonneg_of_le
    · intro v
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (pair_population_bounds hβ hm d ..).1.le)
        (div_nonneg (mul_nonneg (by norm_num) ((show 0 ≤ 2*m by positivity).trans (pair_gap_lower hm.le d _ _))) (by positivity))
    intro v
    let D := pairGap d m (pairParticle v) (pairAntiparticle v)
    have lower : 2*m ≤ D := pair_gap_lower hm.le d ..
    have pos : 0 < D := (mul_pos (by norm_num) hm).trans_le lower
    have cap : 2*D/(ν^2+D^2) ≤ m⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      apply (mul_le_mul_iff_left₀ hm).mp
      rw [mul_right_comm m⁻¹,inv_mul_cancel₀ hm.ne',one_mul]
      nlinarith only [sq_nonneg ν,mul_le_mul_of_nonneg_right lower pos.le]
    change standingWeight hd L κ r j v * _ * _ ≤ _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (mul_le_of_le_one_left (div_nonneg (by positivity) (by positivity))
      (pair_population_bounds hβ hm d ..).2).trans cap
  let u (p : OrderedHopWinding × OrderedHopWinding) := ‖standingTransfer j.2 (p.1+p.2)‖^2 * A p.1 p.2
  let c := 2/L^3
  have cpos : 0 < c := div_pos (by norm_num) (pow_pos hL 3)
  have grouped (p : OrderedHopWinding × OrderedHopWinding) : (∑' s : Fin 2 × Fin 2, R (s,p)) = c*u p := by
    rw [tsum_fintype]
    exact summed_spins hL κ r β m ν j p
  have swap : Summable (fun z : (OrderedHopWinding × OrderedHopWinding) × (Fin 2 × Fin 2) => R z.swap) :=
    (Equiv.prodComm _ _).summable_iff.mpr smR
  have scaled : Summable (fun p => c*u p) := by simpa only [Prod.swap_prod_mk,grouped] using swap.prod
  have Su : Summable u := by simpa only [←mul_assoc,inv_mul_cancel₀ cpos.ne',one_mul] using scaled.mul_left c⁻¹
  have nonneg (p q) : 0 ≤ A p q := by
    have H := (pair_population_bounds hβ hm d (0,p) (0,q)).1.le
    apply mul_nonneg H
    unfold vacuumPairLine windingEnergy
    positivity
  obtain ⟨abs,eq⟩ := winding_sum j.2 A (line_even β d (κ*r) m ν) Su nonneg
  refine ⟨smR,abs,?_⟩
  rw [←(Equiv.prodComm _ _).tsum_eq R]
  change (∑' z : (OrderedHopWinding × OrderedHopWinding) × (Fin 2 × Fin 2),R z.swap) = _
  rw [swap.tsum_prod]
  simp only [Prod.swap_prod_mk,grouped,tsum_mul_left]
  exact congrArg (c*·) eq

end UV.ThermalPair.Smeared.Interaction.Cube
