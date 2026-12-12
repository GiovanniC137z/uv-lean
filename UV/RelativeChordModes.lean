import UV.RadialSingletCutoff
import UV.ChargedDirichletLattice
import UV.HeatLinkLiftPair
import UV.WilsonChargeDetBound

/-! Four-dimensional massive Fourier-resolvent cost in the estimate for
the relative Wilson chord. Low modes use the per-column operator bound.
High modes use the full Hilbert–Schmidt mass. -/
noncomputable section
namespace UV.RelativeSoft
open Real UV.FurtherCurvatureShell UV.RevisionCurvatureDeterminant

def relativeResolventWeight (m d : ℝ) (k : TorusMode) := (m^2+(d*latticeFrequency k)^2)⁻¹

private theorem relative_cube_cost {m d : ℝ} (hd : 0<d) (N : ℕ) :
    (∑ k∈modeBox N,relativeResolventWeight m d k) ≤ (m^2)⁻¹+(80/d^2)*(N:ℝ)^2 := by
  have shell (n : ℕ) : (∑ k∈modeShell n,relativeResolventWeight m d k)≤(80/d^2)*(n+1) := by
    let t : ℝ := n+1
    have ht : 1≤t := by dsimp [t]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have ht' : 0<t := zero_lt_one.trans_le ht
    have bd k (mem : k∈modeShell n) : relativeResolventWeight m d k ≤ ((d*t)^2)⁻¹ := by
      have height : (latticeHeight k:ℝ)=t := by rw [mem_modeShell.mp mem]; push_cast; rfl
      have h := latticeHeight_le_latticeFrequency k
      rw [height] at h
      exact inv_anti₀ (sq_pos_of_pos (mul_pos hd ht')) ((pow_le_pow_left₀ (mul_pos hd ht').le
        (mul_le_mul_of_nonneg_left h hd.le) 2).trans (le_add_of_nonneg_left (sq_nonneg m)))
    have s := Finset.sum_le_sum bd
    simp only [Finset.sum_const,nsmul_eq_mul,UV.RadialSinglet.cycle_shell_card] at s
    apply s.trans
    change (64*t^3+16*t)*((d*t)^2)⁻¹≤80/d^2*t
    field_simp
    nlinarith only [show 1≤t^2 by nlinarith [sq_nonneg (t-1)]]
  induction N with
  | zero =>
    have only0 : modeBox 0={0} := by
      ext k
      rw [←latticeHeight_le,Finset.mem_singleton]
      constructor
      · intro h; by_contra nz; exact latticeHeight_ne_zero nz (Nat.eq_zero_of_le_zero h)
      · rintro rfl; rw [latticeHeight_le,mem_modeBox]; simp
    simp [only0,relativeResolventWeight,latticeFrequency]
  | succ n ih =>
    have add := Finset.sum_sdiff (f:=relativeResolventWeight m d) (modeBox_mono (Nat.le_succ n))
    change (∑ k∈modeShell n,relativeResolventWeight m d k)+_= _ at add
    rw [←add,Nat.cast_succ]
    have a := add_le_add (shell n) ih
    refine a.trans ?_
    have h : 0≤(80/d^2)*(n:ℝ) := by positivity
    nlinarith only [h]

/-- If the squared Fourier column masses of the chord are bounded by
A/σ² and have sum at most B/σ⁶, the complete mass after the free resolvent
is O(σ⁻⁴). The zero mode is included with denominator m². -/
theorem relative_chord_resolvent_cost {m d σ A B : ℝ} (hm : 0<m) (hd : 0<d)
    (hs : σ∈Set.Ioc (0:ℝ) 1) (hA : 0≤A) (M : TorusMode→ℝ) (nn : ∀ k,0≤M k)
    (col : ∀ k,M k≤A/σ^2) (sm : Summable M) (total : (∑' k,M k)≤B/σ^6) :
    Summable (fun k => M k*relativeResolventWeight m d k) ∧
    (∑' k,M k*relativeResolventWeight m d k) ≤ (A/(m^2)+80*A/d^4+B)/σ^4 := by
  classical
  have hp := hs.1
  let N := ⌊1/(d*σ)⌋₊
  let S := modeBox N
  let w := relativeResolventWeight m d
  let low := fun k => if k∈S then A/σ^2*w k else 0
  have sl : Summable low := summable_of_ne_finset_zero (s:=S) fun k h => if_neg h
  have sw k : 0≤w k := by dsimp [w,relativeResolventWeight]; positivity
  have tail (k) (off : k∉S) : w k≤σ^2 := by
    have hgt : N<latticeHeight k := lt_of_not_ge fun h => off ((latticeHeight_le k N).mp h)
    have hh : (N:ℝ)+1≤latticeHeight k := by exact_mod_cast hgt
    have cut := (Nat.lt_floor_add_one (1/(d*σ))).le.trans (hh.trans (latticeHeight_le_latticeFrequency k))
    have H : σ⁻¹ ≤ d*latticeFrequency k := by
      have t := (div_le_iff₀ (mul_pos hd hp)).mp cut
      apply (inv_le_comm₀ hp (by
        have p := (div_pos zero_lt_one (mul_pos hd hp)).trans_le cut
        exact mul_pos hd p)).mpr
      rw [inv_le_iff_one_le_mul₀ (by
        have p := (div_pos zero_lt_one (mul_pos hd hp)).trans_le cut
        exact mul_pos hd p)]
      linarith only [t]
    have sq := (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) H 2).trans (le_add_of_nonneg_left (sq_nonneg m))
    exact (inv_anti₀ (sq_pos_of_pos (inv_pos.mpr hp)) sq).trans_eq (by simp)
  have major k : M k*w k≤low k+σ^2*M k := by
    by_cases mem : k∈S
    · exact (mul_le_mul_of_nonneg_right (col k) (sw k)).trans (by simp [low,mem,mul_nonneg (sq_nonneg σ) (nn k)])
    · rw [show low k=0 from if_neg mem,zero_add,mul_comm (σ^2)]
      exact mul_le_mul_of_nonneg_left (tail k mem) (nn k)
  have sb := sl.add (sm.mul_left (σ^2))
  have s := sb.of_nonneg_of_le (fun k => mul_nonneg (nn k) (sw k)) major
  refine ⟨s,(s.tsum_le_tsum major sb).trans ?_⟩
  rw [sl.tsum_add (sm.mul_left _),tsum_mul_left,tsum_eq_sum (s:=S) (fun k hk => show low k=0 from if_neg hk)]
  have sum : (∑ k∈S,low k)=(A/σ^2)*(∑ k∈S,w k) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk => if_pos hk
  rw [sum]
  have smallsq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) N) (Nat.floor_le (by positivity : 0≤1/(d*σ))) 2
  have b := (relative_cube_cost (m:=m) hd N).trans (add_le_add_left (mul_le_mul_of_nonneg_left smallsq
    (by positivity : 0≤80/d^2)) _)
  have both := add_le_add (mul_le_mul_of_nonneg_left b (div_nonneg hA (sq_nonneg σ)))
    (mul_le_mul_of_nonneg_left total (sq_nonneg σ))
  apply both.trans
  have shrink : σ^2≤1 := pow_le_one₀ hp.le hs.2
  have budget : A*σ^2≤A := mul_le_of_le_one_right hA shrink
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right budget (pow_nonneg hd.le 4)]

open UV.FurtherOptical Matrix
open scoped Matrix

/-- Multiplication on the right by the actual free Dirac propagator
multiplies the complete squared spin-block norm by its massive weight. -/
theorem relative_chord_spin_block_at {m : ℝ} (hm : 0<m) (q : OSFourSpace) (Y : DiracMatrix) :
    chargeInclusiveSquare (Y*freeDiracPropagator m q) =
      chargeInclusiveSquare Y * (‖q‖^2+m^2)⁻¹ := by
  let R := freeDiracPropagator m q
  let z := ‖q‖^2+m^2
  have star : Rᴴ=(z:ℂ)⁻¹ • freeDiracSymbol m q := by
    simp [R,z,freeDiracPropagator,freeDiracNumerator,freeDiracSymbol,Matrix.conjTranspose_smul,wilson_slash_hermitian]
  have prodR : R*Rᴴ=(z:ℂ)⁻¹ • (1:DiracMatrix) := by
    rw [star,Matrix.mul_smul,show R*freeDiracSymbol m q=1 from freeDiracPropagator_mul_symbol hm q]
  change chargeInclusiveSquare (Y*R)=_
  rw [chargeInclusiveSquare_eq_trace,chargeInclusiveSquare_eq_trace,Matrix.conjTranspose_mul,
    Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc Y R Rᴴ,prodR,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,Matrix.trace_smul]
  simp only [smul_eq_mul,←Complex.ofReal_inv,Complex.re_ofReal_mul]
  unfold z
  ring

theorem relative_chord_spin_block {m d : ℝ} (hm : 0<m) (hd : 0<d) (k : TorusMode) (Y : DiracMatrix) :
    chargeInclusiveSquare (Y*freeDiracPropagator m (d • ChargedDirichlet.modeVector k)) =
      chargeInclusiveSquare Y * relativeResolventWeight m d k := by
  rw [relative_chord_spin_block_at hm,relativeResolventWeight]
  rw [norm_smul,Real.norm_of_nonneg hd.le,ChargedDirichlet.mode_length,add_comm]

/-- Spin and all outgoing modes are summed for each incoming mode of YR₀.
No Fourier diagonality of Y is required. The two input bounds are on Y
before multiplying by the free propagator. -/
theorem relative_chord_spin_sum {m d σ A B : ℝ} (hm : 0<m) (hd : 0<d) (hs : σ∈Set.Ioc (0:ℝ) 1) (hA : 0≤A)
    (Y : TorusMode→TorusMode→DiracMatrix) (columns : ∀ k,Summable fun j => chargeInclusiveSquare (Y j k)) :
    let M := fun k => ∑' j,chargeInclusiveSquare (Y j k)
    let H := fun j k => chargeInclusiveSquare (Y j k*freeDiracPropagator m (d • ChargedDirichlet.modeVector k))
    (∀ k,M k≤A/σ^2) → Summable M → (∑' k,M k)≤B/σ^6 →
    (∀ k,Summable fun j => H j k) ∧ Summable (fun k => ∑' j,H j k) ∧
      (∑' k,∑' j,H j k)≤(A/m^2+80*A/d^4+B)/σ^4 := by
  intro M H col sm total
  have eqn (j k) : H j k=chargeInclusiveSquare (Y j k)*relativeResolventWeight m d k :=
    relative_chord_spin_block hm hd _ _
  have mpos k : 0≤M k := tsum_nonneg fun j => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _
  have result := relative_chord_resolvent_cost hm hd hs hA M mpos col sm total
  simpa only [eqn,tsum_mul_right] using
    (show (∀ k,Summable fun j => chargeInclusiveSquare (Y j k)*relativeResolventWeight m d k) ∧ _ from
      ⟨fun k => (columns k).mul_right _,result⟩)

/-- Restoring the real trace in the finite Fourier determinant estimate
gives the ordinary determinant bound at arbitrary operator norm. -/
theorem relative_chord_section_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) {σ H D : ℝ} (sqcost : UV.WilsonCharge.squareSum X≤H/σ^4)
    (tracecost : X.trace.re≤D/σ^4) :
    ‖(1+X).det‖ ≤ exp ((D+H/2)/σ^4) := by
  have h := UV.WilsonCharge.regularized_det_bound X
  rw [UV.WilsonCharge.regularizedDet,norm_mul,Complex.norm_exp,Complex.neg_re,exp_neg] at h
  have bound := mul_le_mul_of_nonneg_right h (exp_pos X.trace.re).le
  rw [mul_assoc,inv_mul_cancel₀ (exp_pos _).ne',mul_one,←exp_add] at bound
  exact bound.trans (exp_le_exp.mpr ((add_le_add (div_le_div_of_nonneg_right sqcost (by norm_num : (0:ℝ)≤2)) tracecost).trans_eq (by ring)))

end UV.RelativeSoft
