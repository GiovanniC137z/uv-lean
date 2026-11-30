import UV.WilsonWienerMarkedVertex
import UV.RadialSingletLattice

/-! At fixed common lengths an oriented single-vertex trace with two
opposite transverse Fourier probes has divergent absolute charged sum.
This tests the order of averaging and taking momentum absolute values. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus
open scoped Matrix.Norms.L2Operator ENNReal

theorem principal_not_summable {m w : ℝ} (hm : 0<m) (hw : 0≤w) :
    ¬Summable (fun k : Frequency => (wilsonPrincipal m w k)⁻¹) := by
  intro sum
  let a := m+4*w
  have pos : 0<a := by dsimp [a]; positivity
  have sf : Summable wilsonChargedFactor := by
    convert sum.mul_left a using 1
    funext k
    change 1/(1+∑ i,(k i:ℝ)^2)^2 = a*(a*(1+∑ i,(k i:ℝ)^2)^2)⁻¹
    rw [mul_inv_rev,one_div,mul_left_comm, mul_inv_cancel₀ pos.ne',mul_one]
  have finite : (∑' k : Frequency,ENNReal.ofReal (wilsonChargedFactor k))<⊤ := by
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun k => (wilson_charged_factor_range k).1.le) sf]
    exact ENNReal.ofReal_lt_top
  have crit := RadialSinglet.cycle_lattice_threshold (d:=4) (c:=1) (j:=1) (by norm_num) (by norm_num) (by decide)
  have eq (k : Frequency) : (1+1*∑ i,(k i:ℝ)^2)^((1:ℝ)*(2-4))=wilsonChargedFactor k := by
    have q : 0≤1+∑ i,(k i:ℝ)^2 := by positivity
    rw [one_mul,one_mul,show (2:ℝ)-4= -(2:ℝ) by norm_num,rpow_neg q]
    norm_num [wilsonChargedFactor,one_div]
  have bad := crit.mp (by simpa only [Nat.cast_one,eq] using finite)
  norm_num at bad

theorem fixed_length_trace {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Chart) (box : ∀ i,1≤h i)
    (G : DiracMatrix) (nz : G.trace≠0) :
    let S := fun k : Frequency => ((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+wilsonFreeHop w k h)⁻¹
    ¬Summable (fun k => ‖(S k*G).trace‖) := by
  intro S all
  let p := wilsonPrincipal m w
  let D := fun k => S k-(p k:ℂ)⁻¹ • 1
  let C := 4*(1+w)*((m+4*w)/m)
  have pos (k) : 0<p k := by dsimp [p,wilsonPrincipal]; positivity
  have dom (k) : ‖(D k*G).trace‖ ≤ (4*C*‖G‖)*((p k)⁻¹)^2 := by
    have a := wilson_physical_free_remainder hm hw k h box
    calc
      _ ≤ 4*(‖D k‖*‖G‖) := (wilson_trace_le_opnorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num))
      _ ≤ 4*((C/(p k)^2)*‖G‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a (norm_nonneg _)) (by norm_num)
      _ = _ := by ring
  have ds : Summable (fun k => ‖(D k*G).trace‖) :=
    ((WilsonCharge.principal_square_summable m w).mul_left (4*C*‖G‖)).of_nonneg_of_le (fun _ => norm_nonneg _) dom
  have b (k) : (p k)⁻¹*‖G.trace‖ ≤ ‖(S k*G).trace‖+‖(D k*G).trace‖ := by
    have form : (S k*G).trace-(D k*G).trace=(p k:ℂ)⁻¹*G.trace := by
      simp only [D,sub_mul,smul_mul_assoc,one_mul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,sub_sub_cancel]
    simpa only [form,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (pos k).le] using
      norm_sub_le (S k*G).trace (D k*G).trace
  have full := (all.add ds).of_nonneg_of_le (fun k => mul_nonneg (inv_nonneg.mpr (pos k).le) (norm_nonneg _)) b
  apply principal_not_summable hm hw
  simpa only [mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr nz),mul_one] using full.mul_right ‖G.trace‖⁻¹

/-- The opposite nonzero Fourier probes are transverse to the direction
of the hop. Thus their axial transfers vanish and each integral measures
the signed physical length. Both photon marks lie on the same oriented hop. -/
theorem transverse_two_mark_trace {m w : ℝ} (hm : 0<m) (hw : 0<w) (h : Chart) (box : ∀ i,h i∈Icc (1:ℝ) 2)
    (j : Fin 4) (s : Bool) (q : {p : Frequency // p≠0 ∧ p j=0}) :
    let l := (wilsonHopSign s:ℝ)*h j
    let G := wilsonVisitSpin j (wilsonHopSign s) (h j) w
    let S := fun k : Frequency => ((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+wilsonFreeHop w k h)⁻¹
    ¬Summable (fun k => ‖(((-Complex.I)^2 * wilsonMarkCharacter (wilsonHopSign s*k j) (h j) *
      wilsonSegmentMark (q.val j) l*wilsonSegmentMark (-q.val j) l) • (S k*G)).trace‖) := by
  intro l G S sum
  have sg : wilsonHopSign s≠0 := by cases s <;> norm_num [wilsonHopSign]
  have hl : l≠0 := mul_ne_zero (Int.cast_ne_zero.mpr sg) (zero_lt_one.trans_le (box j).1).ne'
  have tr : G.trace≠0 := by
    rw [show G.trace=(-2*(w:ℂ)) from wilson_visit_spin_trace _ _ _ _]
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hw.ne')
  have one (z : ℤ) : ‖wilsonMarkCharacter z (h j)‖=1 := by
    simpa only [wilsonMarkCharacter,Complex.ofReal_mul,Complex.ofReal_intCast] using Complex.norm_exp_ofReal_mul_I ((z:ℝ)*(h j))
  simp only [q.property.2,neg_zero,wilson_segment_zero,Matrix.trace_smul,smul_eq_mul,norm_mul,norm_pow,norm_neg,
    Complex.norm_I,one_pow,one,one_mul,Complex.norm_real] at sum
  apply fixed_length_trace hm hw.le h (fun i => (box i).1) G tr
  have n0 := mul_ne_zero (norm_ne_zero_iff.mpr hl) (norm_ne_zero_iff.mpr hl)
  simpa only [←mul_assoc,inv_mul_cancel₀ n0,one_mul] using sum.mul_left (‖l‖*‖l‖)⁻¹

end UV.WilsonWiener
