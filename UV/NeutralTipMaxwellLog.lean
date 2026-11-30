import UV.NeutralTipMaxwell
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The longitudinal part removed by the spatial Maxwell projection has a
uniform logarithmic bound, obtained from the full reciprocal lattice. -/
noncomputable section
open Real MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
open UV.SectorPlane
namespace UV.NeutralTipMaxwell

theorem scaled_spacing_le {δ : Fin 3 → ℝ} {d : ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i)
    (k : OrderedHopWinding) : d*‖orderedTorusMomentum (fun _ => 1) k‖ ≤ ‖orderedTorusMomentum δ k‖ := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change d^2*|1*(k i:ℝ)|^2 ≤ |δ i*(k i:ℝ)|^2
  rw [one_mul,sq_abs,sq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le (hδ _) 2) (sq_nonneg _)

theorem endpoint_nonneg (δ : Fin 3 → ℝ) (r : ℝ) (z : Spatial) (k : OrderedHopWinding) :
    0≤endpointTerm δ r z k := by
  unfold endpointTerm
  split
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (cos_le_one _))) (pow_nonneg (norm_nonneg _) 3)

/-- For each positive depth, resumming the cubic shell estimate against
the endpoint multiplier gives the explicit logarithm. No condition on
the length or orientation of the lifted chord occurs. -/
theorem endpoint_log_exact {δ : Fin 3 → ℝ} {d r : ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i)
    (hr : 0<r) (z : Spatial) :
    (∑' k, endpointTerm δ r z k) ≤ (52/d^3)*(-log (1-exp (-(2*r*d)))) := by
  let t := 2*r*d
  let q := exp (-t)
  have ht : 0<t := by dsimp [t]; positivity
  have hn : 0<q := exp_pos _
  have hlt : q<1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hq : |q|<1 := by rwa [abs_of_pos hn]
  let F := fun n : ℕ => q^(n+1)/((n:ℝ)+1)
  have sumF : HasSum F (-log (1-q)) := Real.hasSum_pow_div_log_of_abs_lt_one hq
  have hF (n : ℕ) : 0≤F n := by dsimp [F]; positivity
  have hpos : 0≤ -log (1-q) := by rw [←sumF.tsum_eq]; exact tsum_nonneg hF
  let bound := fun n : ℕ => ENNReal.ofReal (2*q^(n+1)/(d*((n:ℝ)+1))^3)
  let f := fun k => ENNReal.ofReal (endpointTerm δ r z k)
  have hzero : f 0 = 0 := by simp [f,endpointTerm]
  have hrad (n : ℕ) (k : OrderedHopWinding) (hk : (n:ℝ)+1 ≤ ‖orderedTorusMomentum (fun _ => 1) k‖) :
      f k ≤ bound n := by
    by_cases h : k=0
    · simp [h,hzero]
    let p := orderedTorusMomentum δ k
    have gap : d*((n:ℝ)+1) ≤ ‖p‖ := (mul_le_mul_of_nonneg_left hk hd.le).trans (scaled_spacing_le hd hδ k)
    have ep : exp (-(2*r*‖p‖)) ≤ q^(n+1) := by
      rw [show q^(n+1)=exp (((n+1:ℕ):ℝ)*(-t)) from (exp_nat_mul (-t) (n+1)).symm]
      apply exp_le_exp.mpr
      push_cast; dsimp [t]
      nlinarith only [mul_le_mul_of_nonneg_left gap (by positivity : 0≤2*r)]
    have amp : 1-cos ⟪p,z⟫ ≤ 2 := by linarith only [neg_one_le_cos ⟪p,z⟫]
    dsimp only [f,bound,endpointTerm]; rw [if_neg h]
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div₀ (by positivity)
      ((mul_le_mul ep amp (sub_nonneg.mpr (cos_le_one _)) (by positivity)).trans_eq (mul_comm _ _))
      (by positivity) (pow_le_pow_left₀ (by positivity) gap 3)
  have shell := ordered_torus_radial_shell_bound f hzero bound hrad
  have cost (n : ℕ) : ENNReal.ofReal (26*((n:ℝ)+1)^2)*bound n = ENNReal.ofReal ((52/d^3)*F n) := by
    dsimp only [bound]
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [F]; field_simp; ring
  have B : ∑' k, f k ≤ ENNReal.ofReal ((52/d^3)*(-log (1-q))) := by
    apply shell.trans_eq
    simp_rw [cost]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity : (0:ℝ)≤52/d^3) (hF n))
      (sumF.summable.mul_left _),tsum_mul_left,sumF.tsum_eq]
  exact (real_summable_of_envelope (f := endpointTerm δ r z)
    (endpoint_nonneg δ r z)
    (mul_nonneg (by positivity) hpos) B).2

theorem log_gap_bound {d r : ℝ} (hd : 0<d) (hr : 0<r) (hr' : r≤1) :
    -log (1-exp (-(2*r*d))) ≤ (2*d+|log (2*d)|+1)*(1+|log r|) := by
  let t := 2*r*d
  have ht : 0<t := by dsimp [t]; positivity
  have lo : t/exp t ≤ 1-exp (-t) := by
    rw [exp_neg,div_le_iff₀ (exp_pos _),sub_mul,one_mul,inv_mul_cancel₀ (exp_pos _).ne']
    linarith only [add_one_le_exp t]
  have hlog := Real.log_le_log (div_pos ht (exp_pos _)) lo
  rw [log_div ht.ne' (exp_pos _).ne',log_exp,show log t = log (2*d)+log r by rw [show t=(2*d)*r by dsimp [t]; ring,log_mul (by positivity : (2:ℝ)*d≠0) hr.ne']] at hlog
  change -log (1-exp (-t)) ≤ _
  have hterm : t ≤ 2*d := by dsimp [t]; nlinarith only [mul_le_mul_of_nonneg_right hr' hd.le]
  change log (2*d)+log r-t ≤ log (1-exp (-t)) at hlog
  nlinarith only [hlog,hterm,neg_abs_le (log (2*d)),neg_abs_le (log r),
    mul_nonneg (add_nonneg (show 0≤2*d by positivity) (abs_nonneg (log (2*d)))) (abs_nonneg (log r))]

/-- The equality with the projected variance and the shell sum give the
uniform O(1+|log r|) error on every lifted chord, including zero. -/
theorem projection_log_error {δ : Fin 3 → ℝ} {d V : ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i) (hV : 0<V) :
    ∃ C : ℝ, 0≤C ∧ ∀ r : ℝ, 0<r → r≤1 → ∀ z : Spatial,
      |variance δ V r z-scalarVariance δ V r z| ≤ C*(1+|log r|) := by
  refine ⟨(52/d^3)*(2*d+|log (2*d)|+1)/V,by positivity,?_⟩
  intro r hr hr' z
  have id := (torus_projection_identity hd hδ hr hV z).2.2.2
  have nn := endpoint_nonneg δ r z
  rw [id,sub_add_cancel_left,abs_neg,abs_of_nonneg (div_nonneg (tsum_nonneg nn) hV.le)]
  apply (div_le_div_of_nonneg_right (endpoint_log_exact hd hδ hr z) hV.le).trans
  calc _ ≤ (52/d^3)*((2*d+|log (2*d)|+1)*(1+|log r|))/V := by
          gcongr; exact log_gap_bound hd hr hr'
    _ = _ := by ring

end UV.NeutralTipMaxwell
