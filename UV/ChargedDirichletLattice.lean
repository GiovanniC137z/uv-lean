import UV.FurtherCurvatureLine
import UV.ContinueWilsonFreeDecay

/-! The Dirac line between two visited layers in the constrained
Maxwell parent, and the trace-norm majorant for each photon shift. -/

noncomputable section
open Real
open UV.FurtherCurvatureShell UV.FurtherCurvatureLine
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped Matrix.Norms.L2Operator
namespace UV.ChargedDirichlet

def modeVector (k : TorusMode) : DiracMomentum := WithLp.toLp 2 (fun i => (k i:ℝ))

theorem mode_length (k : TorusMode) : ‖modeVector k‖ = latticeFrequency k := by
  simp [modeVector,EuclideanSpace.norm_eq,latticeFrequency,Real.norm_eq_abs]

def lineWeight (m L : ℝ) (k : TorusMode) :=
  exp (-2*L*latticeFrequency k) / sqrt (m^2+(latticeFrequency k)^2)

theorem lineWeight_nonnegative (m L : ℝ) (k : TorusMode) : 0 ≤ lineWeight m L k := by
  unfold lineWeight; positivity

theorem visited_dirac_norm {m : ℝ} (hm : 0 < m) (L : ℝ) (k : TorusMode) :
    ‖(exp (-2*L*latticeFrequency k):ℂ) • freeDiracPropagator m (modeVector k)‖ = lineWeight m L k := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,wilson_free_propagator_norm hm,mode_length]
  unfold lineWeight
  rw [add_comm,div_eq_mul_inv]

/-- Full charged lattice, including the massive zero mode. The
short-depth power is three in the four-dimensional Euclidean metric. -/
theorem dirac_line_sum {m : ℝ} (hm : 0 < m) :
    ∃ C > 0, ∀ L > 0, Summable (lineWeight m L) ∧
      (∑' k, lineWeight m L k) ≤ C*(1+(L⁻¹)^3) := by
  obtain ⟨K,hK,H⟩ := full_weighted_line_bound (s:=1) zero_le_one
  refine ⟨m⁻¹+8*K,by positivity,?_⟩
  intro L hL
  obtain ⟨hs,ht⟩ := H hL
  let δ := fun k : TorusMode => if k=0 then m⁻¹ else 0
  have major := (hasSum_ite_eq (0:TorusMode) m⁻¹).add (hs.hasSum.mul_left 2)
  have bound (k : TorusMode) : lineWeight m L k ≤ δ k+2*weightedLine 1 L k := by
    by_cases hk : k=0
    · subst k
      simp [lineWeight,latticeFrequency,δ,Real.sqrt_sq hm.le,one_div]
    have hr : 0 < latticeFrequency k :=
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (latticeHeight_ne_zero hk))).trans_le (latticeHeight_le_latticeFrequency k)
    let r := latticeFrequency k
    let e := exp (-2*L*r)
    have he : e ≤ 1 := exp_le_one_iff.mpr (by dsimp [r]; nlinarith [mul_pos hL hr])
    have root : r ≤ sqrt (m^2+r^2) := (le_sqrt hr.le (by positivity)).mpr (by linarith [sq_nonneg m])
    simp only [δ,hk,if_false,zero_add,weightedLine,curvatureLine,curvatureCovariance,Real.rpow_one,lineWeight]
    change e / sqrt (m^2+r^2) ≤ 2*((1+r)*(e*(r^2*(1+e))⁻¹))
    calc
      _ ≤ e/r := div_le_div_of_nonneg_left (exp_pos _).le hr root
      _ ≤ _ := by
        have hcomp : r*(1+e) ≤ 2*(1+r) := by nlinarith [mul_le_mul_of_nonneg_left he hr.le]
        have hinv : 0 < r^2*(1+e) := by dsimp [r,e]; positivity
        rw [show 2*((1+r)*(e*(r^2*(1+e))⁻¹)) = e*(2*(1+r))/(r^2*(1+e)) by ring]
        apply (div_le_div_iff₀ hr hinv).mpr
        have hpos : 0 ≤ e*r := mul_nonneg (exp_pos _).le hr.le
        nlinarith [mul_nonneg hpos (sub_nonneg.mpr hcomp)]
  have hc := Summable.of_nonneg_of_le (lineWeight_nonnegative _ _) bound major.summable
  refine ⟨hc,(hc.tsum_le_tsum bound major.summable).trans (major.tsum_eq.le.trans ?_)⟩
  have h3 : (2:ℝ)+1 = ((3:ℕ):ℝ) := by norm_num
  rw [h3,Real.rpow_natCast] at ht
  have hh : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
  have power : (1+L⁻¹)^3 ≤ 4*(1+(L⁻¹)^3) := by nlinarith [mul_nonneg (sq_nonneg (L⁻¹-1)) (by linarith : 0≤L⁻¹+1)]
  nlinarith [mul_le_mul_of_nonneg_left power hK.le, mul_nonneg (inv_nonneg.mpr hm.le) (pow_nonneg hh 3)]

/-- For a photon transfer p, the two readouts give both exponential
decay in p and the same three inverse depth powers. -/
theorem shifted_line_sum {m : ℝ} (hm : 0 < m) :
    ∃ C > 0, ∀ L > 0, ∀ p : TorusMode,
      let a := fun k : TorusMode => exp (-L*(latticeFrequency k+latticeFrequency (k-p))) /
        sqrt (m^2+(latticeFrequency k)^2)
      Summable a ∧ (∑' k, a k) ≤ C*(1+(L⁻¹)^3)*exp (-L*latticeFrequency p/2) := by
  obtain ⟨K,hK,H⟩ := dirac_line_sum hm
  refine ⟨64*K,by positivity,?_⟩
  intro L hL p a
  obtain ⟨hs,ht⟩ := H (L/4) (by positivity)
  let e := exp (-L*latticeFrequency p/2)
  have he : 0 ≤ e := (exp_pos _).le
  have bound (k : TorusMode) : a k ≤ lineWeight m (L/4) k * e := by
    have diff : modeVector k - modeVector (k-p) = modeVector p := by
      ext i
      simp [modeVector]
    have triangle := norm_sub_le (modeVector k) (modeVector (k-p))
    rw [diff,mode_length,mode_length,mode_length] at triangle
    dsimp only [a,lineWeight,e]
    rw [div_mul_eq_mul_div,←exp_add]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    apply exp_le_exp.mpr
    have hkp : 0 ≤ latticeFrequency (k-p) := sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left triangle hL.le,mul_nonneg hL.le hkp]
  have hc := Summable.of_nonneg_of_le (fun k => by dsimp [a]; positivity) bound (hs.mul_right e)
  refine ⟨hc,(hc.tsum_le_tsum bound (hs.mul_right e)).trans ?_⟩
  rw [hs.tsum_mul_right]
  apply mul_le_mul_of_nonneg_right _ he
  apply ht.trans
  rw [inv_div]
  nlinarith [mul_nonneg hK.le (pow_nonneg (inv_nonneg.mpr hL.le) 3),
    show (4/L)^3 = 64*(L⁻¹)^3 by ring]

end UV.ChargedDirichlet
