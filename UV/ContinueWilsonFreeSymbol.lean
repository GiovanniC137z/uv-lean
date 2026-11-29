import UV.ContinueWilsonReferenceKernel
import UV.ContinueWilsonSpinNorm

/-! Zero-photon Wilson operator at physical visit coefficient g=1 on the
locked four-torus. The signed translations generate the sine Dirac
term and the cosine Wilson term. -/

noncomputable section
open Real Finset
open scoped Matrix Matrix.Norms.L2Operator
open UV.ExtendCurvaturePotential (Torus torusCharacter)
open UV.FurtherCurvatureShell (TorusMode)
namespace UV

def wilsonPrincipal (m w : ℝ) (k : TorusMode) : ℝ := (m+4*w)*(1+∑ j,(k j:ℝ)^2)^2

def wilsonSineMomentum (k : TorusMode) (h : Fin 4 → ℝ) : DiracMomentum :=
  WithLp.toLp 2 fun j => sin ((k j:ℝ)*h j)/h j

def wilsonCosineMass (m w : ℝ) (k : TorusMode) (h : Fin 4 → ℝ) : ℝ :=
  wilsonPrincipal m w k - w * ∑ j, cos ((k j:ℝ)*h j)

def wilsonFreeHop (w : ℝ) (k : TorusMode) (h : Fin 4 → ℝ) : DiracMatrix :=
  ∑ j, (Complex.I • (((sin ((k j:ℝ)*h j)/h j:ℝ):ℂ) • euclideanGamma j) -
    ((w*cos ((k j:ℝ)*h j):ℝ):ℂ) • 1)

theorem wilson_two_hop_characters (j : Fin 4) (t h w : ℝ) :
    Complex.exp ((t:ℂ)*Complex.I) • wilsonVisitSpin j 1 h w +
      Complex.exp ((-(t:ℂ))*Complex.I) • wilsonVisitSpin j (-1) h w =
    Complex.I • (((sin t/h:ℝ):ℂ) • euclideanGamma j) - ((w*cos t:ℝ):ℂ) • 1 := by
  let a := Complex.exp ((t:ℂ)*Complex.I)
  let b := Complex.exp ((-(t:ℂ))*Complex.I)
  have hc : a*((1/(2*h):ℝ):ℂ) + b*((-1/(2*h):ℝ):ℂ) = Complex.I*((sin t/h:ℝ):ℂ) := by
    dsimp [a,b]
    simp only [Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_div,Complex.ofReal_neg,
      Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat,←Complex.ofReal_sin]
    field_simp
    ring
  have hs : a*((w/2:ℝ):ℂ)+b*((w/2:ℝ):ℂ) = ((w*cos t:ℝ):ℂ) := by
    dsimp [a,b]
    simp only [Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_div,Complex.ofReal_ofNat,
      Complex.ofReal_mul,Complex.ofReal_cos]
    ring
  change a • _ + b • _ = _
  simp only [wilsonVisitSpin,smul_sub,smul_smul]
  rw [←hc,←hs,add_smul,add_smul]
  abel

/-- The unsubtracted operator on a literal Fourier wave before integrating
the torus coordinate. Both translated waves have the original oriented sign. -/
theorem wilson_hops_on_mode (w : ℝ) (k : TorusMode) (h : Fin 4 → ℝ) (x : Torus) :
    (∑ j, (torusCharacter k (x+wilsonAxisDisplacement j (h j)) • wilsonVisitSpin j 1 (h j) w +
      torusCharacter k (x+wilsonAxisDisplacement j (-(h j))) • wilsonVisitSpin j (-1) (h j) w)) =
    torusCharacter k x • wilsonFreeHop w k h := by
  unfold wilsonFreeHop
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  simp only [wilson_torus_character_shift,Complex.ofReal_mul,mul_neg,Complex.ofReal_neg,←smul_smul,←smul_add]
  apply congrArg
  simpa only [Complex.ofReal_mul,←smul_smul] using wilson_two_hop_characters j ((k j:ℝ)*h j) (h j) w

theorem wilson_free_dirac_form (m w : ℝ) (k : TorusMode) (h : Fin 4 → ℝ) :
    (wilsonPrincipal m w k:ℂ) • (1:DiracMatrix) + wilsonFreeHop w k h =
      freeDiracSymbol (wilsonCosineMass m w k h) (wilsonSineMomentum k h) := by
  simp only [wilsonFreeHop,Finset.sum_sub_distrib,←Finset.smul_sum,←Finset.sum_smul,freeDiracSymbol,
    diracSlash,wilsonSineMomentum,PiLp.toLp_apply,wilsonCosineMass,Complex.ofReal_sub,Complex.ofReal_mul,
    ←Finset.mul_sum,Complex.ofReal_sum,sub_smul,Complex.ofReal_div]
  abel

theorem wilson_cosine_mass_gap (m : ℝ) {w : ℝ} (hw : 0≤w) (k : TorusMode) (h : Fin 4 → ℝ) :
    m*(1+∑ j,(k j:ℝ)^2)^2 ≤ wilsonCosineMass m w k h := by
  have hs : (∑ j,cos ((k j:ℝ)*h j)) ≤ 4 := by
    apply le_trans (sum_le_sum (fun j _ => cos_le_one ((k j:ℝ)*h j)))
    simp
  have he : 0 ≤ ∑ j,(k j:ℝ)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hp : 1 ≤ (1+∑ j,(k j:ℝ)^2)^2 := by nlinarith [sq_nonneg (∑ j,(k j:ℝ)^2)]
  dsimp only [wilsonCosineMass,wilsonPrincipal]
  nlinarith [mul_le_mul_of_nonneg_left hs hw,mul_le_mul_of_nonneg_left hp hw]

theorem wilson_free_exact_inverse {m w : ℝ} (hm : 0<m) (hw : 0≤w) (k : TorusMode) (h : Fin 4 → ℝ) :
    ((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+wilsonFreeHop w k h)⁻¹ =
      freeDiracPropagator (wilsonCosineMass m w k h) (wilsonSineMomentum k h) := by
  rw [wilson_free_dirac_form]
  apply Matrix.inv_eq_right_inv
  apply freeDiracSymbol_mul_propagator
  exact (mul_pos hm (sq_pos_of_pos (by positivity))).trans_le (wilson_cosine_mass_gap m hw k h)

end UV
