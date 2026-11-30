import UV.WilsonWienerSummable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! A real smooth reciprocal-length extension shared by all spin slots
and charged momenta. Its angular variable is h, of period 2π. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Filter MeasureTheory Finset AddCircle UnitAddTorus Metric
open scoped Topology Matrix.Norms.L2Operator

theorem cosine_cut : ∃ X : ℝ → ℝ, ContDiff ℝ (⊤:ℕ∞) X ∧ (∀ t, |X t|<1) ∧
    ∀ h ∈ Icc (1:ℝ) 2, X (cos h)=cos h := by
  obtain ⟨h0,hbox,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (1:ℝ)≤2)) continuous_cos.abs.continuousOn
  let a := |cos h0|
  have h0p : 0<h0 := zero_lt_one.trans_le hbox.1
  have h0π : h0<π := hbox.2.trans_lt (by linarith [pi_gt_three])
  have small : a<1 := abs_lt.mpr ⟨by
    simpa only [cos_pi] using strictAntiOn_cos ⟨h0p.le,h0π.le⟩ ⟨pi_pos.le,le_rfl⟩ h0π,by
    simpa only [cos_zero] using strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩ ⟨h0p.le,h0π.le⟩ h0p⟩
  let b : ContDiffBump (0:ℝ) := ⟨(a+1)/2,(a+3)/4,by dsimp [a]; positivity,by linarith⟩
  let x := fun t : ℝ => b t*t
  have interior (t : ℝ) : |x t|<1 := by
    by_cases ht : |t|<b.rOut
    · have lt1 : b.rOut<1 := by dsimp [b]; linarith
      rw [show |x t|=b t*|t| by simp [x,abs_mul,abs_of_nonneg (b.nonneg (x:=t))]]
      exact (mul_le_of_le_one_left (abs_nonneg _) (b.le_one (x:=t))).trans_lt (ht.trans lt1)
    · have zero := b.zero_of_le_dist (x:=t) (by simpa only [Real.dist_eq,sub_zero] using le_of_not_gt ht)
      simp [x,zero]
  refine ⟨x, b.contDiff.mul contDiff_id, interior, fun h hh => ?_⟩
  have near : cos h∈closedBall 0 b.rIn := by
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    exact (hmax hh).trans (by change a≤(a+1)/2; linarith)
  simp only [x,b.one_of_mem_closedBall near,one_mul]

theorem reciprocal_cosine_extension : ∃ R : ℝ→ℝ,ContDiff ℝ (⊤:ℕ∞) R ∧
    ∀ h∈Icc (1:ℝ) 2,R (cos h)=h⁻¹ := by
  obtain ⟨x,sx,interior,box⟩ := cosine_cut
  refine ⟨fun t => (arccos (x t))⁻¹,?_,fun h hh => ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    obtain ⟨lo,hi⟩ := abs_lt.mp (interior t)
    exact ((contDiffAt_arccos lo.ne' hi.ne).comp t sx.contDiffAt).inv (arccos_pos.mpr hi).ne'
  · change (arccos (x (cos h)))⁻¹ = h⁻¹
    rw [box h hh,arccos_cos (zero_le_one.trans hh.1) (hh.2.trans (by linarith [pi_gt_three]))]

def modeWave (k : Frequency) (j : Fin 4) (x : LengthTorus) := fourier (k j) (x j)
def reciprocalOn (R : ℝ→ℝ) (x : UnitAddCircle) := R ((fourier 1 x).re)
def extensionMass (m w : ℝ) (k : Frequency) (x : LengthTorus) :=
  wilsonPrincipal m w k-w*∑ j,(modeWave k j x).re
def extensionMomentum (R : ℝ→ℝ) (k : Frequency) (x : LengthTorus) : DiracMomentum :=
  WithLp.toLp 2 fun j => (modeWave k j x).im*reciprocalOn R (x j)
def extensionHop (R : ℝ→ℝ) (w : ℝ) (k : Frequency) (x : LengthTorus) : DiracMatrix :=
  ∑ j,(Complex.I • ((((modeWave k j x).im*reciprocalOn R (x j):ℝ):ℂ) • euclideanGamma j)-
    ((w*(modeWave k j x).re:ℝ):ℂ) • 1)

theorem extension_mass_pos {m w : ℝ} (hm : 0<m) (hw : 0≤w) (k : Frequency) (x : LengthTorus) : 0<extensionMass m w k x := by
  have bd (j) : (modeWave k j x).re≤1 := (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  have hs : (∑ j,(modeWave k j x).re)≤4 := (sum_le_sum fun j _ => bd j).trans_eq (by simp)
  have hp : (1:ℝ)≤(1+∑ j,(k j:ℝ)^2)^2 := by nlinarith only [sum_nonneg (s:=univ) (fun j _ => sq_nonneg (k j:ℝ)),sq_nonneg (∑ j,(k j:ℝ)^2)]
  dsimp [extensionMass,wilsonPrincipal]
  nlinarith only [mul_le_mul_of_nonneg_left hs hw,mul_le_mul_of_nonneg_left hp (by positivity : 0≤m+4*w),hm]

theorem wave_real (n : ℤ) (t : ℝ) : fourier n (t:UnitAddCircle)=Complex.exp (((2*π*(n:ℝ)*t:ℝ):ℂ)*Complex.I) := by
  rw [fourier_coe_apply]
  push_cast; congr 1; ring

theorem wave_on_lengthPoint (n : ℤ) (h : Chart) (j : Fin 4) :
    fourier n (lengthPoint h j) = Complex.exp ((((n:ℝ)*h j:ℝ):ℂ)*Complex.I) := by
  rw [lengthPoint,wave_real,show 2*π*(n:ℝ)*(h j/(2*π))=(n:ℝ)*h j by field_simp]

theorem extension_on_box {R : ℝ→ℝ} (hr : ∀ h∈Icc (1:ℝ) 2,R (cos h)=h⁻¹)
    (w : ℝ) (k : Frequency) (h : Chart) (hh : ∀ j,h j∈Icc (1:ℝ) 2) :
    extensionHop R w k (lengthPoint h)=wilsonFreeHop w k h := by
  simp only [extensionHop,wilsonFreeHop,modeWave,reciprocalOn,wave_on_lengthPoint,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    Int.cast_one,one_mul,hr _ (hh _),div_eq_mul_inv]

theorem extension_inverse {m w : ℝ} (hm : 0<m) (hw : 0≤w) (R : ℝ→ℝ) (k : Frequency) (x : LengthTorus) :
    ((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+extensionHop R w k x)⁻¹ =
      freeDiracPropagator (extensionMass m w k x) (extensionMomentum R k x) := by
  have form : (wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+extensionHop R w k x=
      freeDiracSymbol (extensionMass m w k x) (extensionMomentum R k x) := by
    simp only [extensionHop,Finset.sum_sub_distrib,←Finset.smul_sum,←Finset.sum_smul,freeDiracSymbol,
      diracSlash,extensionMomentum,PiLp.toLp_apply,extensionMass,Complex.ofReal_sub,Complex.ofReal_mul,
      ←Finset.mul_sum,Complex.ofReal_sum,sub_smul]
    abel
  rw [form]; exact Matrix.inv_eq_right_inv (freeDiracSymbol_mul_propagator (extension_mass_pos hm hw k x) _)

end UV.WilsonWiener
