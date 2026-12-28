import UV.ZeroKuboVacParseval
import UV.ZeroKuboVacWeighted

/-! Spatial synthesis with both signed modes and a chosen real quadrature. Orthogonality is applied to the complex sum before taking the measured real component. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


def part (r : Bool) : ℂ →L[ℝ] ℝ := if r then Complex.reCLM else Complex.imCLM

theorem part_le (r : Bool) (z : ℂ) : |part r z| ≤ ‖z‖ := by
  cases r
  · exact Complex.abs_im_le_norm z
  exact Complex.abs_re_le_norm z

variable {R : ℝ} {I : Type} [Fintype I] (k : I → Mode)
    (r : Bool) (b : I → ℂ) (f : I → ℝ → ℝ)

def coeff (b : I → ℂ) (f : I → ℝ → ℝ) (t : ℝ) (i : I) := b i*(f i t:ℂ)
def synth (R : ℝ) (k : I → Mode) (r : Bool) (b : I → ℂ) (f : I → ℝ → ℝ)
    (z : TwoBandPoint) :=
  unitMass R * part r (fourierSum R k (coeff b f z.1) z.2)

theorem synth_sum (R : ℝ) (z : TwoBandPoint) :
    synth R k r b f z =
      unitMass R * ∑ i,f i z.1 * part r (harmonic R (k i) z.2*b i) := by
  simp only [synth,fourierSum,map_sum,coeff,←mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm,←Complex.real_smul,map_smul,smul_eq_mul]

def density (R : ℝ) (k : I → Mode) (b : I → ℂ) (f : I → ℝ → ℝ) (z : TwoBandPoint) :=
  unitMass R^2 * ‖fourierSum R k (coeff b f z.1) z.2‖^2

theorem below_density (R : ℝ) (z : TwoBandPoint) :
    ‖synth R k r b f z ^2‖ ≤ density R k b f z := by
  rw [Real.norm_of_nonneg (sq_nonneg _),synth,mul_pow,density]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (part_le ..) _

variable (hr : 0<R) (hk : Function.Injective k)
include hr hk
theorem integrated_density (t : ℝ) :
    (∫ x,density R k b f (t,x) ∂box R)=∑ i,‖b i‖^2*f i t^2 := by
  simp only [density,integral_const_mul,parseval hr k hk,←mul_assoc,normalize hr,one_mul,
    coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

omit hr hk in
theorem continuous_fourier (R : ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun z : TwoBandPoint => fourierSum R k (coeff b f z.1) z.2) := by
  unfold fourierSum coeff
  have hp (i) := harmonic_cont R (k i)
  fun_prop

theorem synth_budget (hf : ∀ i,Continuous (f i)) {B : I → ℝ}
    (hb : ∀ i,Budget volume (f i) (B i)) :
    Budget (full R) (synth R k r b f) (∑ i,‖b i‖^2*B i) := by
  have hc := continuous_fourier k b f R hf
  have hd : Continuous (density R k b f) := continuous_const.mul (hc.norm.pow 2)
  have hp (i) : Integrable (fun t => ‖b i‖^2*f i t^2) :=
    (hb i).1.const_mul _
  have hi : Integrable (density R k b f) (full R) := by
    apply (integrable_prod_iff hd.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun t => box_int R
      (hd.comp (continuous_const.prodMk continuous_id)),?_⟩
    have hn (z) : ‖density R k b f z‖=density R k b f z :=
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    simp_rw [hn,integrated_density k b f hr hk]
    exact integrable_finset_sum _ fun i _ => hp i
  have hh : Continuous (synth R k r b f) :=
    continuous_const.mul ((part r).continuous.comp hc)
  have hl := hi.mono' (hh.pow 2).aestronglyMeasurable
    (ae_of_all _ (below_density k r b f R))
  refine ⟨hl, (integral_mono hl hi (fun z => (le_abs_self _).trans
    (below_density k r b f R z))).trans ?_⟩
  rw [full,integral_prod _ hi]
  simp_rw [integrated_density k b f hr hk]
  rw [integral_finset_sum _ fun i _ => hp i]
  exact Finset.sum_le_sum fun i _ => by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb i).2 (sq_nonneg _)

end UV.SlabPhoton.Vacuum
