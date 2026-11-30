import UV.WilsonChargePhysicalSection
import UV.WilsonChargeDetBound
import UV.WilsonSoftDeterminant

/-! Measurability of the Fourier sections in the common sampled geometry
and photon field, using the actual charged characters and unit phases. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset MeasureTheory UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexConjugate
private abbrev M := normalizedTorusVolume

/-- Fourier coefficient of a measured link followed by its signed translation. -/
def sampleHop (k l : TorusMode) (j : Fin 4) (a : ℝ) (F : Torus→ℂ) :=
  Complex.exp ((((l j:ℝ)*a:ℝ):ℂ)*Complex.I) *
    ∫ x,conj (torusCharacter (k-l) x)*F x ∂M

def sampleSection {ι : Type*} (mode : ι→TorusMode) (m w : ℝ) (h : Fin 4→ℝ)
    (F : Fin 4→Bool→Torus→ℂ) : Matrix (Fin 4×ι) (Fin 4×ι) ℂ := fun i k =>
  (wilsonPrincipal m w (mode i.2):ℂ)⁻¹ * ∑ j,
    (sampleHop (mode i.2) (mode k.2) j (h j) (F j true)*wilsonVisitSpin j 1 (h j) w i.1 k.1 +
     sampleHop (mode i.2) (mode k.2) j (-(h j)) (F j false)*wilsonVisitSpin j (-1) (h j) w i.1 k.1)

def sampleWeight (s : Finset TorusMode) (m w g : ℝ) (h : Fin 4→ℝ) (F : Fin 4→Bool→Torus→ℂ) :=
  Complex.exp ((g:ℂ)*wilsonFirstWeight m w h F)*
    regularizedDet ((g:ℂ) • sampleSection (fun k : s => k.val) m w h F)

theorem sample_section_at_order {ι : Type*} (mode : ι→TorusMode) (m w : ℝ) (h : Fin 4→ℝ)
    {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
    (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 M) (q : ℕ) (e : ℝ) :
    sampleSection mode m w h (fun j b x => phaseMark q e (X j b x)) =
      sectionMark mode m w h meas mom q e := by
  have hh (k l : TorusMode) (j b) (a : ℝ) :
      sampleHop k l j a (fun x => phaseMark q e (X j b x)) =
        hopElement k l j a (phaseLp (meas j b) (mom j b) q e) := by
    have hcoef := wilson_basis_coefficient (phaseLp (meas j b) (mom j b) q e) (k-l)
    rw [wilsonFourierBasis.repr_apply_apply,wilson_basis_mode] at hcoef
    rw [sampleHop,hopElement,hcoef]
    congr 1
    apply integral_congr_ae
    filter_upwards [show (⇑(phaseLp (meas j b) (mom j b) q e):Torus→ℂ) =ᵐ[M]
      fun x => phaseMark q e (X j b x) from MemLp.coeFn_toLp _] with x hx
    rw [hx]
  ext1 i k
  simp only [sampleSection,sectionMark,markedSection,hh]

theorem sample_section_mark {ι : Type*} (mode : ι→TorusMode) (m w : ℝ) (h : Fin 4→ℝ)
    {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
    (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 M) (e : ℝ) :
    sampleSection mode m w h (fun j b x => phaseMark 0 e (X j b x)) =
      sectionMark mode m w h meas mom 0 e :=
  sample_section_at_order mode m w h meas mom 0 e

open scoped Matrix.Norms.L2Operator in
/-- In finite dimensions the subtracted determinant is precisely the
ordinary determinant of the exponentially corrected operator. -/
theorem corrected_section_det {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    regularizedDet A = ((1+A)*NormedSpace.exp ℂ (-A)).det := by
  rw [det_mul,UV.WilsonSoft.determinant_exponential,trace_neg,regularizedDet]

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem hop_parameter (k l : TorusMode) (j : Fin 4) {a : Ω→ℝ} (ha : Measurable a)
    {F : Ω→Torus→ℂ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun y => sampleHop k l j (a y) (F y)) := by
  unfold sampleHop
  apply Measurable.mul (by fun_prop)
  exact (((Complex.continuous_conj.measurable.comp
    ((torusCharacter (k-l)).continuous.measurable.comp measurable_snd)).mul hF).stronglyMeasurable.integral_prod_right' (ν:=M)).measurable

private theorem spin_parameter (j i k : Fin 4) (σ w : ℝ) {h : Ω→ℝ} (hh : Measurable h) :
    Measurable (fun y => wilsonVisitSpin j σ (h y) w i k) := by
  simp only [wilsonVisitSpin,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

theorem sample_section_measurable {ι : Type*} (mode : ι→TorusMode) (m w : ℝ) {h : Ω→Fin 4→ℝ}
    (hh : ∀ j,Measurable (fun y => h y j)) {F : Ω→Fin 4→Bool→Torus→ℂ}
    (hF : ∀ j b,Measurable (fun p : Ω×Torus => F p.1 j b p.2))
    (i k : Fin 4×ι) : Measurable (fun y => sampleSection mode m w (h y) (F y) i k) := by
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro j _
  exact ((hop_parameter (F:=fun y => F y j true) _ _ j (hh j) (hF j true)).mul (spin_parameter j _ _ 1 w (hh j))).add
    ((hop_parameter (F:=fun y => F y j false) _ _ j (hh j).neg (hF j false)).mul (spin_parameter j _ _ (-1) w (hh j)))

theorem sample_weight_measurable (s : Finset TorusMode) (m w g : ℝ) {h : Ω→Fin 4→ℝ}
    (hh : ∀ j,Measurable (fun y => h y j)) {F : Ω→Fin 4→Bool→Torus→ℂ}
    (hF : ∀ j b,Measurable (fun p : Ω×Torus => F p.1 j b p.2)) :
    Measurable (fun y => sampleWeight s m w g (h y) (F y)) := by
  let A := fun y => (g:ℂ) • sampleSection (fun k : s => k.val) m w (h y) (F y)
  have entries (i k : Fin 4×s) : Measurable (fun y => A y i k) :=
    (sample_section_measurable _ m w hh hF i k).const_mul _
  have hDet : Measurable (fun y => (1+A y).det) := by
    simp only [det_apply]
    apply Finset.measurable_sum
    intro σ _
    apply Measurable.const_smul
    exact Finset.measurable_prod _ fun i _ => measurable_const.add (entries _ _)
  have tr : Measurable (fun y => (A y).trace) := Finset.measurable_sum _ fun i _ => entries i i
  have first : Measurable (fun y => wilsonFirstWeight m w (h y) (F y)) := by
    apply Finset.measurable_sum
    intro j _
    apply Measurable.mul (Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul (wilson_displaced_measurable.comp (hh j))).div_const _))
    exact ((hF j true).stronglyMeasurable.integral_prod_right' (ν:=M)).measurable.add
      ((hF j false).stronglyMeasurable.integral_prod_right' (ν:=M)).measurable
  exact (Complex.continuous_exp.measurable.comp (first.const_mul _)).mul
    (hDet.mul (Complex.continuous_exp.measurable.comp tr.neg))

end UV.WilsonCharge
