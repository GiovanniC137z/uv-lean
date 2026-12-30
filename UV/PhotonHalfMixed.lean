import UV.PhotonHalfMass
import Mathlib.MeasureTheory.Function.L2Space

/-! A current is a time-indexed transverse Fourier density against any
positive control measure, including atomic measures. Complex polarizations
are viewed as real Hilbert vectors to retain the real inner product. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped RealInnerProductSpace
namespace UV.PhotonHalf

variable {E A B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}

def mark (T : A → ℝ) (X : K → A → E) (k : K) (a : A) :=
  exp (-‖k‖ * |T a|) • X k a

def record (f : K → ℝ) (μ : Measure A) (T : A → ℝ) (X : K → A → E) (k : K) :=
  (f k / √(2*‖k‖)) • ∫ a,mark T X k a ∂μ

def mixed (f : K → ℝ) (μ : Measure A) (ν : Measure B)
    (T : A → ℝ) (U : B → ℝ) (X : K → A → E) (Y : K → B → E) (k : K) :=
  f k^2/(2*‖k‖) * ∫ a, ∫ b,
    exp (-‖k‖ * |T a - U b|) * ⟪X k a,Y k b⟫ ∂ν ∂μ

theorem split (f : K → ℝ) {k : K} {T : A → ℝ} {U : B → ℝ} {X : K → A → E} {Y : K → B → E}
    (hx : Integrable (mark T X k) μ) (hy : Integrable (mark U Y k) ν)
    (ht : ∀ a b, |T a-U b|=|T a|+|U b|) :
    mixed f μ ν T U X Y k = ⟪record f μ T X k,record f ν U Y k⟫ := by
  have h (a b) :
      exp (-‖k‖ * |T a - U b|) * ⟪X k a,Y k b⟫ = ⟪mark T X k a,mark U Y k b⟫ := by
    rw [ht,mul_add,exp_add,mark,mark,real_inner_smul_left,real_inner_smul_right]
    ring
  simp only [mixed,h,integral_inner hy,record,real_inner_smul_left,real_inner_smul_right]
  rw [← mul_assoc,←sq,div_pow,Real.sq_sqrt (by positivity)]
  congr 1
  rw [real_inner_comm,←integral_inner hx]
  exact integral_congr_ae (ae_of_all _ fun a => real_inner_comm _ _)

def pair (f : K → ℝ) (μ : Measure A) (ν : Measure B)
    (T : A → ℝ) (U : B → ℝ) (X : K → A → E) (Y : K → B → E) :=
  ∫ k,mixed f μ ν T U X Y k / (2*π)^3

def influence (e v : ℝ) := exp (-e^2*v/2)

theorem ratio (e : ℝ) (f : K → ℝ) {T : A → ℝ} {U : B → ℝ}
    {X : K → A → E} {Y : K → B → E}
    (hx : ∀ᵐ k,Integrable (mark T X k) μ) (hy : ∀ᵐ k,Integrable (mark U Y k) ν)
    (ht : ∀ a, T a ≤ 0) (hu : ∀ b,0 ≤ U b) :
    let Vminus := pair f μ μ T T X X
    let Vplus := pair f ν ν U U Y Y
    let Vboth := Vminus+Vplus+pair f μ ν T U X Y+pair f ν μ U T Y X
    influence e Vboth / (influence e Vminus * influence e Vplus) =
      exp (-e^2 * ∫ k,⟪record f μ T X k, record f ν U Y k⟫ / (2*π)^3) := by
  intro vm vp vv
  let c := ∫ k,⟪record f μ T X k, record f ν U Y k⟫ / (2*π)^3
  have ht' (a b) : |T a-U b|=|T a|+|U b| := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((ht a).trans (hu b))),abs_of_nonpos (ht a),abs_of_nonneg (hu b)]
    ring
  have h1 : pair f μ ν T U X Y = c := by
    apply integral_congr_ae
    filter_upwards [hx,hy] with k hk hk'
    rw [split f hk hk' ht']
  have h2 : pair f ν μ U T Y X = c := by
    apply integral_congr_ae
    filter_upwards [hx,hy] with k hk hk'
    rw [split f hk' hk (fun b a => by rw [abs_sub_comm,ht',add_comm]),real_inner_comm]
  change influence e vv / (influence e vm * influence e vp) = exp (-e^2 * c)
  unfold vv influence
  rw [h1,h2,←exp_add,←exp_sub]
  congr 1
  ring

end UV.PhotonHalf
