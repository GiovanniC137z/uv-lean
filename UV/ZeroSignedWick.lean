import UV.ZeroWickWords
import UV.ZeroFrequencyPair

/-! Signed Fourier covariance and the full labelled pairing law
of the complex Maxwell coefficients on the original product measure. -/

noncomputable section
open MeasureTheory UV.NextCurvatureLaw UV.MarkedRoot.OrderedAction UV.SectorPlane
open UV.ResumeCurvatureSmooth
namespace UV.HeatLinkMaxwell

open private raw_different from UV.HeatLinkMaxwellCovariance
open private transverse_neg from UV.MarkedFourierWick

set_option maxHeartbeats 1500000

def rawWeightC (k : MeanZeroMode) (u : UnitVector OSFourSpace) (j : Fin 4) :=
  ((Real.sqrt 2 * compressedMaxwellWeight (fun _ => 1) (phaseVector k) u j:ℝ):ℂ)

theorem raw_coordinates (k : MeanZeroMode) (u : UnitVector OSFourSpace) (X : Sample) :
    (rawCoefficient k u X:ℂ) = ∑ j, rawWeightC k u j * X (slot k j) := by
  simp only [rawWeightC,rawCoefficient,compressedGaussianPhoton,Complex.ofReal_sum,
    Complex.ofReal_mul]

def tensor (k : MeanZeroMode) (u v : UnitVector OSFourSpace) : ℂ :=
  (wilsonTransverseEntry u v (phaseVector k) / ‖phaseVector k‖^2:ℝ)

theorem reflected_tensor (k : MeanZeroMode) (u v : UnitVector OSFourSpace) :
    tensor (reflectMode k) u v = tensor k u v := by
  rw [tensor,tensor,reflect_point,transverse_neg,norm_neg]

theorem raw_complex_pair (k l : MeanZeroMode) (u v : UnitVector OSFourSpace) :
    Integrable (fun X => (rawCoefficient k u X:ℂ) * (rawCoefficient l v X:ℂ))
      (commonGaussian 4) ∧
    (∫ X, (rawCoefficient k u X:ℂ) * (rawCoefficient l v X:ℂ) ∂commonGaussian 4) =
      if k=l then tensor k u v else 0 := by
  constructor
  · let r := fun b : Bool => if b then k else l
    let w := fun b : Bool => if b then u else v
    have hw := (linear_word (fun b => slot (r b)) (fun b => rawWeightC (r b) (w b))
      [true,false]).1
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,r,w,
      Bool.false_eq_true,if_false,if_true] at hw
    simp only [raw_coordinates]
    exact hw
  · simp_rw [← Complex.ofReal_mul]
    rw [integral_complex_ofReal]
    by_cases h : k=l
    · subst l
      rw [if_pos rfl,raw_covariance]
      simp [tensor,WilsonPhotonPolarizations.maxwell,wilsonPhotonDensity,div_eq_mul_inv]
    · rw [if_neg h,raw_different h,Complex.ofReal_zero]

theorem signal_pair (k l : MeanZeroMode) (u v : UnitVector OSFourSpace) :
    (∫ X, signal k u X * signal l v X ∂commonGaussian 4) =
      if reflectMode k=l then tensor k u v else 0 := by
  let r := fun j z => fun X => (rawCoefficient j u X:ℂ)*(rawCoefficient z v X:ℂ)
  let a := quadrature k true
  let b := quadrature (reflectMode k) false
  let c := quadrature l true
  let d := quadrature (reflectMode l) false
  have he (X) : signal k u X * signal l v X =
      a*c*r k l X + a*d*r k (reflectMode l) X +
      (b*c*r (reflectMode k) l X + b*d*r (reflectMode k) (reflectMode l) X) := by
    unfold a b c d r signal
    ring
  have hi (p : ℂ) (j z) : Integrable (fun X => p * r j z X) (commonGaussian 4) :=
    (raw_complex_pair j z u v).1.const_mul p
  simp_rw [he]
  have h1 : Integrable (fun X => a*c*r k l X + a*d*r k (reflectMode l) X) (commonGaussian 4) :=
    (hi (a*c) k l).add (hi (a*d) k (reflectMode l))
  have h2 : Integrable (fun X => b*c*r (reflectMode k) l X +
      b*d*r (reflectMode k) (reflectMode l) X) (commonGaussian 4) :=
    (hi (b*c) (reflectMode k) l).add (hi (b*d) (reflectMode k) (reflectMode l))
  rw [integral_add h1 h2,integral_add (hi (a*c) k l) (hi (a*d) k (reflectMode l)),
    integral_add (hi (b*c) (reflectMode k) l) (hi (b*d) (reflectMode k) (reflectMode l))]
  have hr : k = reflectMode l ↔ reflectMode k = l := by
    rw [← reflect_inj (k:=k) (l:=reflectMode l),reflect_twice]
  simp only [integral_const_mul,r,fun j z => (raw_complex_pair j z u v).2,reflect_inj,hr,
    reflected_tensor,a,b,c,d]
  by_cases h : reflectMode k = l
  · subst l
    simp only [reflect_twice,if_true,if_neg (reflect_distinct k).symm,mul_zero,
      zero_add,add_zero,quadrature_norm]
    rw [mul_comm (quadrature (reflectMode k) false),quadrature_norm]
    ring
  · simp only [if_neg h,mul_zero,add_zero,zero_add]
    by_cases heq : k=l
    · subst l
      simp only [if_true]
      linear_combination tensor k u v * (quadrature_cancel k).1
    · simp [heq]

variable {I : Type} [Fintype I] (p : I → MeanZeroMode) (u : I → UnitVector OSFourSpace)

theorem signal_law : WickLaw (fun i => signal (p i) (u i))
    (fun i j => if reflectMode (p i)=p j then tensor (p i) (u i) (u j) else 0) := by
  intro l
  let r := fun i (b : Bool) => if b then p i else reflectMode (p i)
  let t := fun i (v : Bool × Fin 4) => slot (r i v.1) v.2
  let w := fun i (v : Bool × Fin 4) =>
    quadrature (r i v.1) v.1 * rawWeightC (r i v.1) (u i) v.2
  have he (i) (X : Sample) : (∑ j, w i j * (X (t i j):ℂ)) = signal (p i) (u i) X := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,w,t,r,if_true,Bool.false_eq_true,
      if_false,signal,raw_coordinates,Finset.mul_sum,mul_assoc]
  have hw := linear_word t w l
  simp only [he,signal_pair] at hw
  exact hw

end UV.HeatLinkMaxwell