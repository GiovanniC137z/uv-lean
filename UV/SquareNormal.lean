import UV.SquareStatistics
import UV.ContinueMarkedPhotonGaussian

/-! Characteristic function of four independent standard four-vectors. A common physical step scale is applied only after constructing the normal bridge. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.ClosedSquare
open UV.MarkedPhoton MvPolynomial



open ProbabilityTheory
def osc (r : ℝ) := Complex.exp ((r:ℂ) * Complex.I)
theorem osc_add (r s : ℝ) : osc (r+s)=osc r * osc s := by
  simp [osc,add_mul,Complex.exp_add]

theorem each_coordinate (k : ℝ) : (∫ x,osc (k*x) ∂sourceGaussian 1)=(exp (-(k^2)/2):ℂ) := by
  have he : charFun (sourceGaussian 1) k=(exp (-(k^2)/2):ℂ) := by
    rw [sourceGaussian,charFun_map_mul,
      UV.ContinueCurvatureGaussian.sourceGaussianBase_eq_gaussianReal,
      charFun_gaussianReal,Complex.ofReal_exp]
    congr 1
    have hs : ((Real.sqrt (2*1:ℝ):ℝ):ℂ)^2 = ((2*1:ℝ):ℂ) := by
      rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    push_cast at *
    rw [mul_pow,hs]
    norm_num
    ring
  rw [←he,charFun_apply]
  simp [osc,RCLike.inner_apply]

theorem standard_char (a : V) :
    (∫ x,osc (dot a x) ∂standard)=(exp (-(radius a)/2):ℂ) := by
  unfold standard coordinateLaw dot osc
  simp_rw [Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  exact Eq.trans (integral_fintype_prod_eq_prod (μ:=fun _ => sourceGaussian 1) (fun i => fun x => osc (a i*x))) (by
    simp_rw [each_coordinate]
    rw [←Complex.ofReal_prod,←exp_sum,←Finset.sum_div,Finset.sum_neg_distrib]
    simp [radius,dot,sq])

abbrev Quad := ((V × V) × V) × V
def gauss (σ : ℝ) := standard.map (fun x : V => σ • x)
def four (σ : ℝ) := (((gauss σ).prod (gauss σ)).prod (gauss σ)).prod (gauss σ)
def iid := triple.prod standard
instance gaussian_scale (σ : ℝ) : IsProbabilityMeasure (gauss σ) :=
  Measure.isProbabilityMeasure_map (by fun_prop)
instance four_probability (σ : ℝ) : IsProbabilityMeasure (four σ) := by unfold four;infer_instance
instance iid_probability : IsProbabilityMeasure iid := by unfold iid;infer_instance

def pairing (k z : Quad) :=
  dot k.1.1.1 z.1.1.1+dot k.1.1.2 z.1.1.2+dot k.1.2 z.1.2+dot k.2 z.2
def total (k : Quad) := pairing k k

theorem scale_char (σ : ℝ) (a : V) :
    (∫ x,osc (dot a x) ∂gauss σ)=(exp (-(σ^2*radius a)/2):ℂ) := by
  rw [gauss,integral_map (by fun_prop) (show AEStronglyMeasurable (fun x => osc (dot a x)) _ from (show Continuous (fun x => osc (dot a x)) by unfold osc dot;fun_prop).aestronglyMeasurable)]
  have he (x : V) : dot a (σ • x) = dot (σ • a) x := by
    rw [dot_mul,dot_comm (σ • a),dot_mul,dot_comm]
  simp_rw [he]
  rw [standard_char,radius,dot_mul,dot_comm (σ • a),dot_mul,radius,sq,mul_assoc]

theorem four_char (σ : ℝ) (k : Quad) :
    (∫ z,osc (pairing k z) ∂four σ)=(exp (-(σ^2*total k)/2):ℂ) := by
  unfold four pairing
  simp_rw [osc_add]
  rw [integral_prod_mul
    (fun z : (V × V) × V => osc (dot k.1.1.1 z.1.1)*osc (dot k.1.1.2 z.1.2)*osc (dot k.1.2 z.2))
    (fun z => osc (dot k.2 z)),
    integral_prod_mul (fun z : V × V => osc (dot k.1.1.1 z.1)*osc (dot k.1.1.2 z.2))
    (fun z => osc (dot k.1.2 z)),
    integral_prod_mul (fun z => osc (dot k.1.1.1 z)) (fun z => osc (dot k.1.1.2 z))]
  simp_rw [scale_char,←Complex.ofReal_mul,←exp_add,total,pairing,radius]
  ring_nf

theorem iid_char (k : Quad) :
    (∫ z,osc (pairing k z) ∂iid)=(exp (-(total k)/2):ℂ) := by
  have he : four 1=iid := by simp [four,iid,gauss,triple,pairLaw]
  simpa only [he,one_pow,one_mul] using four_char 1 k

end UV.ClosedSquare
