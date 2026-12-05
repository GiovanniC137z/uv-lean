import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! The covariance test uses the complete joint law of the photon intensities
and its score. Singular intensity covariance matrices are allowed. -/
noncomputable section
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped InnerProduct InnerProductSpace
namespace UV.PhotonIntensities

section Gram
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The least-norm preimage of the orthogonal projection onto the range.
This is the action of the Moore–Penrose inverse, including on the kernel. -/
def pseudo (G : F →L[ℝ] F) (y : F) : F :=
  let projected := (LinearMap.range G).orthogonalProjection y
  let v := projected.property.choose
  v-(LinearMap.ker G).starProjection v

theorem pseudo_spec (G : F →L[ℝ] F) (y : F) :
    G (pseudo G y)=(LinearMap.range G).starProjection y ∧
      pseudo G y ∈ (LinearMap.ker G)ᗮ := by
  let u := (LinearMap.range G).orthogonalProjection y
  let v := u.property.choose
  have hv : G v=(u : F) := u.property.choose_spec
  have ker := ((LinearMap.ker G).orthogonalProjection v).property
  change G ((LinearMap.ker G).starProjection v)=0 at ker
  refine ⟨?_,(LinearMap.ker G).sub_starProjection_mem_orthogonal v⟩
  change G (v-(LinearMap.ker G).starProjection v)=_
  rw [map_sub,ker,sub_zero]
  exact hv

theorem pseudo_unique (G : F →L[ℝ] F) {y x : F}
    (hx : G x=(LinearMap.range G).starProjection y) (hn : x∈(LinearMap.ker G)ᗮ) :
    x=pseudo G y := by
  obtain ⟨h₁,h₂⟩ := pseudo_spec G y
  have d : x-pseudo G y ∈ LinearMap.ker G := by
    change G (x-pseudo G y)=0; rw [map_sub,hx,h₁,sub_self]
  have o := ((LinearMap.ker G)ᗮ).sub_mem hn h₂
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (((LinearMap.ker G).mem_orthogonal _).mp o _ d))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem gram_bounds (A : E →L[ℝ] F) (v : E) :
    let G := A.comp (A†)
    let d := A v
    d∈LinearMap.range G ∧ inner ℝ d (pseudo G d)≤‖v‖^2 ∧ ‖d‖^2≤‖G‖*‖v‖^2 := by
  intro G d
  let S := LinearMap.range (A†)
  haveI : FiniteDimensional ℝ S := LinearMap.finiteDimensional_range _
  have o := S.sub_starProjection_mem_orthogonal v
  change v-S.starProjection v∈(LinearMap.range (A†))ᗮ at o
  rw [orthogonal_range,adjoint_adjoint] at o
  change A (v-S.starProjection v)=0 at o
  rw [map_sub,sub_eq_zero] at o
  obtain ⟨u,hu⟩ := (S.orthogonalProjection v).property
  have mem : d∈LinearMap.range G := ⟨u,by change A ((A†) u)=A v; rw [hu]; exact o.symm⟩
  have sol : G (pseudo G d)=d :=
    (pseudo_spec G d).1.trans ((LinearMap.range G).starProjection_eq_self_iff.mpr mem)
  let z := (A†) (pseudo G d)
  have zz : inner ℝ z z=inner ℝ d (pseudo G d) := by
    rw [show inner ℝ z z=inner ℝ (A z) (pseudo G d) from adjoint_inner_right A z _]
    rw [show A z=d from sol]
  have vz : inner ℝ v z=inner ℝ d (pseudo G d) := adjoint_inner_right A v _
  have nn := sq_nonneg ‖v-z‖
  rw [norm_sub_sq_real,vz,←real_inner_self_eq_norm_sq z,zz] at nn
  have bound := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) 2
  have gnorm : ‖G‖=‖A‖*‖A‖ := by
    simpa [G] using norm_adjoint_comp_self (A†)
  refine ⟨mem,by linarith,?_⟩
  simpa only [d,gnorm,mul_pow,←pow_two] using bound
end Gram

section Law
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype ι] [DecidableEq ι]

def center {f : Ω→ℝ} (h : MemLp f 2 μ) : Lp ℝ 2 μ :=
  (h.sub (memLp_const (∫ x,f x ∂μ))).toLp (f - fun _ => ∫ y,f y ∂μ)

theorem centered_inner {f g : Ω→ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (center hf) (center hg)=covariance f g μ := by
  unfold center covariance
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hf.sub (memLp_const (∫ x,f x ∂μ))).coeFn_toLp,
    (hg.sub (memLp_const (∫ x,g x ∂μ))).coeFn_toLp] with x hx hy
  rw [hx,hy]
  exact mul_comm _ _

def analysisMap (Z : ι→Ω→ℝ) (hz : ∀ j,MemLp (Z j) 2 μ) :
    Lp ℝ 2 μ →L[ℝ] EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
    (pi fun j => innerSL ℝ (center (hz j)))

/-- Normalize a source with first weight variation −V before taking the
fixed-coordinate derivative. Only the two scalar derivatives occurring
in this quotient are required of the source. -/
theorem normalized_first_variation {Z V : Ω→ℝ} (hZ : MemLp Z 2 μ) (hV : MemLp V 2 μ)
    (numerator partition : ℝ→ℝ)
    (n₀ : numerator 0=∫ x,Z x ∂μ) (z₀ : partition 0=1)
    (n' : HasDerivAt numerator (-(∫ x,Z x*V x ∂μ)) 0)
    (z' : HasDerivAt partition (-(∫ x,V x ∂μ)) 0) :
    HasDerivAt (fun g => numerator g / partition g) (-covariance Z V μ) 0 := by
  have d := n'.div z' (by rw [z₀]; exact one_ne_zero)
  rw [n₀,z₀] at d
  convert d using 1
  rw [covariance_eq_sub hZ hV]
  change -((∫ x,Z x*V x ∂μ)-(_)*_)=_
  ring

theorem intensity_bound (Z : ι→Ω→ℝ) (V : Ω→ℝ) (hz : ∀ j,MemLp (Z j) 2 μ) (hv : MemLp V 2 μ) :
    let A := analysisMap Z hz
    let G := A.comp (A†)
    let d : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => -covariance (Z i) V μ)
    (∀ i j, (G (EuclideanSpace.single j 1)) i=covariance (Z i) (Z j) μ) ∧
      d∈LinearMap.range G ∧ inner ℝ d (pseudo G d)≤variance V μ ∧ ‖d‖^2≤‖G‖*variance V μ := by
  intro A G d
  have column (j : ι) : (A†) (EuclideanSpace.single j 1)=center (hz j) := by
    apply ext_inner_right ℝ
    intro f
    rw [adjoint_inner_left,EuclideanSpace.inner_single_left]
    simp only [map_one,one_mul]
    rfl
  have ident : A (-center hv)=d := by
    ext i
    change inner ℝ (center (hz i)) (-center hv)= -covariance _ _ _
    rw [inner_neg_right,centered_inner]
  have var : ‖center hv‖^2=variance V μ := by
    rw [←real_inner_self_eq_norm_sq,centered_inner,covariance_self hv.aemeasurable]
  refine ⟨fun i j => ?_,?_⟩
  · change (A ((A†) (EuclideanSpace.single j 1))) i=_
    rw [column]
    exact centered_inner (hz i) (hz j)
  · simpa only [ident,norm_neg,var] using gram_bounds A (-center hv)
end Law
end UV.PhotonIntensities
