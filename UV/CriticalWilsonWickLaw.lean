import UV.CriticalWilsonWickRaw

/-! Pair all external and internal Maxwell legs on one measure. The only nonzero contractions join opposite physical momenta, with no cutoff on the choice of external Fourier modes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
variable (D:ChordFrame)

theorem leg_pair (k l : MeanZeroMode) (u v : UnitVector OSFourSpace) :
    (∫ X, leg D k u X * leg D l v X ∂commonGaussian 4) =
      if reflectMode k=l then matrixCov D k u v else 0 := by
  let r := fun j z => fun X => (FlatPhoton.raw D j u X:ℂ)*(FlatPhoton.raw D z v X:ℂ)
  let a := quadrature k true
  let b := quadrature (reflectMode k) false
  let c := quadrature l true
  let d := quadrature (reflectMode l) false
  have he (X) : leg D k u X * leg D l v X =
      a*c*r k l X + a*d*r k (reflectMode l) X +
      (b*c*r (reflectMode k) l X + b*d*r (reflectMode k) (reflectMode l) X) := by
    unfold a b c d r leg
    ring
  have hi (p : ℂ) (j z) : Integrable (fun X => p * r j z X) (commonGaussian 4) :=
    (complex_cov D j z u v).1.const_mul p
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
  simp only [integral_const_mul,r,fun j z => (complex_cov D j z u v).2,reflect_inj,hr,
    tensor_neg,a,b,c,d]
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
      linear_combination matrixCov D k u v * (quadrature_cancel k).1
    · simp [heq]

variable {I : Type} [Fintype I] (p : I → MeanZeroMode) (u : I → UnitVector OSFourSpace)

theorem leg_law : WickLaw (fun i => leg D (p i) (u i))
    (fun i j => if reflectMode (p i)=p j then matrixCov D (p i) (u i) (u j) else 0) := by
  intro l
  let r := fun i (b : Bool) => if b then p i else reflectMode (p i)
  let t := fun i (v : Bool × Fin 4) => slot (r i v.1) v.2
  let w := fun i (v : Bool × Fin 4) =>
    quadrature (r i v.1) v.1 * slotWeight D (r i v.1) (u i) v.2
  have he (i) (X : Sample) : (∑ j, w i j * (X (t i j):ℂ)) = leg D (p i) (u i) X := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,w,t,r,if_true,Bool.false_eq_true,
      if_false,leg,leg_slots,Finset.mul_sum,mul_assoc]
  have hw := linear_word t w l
  simp only [he,leg_pair] at hw
  exact hw

abbrev PhotonLeg := MeanZeroMode × UnitVector V
def photon (i:PhotonLeg) := leg D i.1 i.2
def covariance (i j:PhotonLeg) :=
  if D.mom i.1 = -D.mom j.1 then matrixCov D i.1 i.2 j.2 else 0

theorem photon_law:WickLaw (photon D) (covariance D):=by
  apply wick_infinite
  intro n u
  have e (i j:Fin n):D.mom (u i).1 = -D.mom (u j).1 ↔ reflectMode (u i).1=(u j).1:=by
    rw [←neg_eq_iff_eq_neg,←mom_neg,D.mom_inj.eq_iff,Subtype.ext_iff]
  simp only [covariance,e]
  exact leg_law D (fun i=>(u i).1) (fun i=>(u i).2)


end UV.CriticalWilson
