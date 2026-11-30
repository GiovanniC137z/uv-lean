import UV.WilsonPhotonBoundaryWord

/-! Characteristic function of the joint boundary and visited field on
one fixed return. The two independent Gaussian copies are shared by
all external legs. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Set Finset Matrix Real
open scoped Topology ENNReal RealInnerProductSpace
variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem field_char {ν : Measure PhotonSample} {Z} (field : IsIntervalField ν Z)
    (v : ι→PhotonHilbert) (a : ι→ℝ) :
    (∫ z,Complex.exp (((∑ i,a i*z (v i):ℝ):ℂ)*Complex.I) ∂ν)=Complex.exp (-((‖∑ i,a i • v i‖^2:ℝ):ℂ)/2) := by
  classical
  have meas : Measurable (fun (z : PhotonSample) => z ∘ v) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have eq := osPositiveGaussian_projection _ _ field.1 v
  have gram : ‖∑ i,a i • v i‖^2=a ⬝ᵥ ((fun i j => inner ℝ (v i) (v j)) *ᵥ a) := by
    rw [←real_inner_self_eq_norm_sq,sum_inner]
    simp only [real_inner_smul_left,inner_sum,real_inner_smul_right,dotProduct,mulVec]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [gram]
  change (∫ z,(fun x => Complex.exp (((a ⬝ᵥ x:ℝ):ℂ)*Complex.I)) (z ∘ v) ∂ν)=_
  rw [←integral_map (μ:=ν) (f:=fun x : ι→ℝ => Complex.exp (((a ⬝ᵥ x:ℝ):ℂ)*Complex.I)) meas.aemeasurable (by fun_prop),eq]
  exact MarkedPhoton.projectionLaw_characteristic _ ((formCovariance PhotonHilbert).pos v) a

/-- At any common depth, arbitrary real linear combinations of boundary
quadratures and interval readouts have the indicated joint centered
Gaussian characteristic function. All mixed and repeated ports occur in
the same first squared norm. -/
theorem joint_boundary_characteristic {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z}
    (field : IsIntervalField ν Z) (L : VisitDepth) (q : ι→ℝ) (v : ι→PhotonHilbert)
    (a : ι→ℝ) (t : κ→IntervalSlot) (c : κ→ℝ) :
    let r := fun i => boundaryRegression L (q i)
    let b := fun i => boundaryComplement L (q i)
    let joint := fun p : PhotonSample × PhotonSample =>
      (∑ i,a i*boundaryReadout L (q i) (v i) p.1 p.2)+(∑ j,c j*Z (t j) p.1)
    (∫ p,Complex.exp (((joint p:ℝ):ℂ)*Complex.I) ∂ν.prod ν)=
      Complex.exp (-((‖(∑ i,(a i*r i) • v i)+(∑ j,c j • photonFeature (t j))‖^2+
        ‖∑ i,(a i*b i) • v i‖^2:ℝ):ℂ)/2) := by
  classical
  intro r b joint
  let h := Sum.elim v (photonFeature ∘ t)
  let k := Sum.elim (fun i => a i*r i) c
  let m := fun i => a i*b i
  let l := fun z : PhotonSample => ∑ i,k i*z (h i)
  let s := fun z : PhotonSample => ∑ i,m i*z (v i)
  have eq := ae_all_iff.mpr (fun j => field.2 (t j))
  have pull : ∀ᵐ p : PhotonSample × PhotonSample ∂ν.prod ν, ∀ j,Z (t j) p.1=p.1 (photonFeature (t j)) :=
    (measurePreserving_fst (μ:=ν) (ν:=ν)).quasiMeasurePreserving.ae eq
  have changeI : (∫ p,Complex.exp (((joint p:ℝ):ℂ)*Complex.I) ∂ν.prod ν)=
      ∫ p : PhotonSample × PhotonSample,Complex.exp ((l p.1:ℂ)*Complex.I)*Complex.exp ((s p.2:ℂ)*Complex.I) ∂ν.prod ν := by
    apply integral_congr_ae
    filter_upwards [pull] with p hp
    have e : joint p=l p.1+s p.2 := by
      simp only [joint,l,s,h,k,m,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,boundaryReadout,
        mul_add,Finset.sum_add_distrib,hp,r,b,mul_assoc]
      ring
    rw [e,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [changeI,integral_prod_mul (fun z : PhotonSample => Complex.exp ((l z:ℂ)*Complex.I)) (fun z : PhotonSample => Complex.exp ((s z:ℂ)*Complex.I)),show (∫ z,Complex.exp ((l z:ℂ)*Complex.I) ∂ν)=_ from field_char field h k,
    show (∫ z,Complex.exp ((s z:ℂ)*Complex.I) ∂ν)=_ from field_char field v m,←Complex.exp_add]
  simp only [k,h,m,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,Complex.ofReal_add]
  congr 1
  ring

end UV.WilsonCharge
