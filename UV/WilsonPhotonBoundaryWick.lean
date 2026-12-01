import UV.WilsonPhotonJointBoundary
import UV.WilsonPhotonIntervalWick
import UV.WilsonPhotonBoundaryMode

/-! Positional Gaussian pairings for boundary quadratures and signed visited
intervals sharing a single return depth and the same two Gaussian samples. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Finset Matrix UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped RealInnerProductSpace ComplexConjugate

private theorem gram_quadratic {I : Type} [Fintype I] (v : I→PhotonHilbert) (t : I→ℝ) :
    ‖∑ i,t i • v i‖^2=t ⬝ᵥ ((fun i j => inner ℝ (v i) (v j)) *ᵥ t) := by
  rw [←real_inner_self_eq_norm_sq,sum_inner]
  simp only [real_inner_smul_left,inner_sum,real_inner_smul_right,dotProduct,mulVec]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- Moment formula for two shared Gaussian copies, allowing arbitrary
regression coefficients in each slot and repeated test vectors. -/
theorem two_copy_wick {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z}
    (field : IsIntervalField ν Z) {n : ℕ} (v w : Fin n→PhotonHilbert) (r b : Fin n→ℝ) :
    let F := fun (z : PhotonSample×PhotonSample) i => r i*z.1 (v i)+b i*z.2 (w i)
    let K := fun i j => r i*r j*inner ℝ (v i) (v j)+b i*b j*inner ℝ (w i) (w j)
    Integrable (fun z => ∏ i,F z i) (ν.prod ν) ∧ (∫ z,∏ i,F z i ∂ν.prod ν)=
      ((wilsonWickPartnerLists n).map (CurvatureWick.matchingWeight K)).sum := by
  intro F K
  let A := fun i => r i • v i
  let B := fun i => b i • w i
  have kp : Matrix.PosSemidef K := by
    convert ((formCovariance PhotonHilbert).pos A).add ((formCovariance PhotonHilbert).pos B) using 1
    ext i j
    change _ = inner ℝ (r i • v i) (r j • v j)+inner ℝ (b i • w i) (b j • w j)
    simp only [K,real_inner_smul_left,real_inner_smul_right]
    ring
  have mf : Measurable F := measurable_pi_lambda _ fun i => by
    exact ((measurable_pi_apply (v i)).comp measurable_fst).const_mul _ |>.add
      (((measurable_pi_apply (w i)).comp measurable_snd).const_mul _)
  have law : (ν.prod ν).map F=MarkedPhoton.photonProjectionLaw K kp := by
    apply MarkedPhoton.gaussian_projection_law_eq
    intro t
    unfold MarkedPhoton.photonCharacteristic
    rw [integral_map mf.aemeasurable (by fun_prop)]
    let c := fun (a : Fin n→ℝ) (V : Fin n→PhotonHilbert) (z : PhotonSample) => Complex.exp (((∑ i,t i*a i*z (V i):ℝ):ℂ)*Complex.I)
    have split (z : PhotonSample×PhotonSample) :
        Complex.exp (((t ⬝ᵥ F z:ℝ):ℂ)*Complex.I)=c r v z.1*c b w z.2 := by
      rw [←Complex.exp_add,←add_mul,←Complex.ofReal_add]
      congr 3
      simp [dotProduct,F,mul_add,mul_assoc,Finset.sum_add_distrib]
    simp_rw [split]
    rw [integral_prod_mul]
    change (∫ z,Complex.exp _ ∂ν)*(∫ z,Complex.exp _ ∂ν)=_
    rw [field_char field v (fun i => t i*r i),field_char field w (fun i => t i*b i),←Complex.exp_add]
    have form : ‖∑ i,(t i*r i) • v i‖^2+‖∑ i,(t i*b i) • w i‖^2=t ⬝ᵥ (K *ᵥ t) := by
      rw [gram_quadratic,gram_quadratic]
      simp only [K,dotProduct,mulVec,Finset.mul_sum,←Finset.sum_add_distrib]
      apply sum_congr rfl; intro i _
      simp only [add_mul,mul_add,Finset.sum_add_distrib]
      rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
      apply sum_congr rfl; intro j _; ring
    rw [←form,Complex.ofReal_add]
    ring
  let P := fun z : Fin n→ℝ => ∏ i,z i
  have mp : Measurable P := Finset.measurable_prod _ fun i _ => measurable_pi_apply i
  let l := List.ofFn (id : Fin n→Fin n)
  have mon : osMonomial (fun (i : Fin n) (z : Fin n→ℝ) => z i) l=P := by
    ext z
    simp [osMonomial,l,P,List.prod_ofFn]
  have wick := osMatrixGaussian_wick K kp
  have hi := wick.integrable l
  rw [mon,←law] at hi
  refine ⟨(integrable_map_measure mp.aestronglyMeasurable mf.aemeasurable).mp hi,?_⟩
  change (∫ z,P (F z) ∂ν.prod ν)=_
  rw [←integral_map mf.aemeasurable mp.aestronglyMeasurable,law,←mon,wick.moment n l (by simp only [l,List.length_ofFn]; omega),wilson_labelled_wick_expansion]
  rfl
abbrev FourierBoundaryPort := {p : TorusMode // p≠0} × Fin 4 × ℂ
abbrev BoundaryIntervalPort := IntervalPort ⊕ FourierBoundaryPort

private def portVector (g : WilsonGeometry) : BoundaryIntervalPort→PhotonHilbert
  | .inl t => photonFeature (orientedPortSlot g t)
  | .inr t => boundaryFourierTest t.1 t.2.1 t.2.2

private def portRegression (g : WilsonGeometry) : BoundaryIntervalPort→ℝ
  | .inl t => portSign t.2.1
  | .inr t => boundaryRegression g.1 (modeEnergy t.1)

private def portComplement (g : WilsonGeometry) : BoundaryIntervalPort→ℝ
  | .inl _ => 0
  | .inr t => boundaryComplement g.1 (modeEnergy t.1)

def jointPortReadout (Z : IntervalSlot→PhotonSample→ℝ) (g : WilsonGeometry)
    (z : PhotonSample×PhotonSample) : BoundaryIntervalPort→ℝ
  | .inl t => preparedInterval Z (g,z.1) t.1 t.2.1 t.2.2
  | .inr t => boundaryReadout g.1 (modeEnergy t.1) (boundaryFourierTest t.1 t.2.1 t.2.2) z.1 z.2

def jointPortCovariance (g : WilsonGeometry) (x y : BoundaryIntervalPort) :=
  (portRegression g x*portRegression g y+portComplement g x*portComplement g y)*
    inner ℝ (portVector g x) (portVector g y)

theorem joint_boundary_covariance (g : WilsonGeometry) (x y : FourierBoundaryPort) :
    jointPortCovariance g (.inr x) (.inr y)=inner ℝ (boundaryFourierTest x.1 x.2.1 x.2.2) (boundaryFourierTest y.1 y.2.1 y.2.2) :=
  boundary_gram_at_return g.1 x.1.2 _ _ _ _

/-- A visited pair has the full absolutely convergent nonzero-mode sum
and the prescribed orientation at both ports. -/
theorem joint_interval_covariance (g : WilsonGeometry) (x y : IntervalPort) :
    HasSum (intervalPairMode g x y) (jointPortCovariance g (.inl x) (.inl y)) := by
  simpa [jointPortCovariance,portVector,portRegression,portComplement] using (lp.hasSum_inner (𝕜:=ℝ)
    (photonFeature (orientedPortSlot g x)) (photonFeature (orientedPortSlot g y))).mul_left
      (portSign x.2.1*portSign y.2.1)

def boundaryVisitMode (g : WilsonGeometry) (p : TorusMode) (i : Fin 4) (c : ℂ) (y : IntervalPort) :=
  let t := orientedPortSlot g y
  (conj c*segmentCharacter p y.1 t.2.2.1 t.2.2.2*
    ((wilsonBoundaryTransfer g.1 (modeEnergy p)*wilsonTransverseEntry (osAxis i) (osAxis y.1) (wilsonIntegerMomentum p) /
      (2*modeEnergy p):ℝ):ℂ)).re

/-- A boundary-to-visit edge has just its two Hermitian Fourier modes. Each
carries the boundary transfer and the original transverse projection. -/
theorem joint_mixed_covariance (g : WilsonGeometry) (x : FourierBoundaryPort) (y : IntervalPort) :
    jointPortCovariance g (.inr x) (.inl y) = portSign y.2.1*
      (boundaryVisitMode g x.1 x.2.1 x.2.2 y+boundaryVisitMode g (-x.1) x.2.1 (conj x.2.2) y) := by
  let t := orientedPortSlot g y
  have per (p : TorusMode) (hp : p≠0) (c : ℂ) :
      boundaryRegression g.1 (modeEnergy p)*inner ℝ (singleBoundary p x.2.1 c) (photonFeature t)=boundaryVisitMode g p x.2.1 c y :=
    boundary_interval_port hp x.2.1 y.1 c g.1 (g.2 y.1) t.2.2.2
  have neg := per (-x.1) (neg_ne_zero.mpr x.1.2) (conj x.2.2)
  rw [mode_energy_neg] at neg
  simp only [jointPortCovariance,portVector,portRegression,portComplement,mul_zero,add_zero,boundaryFourierTest,inner_add_left]
  rw [←per x.1 x.1.2 x.2.2,←neg]
  dsimp only [t]
  ring

/-- The external legs are tested boundary observables. Pairs may join two
boundary modes, two signed intervals or a boundary mode and an interval. -/
theorem boundary_interval_wick {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z}
    (field : IsIntervalField ν Z) (g : WilsonGeometry) {n : ℕ} (ports : Fin n→BoundaryIntervalPort) :
    Integrable (fun z => ∏ i,jointPortReadout Z g z (ports i)) (ν.prod ν) ∧
    (∫ z,∏ i,jointPortReadout Z g z (ports i) ∂ν.prod ν)=
      ((wilsonWickPartnerLists n).map (CurvatureWick.matchingWeight (fun i j => jointPortCovariance g (ports i) (ports j)))).sum := by
  let a := portVector g ∘ ports
  let r := portRegression g ∘ ports
  let b := portComplement g ∘ ports
  let F := fun (z : PhotonSample×PhotonSample) i => r i*z.1 (a i)+b i*z.2 (a i)
  have per (i) : (fun z => jointPortReadout Z g z (ports i))=ᵐ[ν.prod ν] (fun z => F z i) := by
    cases h : ports i with
    | inl t =>
      have hz := (measurePreserving_fst (μ:=ν) (ν:=ν)).quasiMeasurePreserving.ae (field.2 (orientedPortSlot g t))
      filter_upwards [hz] with z he
      change Z (orientedPortSlot g t) z.1=z.1 (photonFeature (orientedPortSlot g t)) at he
      simp only [F,r,b,a,Function.comp_apply,h,portRegression,portComplement,portVector,zero_mul,add_zero]
      change portSign t.2.1*Z (orientedPortSlot g t) z.1=_
      rw [he]
    | inr t => simp [jointPortReadout,boundaryReadout,F,r,b,a,h,portRegression,portComplement,portVector]
  have eq := ae_all_iff.mpr per
  have product : (fun z => ∏ i,jointPortReadout Z g z (ports i)) =ᵐ[ν.prod ν] fun z => ∏ i,F z i :=
    eq.mono (fun z h => prod_congr rfl (fun i _ => h i))
  have wk := two_copy_wick field a a r b
  have K : (fun i j => r i*r j*inner ℝ (a i) (a j)+b i*b j*inner ℝ (a i) (a j))=
      fun i j => jointPortCovariance g (ports i) (ports j) := by
    funext i j
    exact (add_mul ..).symm
  exact ⟨wk.1.congr product.symm,(integral_congr_ae product).trans (K ▸ wk.2)⟩

end UV.WilsonCharge
