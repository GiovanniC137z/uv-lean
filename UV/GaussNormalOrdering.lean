import UV.GaussPairs

/-! A single convergent mode sum on the finite-particle domain. The contraction carries the original factor of one half and the number of occupied slots. -/

noncomputable section
open Filter Set Real MeasureTheory UV.SectorPlane
open scoped Topology RealInnerProductSpace ComplexConjugate
namespace UV.MovingGauss
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℝ} {a d V q : ℝ} {δ : Fin 3 → ℝ}


def width (a : ℝ) (p : Spatial) := exp (-a*‖p‖)
def kernel (δ : Fin 3 → ℝ) (a : ℝ) (k : NonzeroMode) :=
  let p := orderedTorusMomentum δ k.val
  |width a p|^2/‖p‖^2

theorem kernel_eq (δ : Fin 3 → ℝ) (a : ℝ) (k : NonzeroMode) :
    kernel δ a k = exp (-(2*a*‖orderedTorusMomentum δ k.val‖))/‖orderedTorusMomentum δ k.val‖^2 := by
  dsimp only [kernel,width]
  rw [sq_abs,←exp_nat_mul]
  push_cast
  ring

theorem normal_ordering (hd : 0<d) (hδ : ∀ i,d≤δ i) (ha : 0<a)
    (hs : ∀ i,|s i|=1) (x : ι → Spatial) (q V : ℝ) :
    let p := fun k : NonzeroMode => orderedTorusMomentum δ k.val
    let energy := fun k => q^2*exp (-(2*a*‖p k‖))*‖chargeMode s x (p k)‖^2/‖p k‖^2/(2*V)
    let quartic := fun k => q^2/(2*V)*kernel δ a k*orderedPairs s x (p k)
    Summable energy ∧ Summable quartic ∧ Summable (kernel δ a) ∧
      (∑' k,energy k)=(∑' k,quartic k)+q^2/(2*V)*(∑' k,kernel δ a k)*Fintype.card ι := by
  intro p energy quartic
  have hk : Summable (kernel δ a) := (coulomb_terms hd hδ ha).congr
    (fun k => (kernel_eq δ a k).symm)
  let self := fun k => q^2/(2*V)*kernel δ a k*Fintype.card ι
  have hi : Summable self := (hk.mul_left _).mul_right _
  have he : Summable energy := configuration_coulomb_summable hd hδ ha q V s x
  have H (k) : energy k=quartic k+self k := by
    dsimp only [energy,quartic,self,p]
    rw [numbered hs,kernel_eq]
    ring
  have hq : Summable quartic := (he.sub hi).congr (fun k => by simp [H])
  refine ⟨he,hq,hk,?_⟩
  rw [tsum_congr H,hq.tsum_add hi]
  simp only [self,tsum_mul_left,tsum_mul_right]

end UV.MovingGauss
