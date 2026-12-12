import UV.WilsonFinishTrace

/-! One can remove the displaced kernels one at a time even when
several circulate along the same direction. All factors use the same
point of the length torus; the support condition is imposed only on V. -/
noncomputable section
namespace UV.WilsonCharge
open Real MeasureTheory Set Finset UnitAddTorus UV.WilsonWiener UV.FurtherCurvatureShell
  UV.ExtendCurvaturePotential UV.SectorPlane
open scoped ENNReal ComplexConjugate Matrix.Norms.L2Operator
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def displacedProduct (L : List (Fin 4)) (x : LengthTorus) :=
  (L.map (fun j => wilsonDisplacedKernel (cellLength x j))).prod

theorem displaced_product_symbol {B : ℝ} {V : Symbol} (v : Represents B V)
    (box : ∀ x,V x≠0 → ∀ j,cellLength x j ∈ Icc (1:ℝ) 2) (L : List (Fin 4)) :
    ∃ C : ℝ, Represents C (fun x => displacedProduct L x • V x) := by
  induction L with
  | nil => exact ⟨B,by simpa [displacedProduct] using v⟩
  | cons i L ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨K,A,hA,physical⟩ := displaced_kernel_budget i
    refine ⟨A*C,?_⟩
    convert hA.product hC using 1
    funext x
    by_cases h : V x = 0
    · simp [h]
    have read := physical (cellLength x) (box x h i)
    rw [(cell_read x).2] at read
    simp only [realSpin,smul_mul_assoc,one_mul,Complex.coe_smul,read,displacedProduct,
      List.map_cons,List.prod_cons,mul_smul]

/-- Carrier summation of any selected principal loop in the presence of
an arbitrary finite list of other actual displaced traces. The list may
contain its direction multiple times. -/
theorem displaced_product_pairing (m w : ℝ) {B : ℝ} {V : Symbol} (v : Represents B V)
    (box : ∀ x,V x≠0 → ∀ j,cellLength x j ∈ Icc (1:ℝ) 2)
    (L : List (Fin 4)) (j : Fin 4) (s : Bool) :
    let F := fun p : Frequency => (wilsonPrincipal m w p)⁻¹ •
      ∫ x,wilsonMarkCharacter (wilsonHopSign s * p j) (cellLength x j) • (displacedProduct L x • V x)
    Summable (fun p => ‖F p‖) ∧
      HasSum F ((m+4*w)⁻¹ • ∫ x,displacedProduct (j::L) x • V x) := by
  obtain ⟨_,h⟩ := displaced_product_symbol v box L
  have hx : ∀ x,displacedProduct L x • V x ≠ 0 → cellLength x j ∈ Icc (1:ℝ) 2 := by
    intro x hne
    exact box x (fun he => hne (by simp [he])) j
  have eq : (fun x => displacedProduct (j::L) x • V x) =
      (fun x => wilsonDisplacedKernel (cellLength x j) • (displacedProduct L x • V x)) := by
    funext x
    exact mul_smul _ _ _
  rw [eq]
  exact displaced_principal_pairing m w h j s hx

end UV.WilsonCharge
