import UV.OpticalEndpointCircleSlots

/-! Reflected occupation expansion on a finite list of modes, with repetitions for spin. The integral dominates the term in which every onsite occupation is retained at the cut. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary

variable (l : ℤ)

def chainDet : List Site→M.History→ℂ
  | [],_ => 1
  | k::s,q => M.kept l k q*chainDet s q

theorem chainDet_m (s : List Site) : Measurable (M.chainDet l s) := by
  induction s with
  | nil => exact measurable_const
  | cons k s ih => exact (M.kept_m l k).mul ih

def sewn (s : List Site) (f : M.half.History→ℂ) (q : M.History) :=
  M.reflected f q*M.chainDet l s q
def retainedCut (s : List Site) (f : M.half.History→ℂ) :=
  M.reflected (fun w=>f w*M.half.chainDet l s w)

theorem retainedCut_m (s : List Site) {f : M.half.History→ℂ} (m : Measurable f) :
    Measurable (M.retainedCut l s f) :=
  M.reflected_m (m.mul (M.half.chainDet_m l s))

theorem breakProduct (k : Site) (s : List Site) (f : M.half.History→ℂ) :
    M.sewn l (k::s) f =
      (fun q=>M.sewn l s (fun w=>f w*M.half.changed l k w) q+
        M.sewn l s (fun w=>f w*M.half.kept l k w) q) := by
  funext q
  simp only [sewn,chainDet,M.occupied,reflected,map_mul]
  ring

theorem putBack (k : Site) (s : List Site) (f : M.half.History→ℂ) :
    M.retainedCut l (k::s) f=M.retainedCut l s (fun w=>f w*M.half.kept l k w) := by
  simp only [retainedCut,chainDet,mul_assoc]

theorem contained (k : Site) (s : List Site) (f : M.half.History→ℂ) (q : M.History) :
    ‖M.retainedCut l s (fun w=>f w*M.half.changed l k w) q‖ ≤
    ‖M.retainedCut l s (fun w=>f w*M.half.kept l k w) q‖ := by
  have z (w : M.half.History) := M.half.changed_le l k w
  simp only [retainedCut,reflected,norm_mul,Complex.norm_conj]
  gcongr <;> apply z

theorem finite_reflection (s : List Site) (f : M.half.History→ℂ) (m : Measurable f)
    (i : Integrable (M.retainedCut l s f) M.geometry) :
    Integrable (M.sewn l s f) M.geometry ∧
      (∫ q,M.retainedCut l s f q ∂M.geometry).re≤(∫ q,M.sewn l s f q ∂M.geometry).re ∧
      (∫ q,M.sewn l s f q ∂M.geometry).im=0 := by
  induction s generalizing f with
  | nil =>
    have e : M.sewn l [] f=M.retainedCut l [] f := by
      funext q
      simp only [sewn,retainedCut,chainDet,mul_one]
    rw [e]
    exact ⟨i,le_rfl,(M.reflected_positive (m.mul (M.half.chainDet_m l [])) i).2⟩
  | cons k s ih =>
    have a := m.mul (M.half.changed_m l k)
    have b := m.mul (M.half.kept_m l k)
    rw [M.putBack] at i
    have j := i.mono (M.retainedCut_m l s a).aestronglyMeasurable (ae_of_all _ (M.contained l k s f))
    obtain ⟨i₁,b₁,e₁⟩:=ih _ a j
    obtain ⟨i₂,b₂,e₂⟩:=ih _ b i
    have nn := (M.reflected_positive (a.mul (M.half.chainDet_m l s)) j).1
    rw [M.breakProduct,M.putBack]
    refine ⟨i₁.add i₂,?_⟩
    rw [integral_add i₁ i₂,Complex.add_re,Complex.add_im,e₁,e₂,add_zero]
    exact ⟨b₂.trans (le_add_of_nonneg_left (nn.trans b₁)),rfl⟩

end Model

end UV.OpticalMoment
