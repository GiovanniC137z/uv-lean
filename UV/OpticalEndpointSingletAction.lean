import UV.OpticalEndpointSingletPacket

/-! The odd two-slot scalar curvature, the positive fourth power and the two-ended unitary character. Taking arbitrary real derivatives gives the exact mixed Taylor marks. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Singlet

def oddBlock (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0,x;x,0]

theorem curvature (x : ℝ) : oddBlock x*oddBlock x=(x^2) • (1:Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [oddBlock,Matrix.mul_apply,Fin.sum_univ_two,sq]

theorem potential (x lam : ℝ) (h : 0≤lam) :
    let C:=oddBlock x*oddBlock x
    lam*(C*C).trace/2=lam*x^4 ∧ 0≤lam*x^4 := by
  intro C
  refine ⟨?_,mul_nonneg h (by positivity)⟩
  simp [C,curvature,Matrix.trace]
  ring

def signI (e : Bool) := if e then -Complex.I else Complex.I
def mark (e : Bool) (a x z : ℝ) := signI e*((a*(x+z)/2:ℝ):ℂ)
def link (e : Bool) (a x z y : ℝ) := Complex.exp (↑y*mark e a x z)

theorem unitary (e : Bool) (a x z y : ℝ) : ‖link e a x z y‖=1 := by
  rw [link,Complex.norm_exp]
  cases e <;> simp [mark,signI]

theorem reversed (a x z y : ℝ) : link true a z x y=conj (link false a x z y) := by
  rw [link,link,←Complex.exp_conj]
  simp only [mark,signI,map_mul,Complex.conj_ofReal,Complex.conj_I,if_true,
    Bool.false_eq_true,if_false,add_comm z x]

theorem character_word (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ=>Complex.exp (↑t*c))=
      fun t : ℝ=>c^n*Complex.exp (↑t*c) := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [iteratedDeriv_succ,ih]
    funext y
    have h:=((((hasDerivAt_id' y).ofReal_comp).mul_const c).cexp).const_mul (c^n)
    simpa only [Complex.ofReal_one,one_mul,pow_succ,mul_assoc,mul_comm (Complex.exp _)] using h.deriv

theorem character_mark (e : Bool) (a x z : ℝ) (n : ℕ) :
    iteratedDeriv n (link e a x z) 0=(mark e a x z)^n := by
  unfold link
  rw [character_word]
  simp

theorem endpoint_sum {n : ℕ} (v w : Fin n→ℂ) :
    (∏ i,(v i+w i))=
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ i∈s,v i)*(∏ i∈Finset.univ \ s,w i) := Finset.prod_add v w _

theorem endpoint_phase {n : ℕ} (p : Fin n→Spatial) (x : Spatial) (s : Finset (Fin n)) :
    (∏ i∈s,Complex.exp (↑(inner ℝ (p i) x)*Complex.I))=
      Complex.exp (↑(inner ℝ (∑ i∈s,p i) x)*Complex.I) := by
  rw [sum_inner,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

end Singlet

end UV.OpticalMoment
