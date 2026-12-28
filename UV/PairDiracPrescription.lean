import UV.PairDiracPacket
import UV.PairDiracContourHeat

/-! Two source integrals on the same spectral strip. In the open
integral subtract the scalar value at the origin only in the
unmarked term. Every marked open coefficient uses the actual
inverse, with no subtraction. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]

inductive Rule where
  | closed
  | charged (f : ℂ → ℂ) (hf : Frame f)

def profile : Rule → List Bool
  | .closed => packet
  | .charged _ _ => [false]

def mult : Rule → ℂ → ℂ
  | .closed => weight
  | .charged f _ => f

def base : Rule → ℂ → ℂ
  | .closed => fun _ => 0
  | .charged _ _ => fun z => z⁻¹

def origin : Rule → ℂ
  | .closed => 0
  | .charged f _ => f 0

def value : Rule → ℝ → ℂ
  | .closed => fun p => (Real.exp (-(p^2)) : ℂ)
  | .charged f _ => fun p => f p

def part (D : Rule) (s : Bool) (B : Mat J) (V : ι → Mat J) (S : Finset ι) (w : ℝ) :=
  mult D (rim w s) • (response (w,s) B V (profile D) S -
    if S=∅ then base D (rim w s) • (1 : Mat J) else 0)

def denomC := 2*Complex.I*Real.pi

def coefficient (D : Rule) (B : Mat J) (V : ι → Mat J) (S : Finset ι) : Mat J :=
  (if S=∅ then origin D • (1 : Mat J) else 0) +
    denomC⁻¹ • ((∫ w,part D false B V S w)-(∫ w,part D true B V S w))

theorem mult_cont (D : Rule) (s : Bool) : Continuous (fun w => mult D (rim w s)) := by
  have h : Frame (mult D) := by
    cases D with
    | closed => exact weight_frame
    | charged f hf => exact hf
  exact h.1.continuousOn.comp_continuous (rim_cont s) fun w => rim_mem w s

theorem rim_ne (w : ℝ) (s : Bool) : rim w s ≠ 0 := by simpa using no_zero w s 0

theorem base_cont (D : Rule) (s : Bool) : Continuous (fun w => base D (rim w s)) := by
  cases D with
  | closed => exact continuous_const
  | charged => exact (rim_cont s).inv₀ (fun w => rim_ne w s)

theorem part_cont (D : Rule) {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)
    (S : Finset ι) (s : Bool) : Continuous (part D s B V S) := by
  unfold part
  refine (mult_cont D s).smul ((response_cont h V _ _ s).sub ?_)
  by_cases hs : S=∅
  · simp only [if_pos hs];exact (base_cont D s).smul continuous_const
  · simp only [if_neg hs];exact continuous_const

theorem part_fresh (D : Rule) (s : Bool) (V : ι → Mat J) (S : Finset ι)
    {a : ι} (ha : a∉S) {P : ℝ → Mat J} {t : ℝ} (hp : HasDerivAt P (V a) t)
    (h : IsHermitian (P t)) (w : ℝ) :
    HasDerivAt (fun r => part D s (P r) V S w) (part D s (P t) V (insert a S) w) t := by
  unfold part
  simp only [Finset.insert_ne_empty,if_false,sub_zero]
  exact ((response_fresh (w,s) V (profile D) S ha hp h).sub_const
    (if S=∅ then base D (rim w s) • (1 : Mat J) else 0)).const_smul (mult D (rim w s))

end UV.PairPlane.Diagonal
