import UV.PairDiracScale

/-! Identify the same labelled coefficient with the physical open
inverse on every sufficiently large finite section. All source
derivatives are taken on matrix backgrounds before evaluating the
Fourier entries. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]
   (V : ι → Mat J) (r : ℝ)

omit [Fintype J] [DecidableEq J] in
theorem scaled_cos (A : Mat J) : cosPart ((r:ℂ) • A)=r • cosPart A := by
  rw [real_matrix,cosPart,cosPart,star_smul,star_trivial,←smul_add,smul_comm]

omit [Fintype J] [DecidableEq J] in
theorem scaled_sin (A : Mat J) : sinPart ((r:ℂ) • A)=r • sinPart A := by
  rw [real_matrix,sinPart,sinPart,star_smul,star_trivial,←smul_sub,smul_comm]

omit [Fintype J] [DecidableEq J] [DecidableEq ι] in
theorem mixed_scale (G : Mat J → Mat J) (l : List ι) (B : Mat J) :
    mixed V (fun A => G (r • A)) l B=
      mixed (fun i => (r:ℂ) • V i) G l (r • B) := by
  induction l generalizing B with
  | nil => rfl
  | cons i l ih =>
    have e (C : Mat J) (t : ℝ) : r • (B+t • C)=r • B+t • r • C := by
      rw [smul_add,smul_comm r t]
    simp only [mixed,ih,scaled_cos,scaled_sin,e]

variable {a L : ℝ} (d : ℕ) (hL : 0<L) (ha : 0<a)

def openAction (B : Mat J) := coefficient (.charged _ (open_frame d hL ha))
    (a⁻¹ • B) (fun i => ((a:ℂ)⁻¹) • V i) ∅

theorem open_variation [Nonempty J] (l : List ι) (hl : l.Nodup)
    {B : Mat J} (h : IsHermitian B) :
    mixed V (openAction V d hL ha) l B=
      coefficient (.charged _ (open_frame d hL ha)) (a⁻¹ • B)
        (fun i => ((a:ℂ)⁻¹) • V i) l.toFinset := by
  let G := fun C => coefficient (.charged _ (open_frame d hL ha)) C
    (fun i => ((a:ℂ)⁻¹) • V i) ∅
  change mixed V (fun C => G (a⁻¹ • C)) l B=_
  rw [mixed_scale,Complex.ofReal_inv]
  exact mixed_identification _ _ (fun _ _ => rfl) l hl (hermitian_scale h _)

variable {K : Type} [Fintype K] [DecidableEq K]
theorem open_row (l : List ι) (hl : l.Nodup) (hs : l.toFinset≠∅)
    {p : K → Momentum} (hp : Function.Injective p) (x : Data ι) {i j : K}
    (hc : Contains p (transfers x) i l.toFinset)
    (he : p j=p i+∑ k∈l.toFinset,transfers x k) (P : Spin →L[ℂ] ℂ) :
    let U := waves p (pol x) (transfers x)
    P (slot (mixed U (openAction U d hL ha) l (grid p)) i j)=
      complete d hL ha P l.toFinset false (x,p i) := by
  letI : Nonempty K := ⟨i⟩
  dsimp only
  rw [open_variation _ d hL ha l hl (grid_hermitian p)]
  have h := scaled_row (pol x) (transfers x) (.charged _ (open_frame d hL ha)) hs
    (inv_ne_zero ha.ne') hp hc he
  rw [Complex.ofReal_inv] at h
  rw [h]
  rfl

end UV.PairPlane.Diagonal
