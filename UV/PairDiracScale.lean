import UV.PairDiracOrders
import UV.PairDiracModes
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The row transfer is the column increment, hence the negative
of the physical incoming Fourier exponent. Its scale changes both
momenta of every plane vertex at once. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {K ι : Type} [Fintype K] [DecidableEq K] [DecidableEq ι]
    {p : K → Momentum} {S : Finset ι} {i j : K} (u q : ι → Momentum) {r : ℝ}

omit [Fintype K] in
theorem unit_grid (p : K → Momentum) (r : ℝ) :
    grid (fun i => r • p i)=r • grid p := by
  ext i j
  by_cases he : i.1=j.1
  · simp only [grid,Matrix.of_apply,if_pos he,diracSlash_real_smul,Matrix.smul_apply,
      Complex.real_smul,smul_eq_mul]
  · simp [grid,he]

omit [Fintype K] [DecidableEq K] [DecidableEq ι] in
theorem unit_wave (p : K → Momentum) (hr : r≠0) :
    waves (fun i => r • p i) u (fun a => r • q a)=waves p u q := by
  funext a
  ext i j
  simp only [waves,vertex,Matrix.of_apply,←smul_add,smul_right_inj hr]

omit [Fintype K] [DecidableEq K] [DecidableEq ι] in
theorem scaled_sites (hc : Contains p q i S) (r : ℝ) :
    Contains (fun j => r • p j) (fun a => r • q a) i S := by
  intro T hT
  obtain ⟨j,hj⟩ := hc T hT
  exact ⟨j,by dsimp only;rw [hj,smul_add,Finset.smul_sum]⟩

theorem scaled_row (D : Rule) (hs : S≠∅) (hr : r≠0) (hp : Function.Injective p)
    (hc : Contains p q i S) (he : p j=p i+∑ k∈S,q k) :
    slot (coefficient D (r • grid p) (fun k => (r:ℂ) • waves p u q k) S) i j =
      (r:ℂ)^S.card • rowValue D u (fun k => r • q k) S (r • p i) := by
  have hp' : Function.Injective (fun j => r • p j) :=
    fun _ _ h => hp ((smul_right_inj hr).mp h)
  have hd := transport D u _ hs hp' (scaled_sites q hc r) (j:=j)
    (by rw [he,smul_add,Finset.smul_sum])
  rw [unit_grid,unit_wave u q p hr] at hd
  rw [coefficient_scale D _ hs,Finset.prod_const,←project_eq,map_smul,project_eq,hd]

theorem heat_row (d : ℕ) (L m : ℝ) {t : ℝ} (ht : 0<t) (x : Data ι) (hs : S≠∅)
    (hp : Function.Injective p) (hc : Contains p (transfers x) i S)
    (he : (∑ k∈S,transfers x k)=0) :
    slot (evolved d (waves p (pol x) (transfers x)) S L m (grid p) t) i i =
      timeBill d S.card L m t • chargeRow S x t (Real.sqrt t • p i) := by
  rw [evolved,←project_eq,map_smul,project_eq,scaled_row _ _ _ hs
    (Real.sqrt_pos.mpr ht).ne' hp hc (by rw [he,add_zero]),smul_smul,timeBill,
    ←Complex.ofReal_pow,←Complex.ofReal_mul,real_spin]
  rfl

end UV.PairPlane.Diagonal
