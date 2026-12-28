import UV.ZeroKuboLine
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Finite Gaussian coordinates. The class of densities bounded by
a multiple of the broader Gaussian is closed under marginalization.
All integral comparisons below use Lebesgue measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open MeasureTheory.Measure
abbrev Cube (n : ℕ) := Fin n → ℝ
def broad (x : ℝ) := Real.exp (-(1/4:ℝ)*x^2)
variable {n : ℕ}

def wide (x : Cube n) := ∏ i,broad (x i)

theorem broad_int : Integrable broad := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
theorem wide_int (n : ℕ) : Integrable (wide (n:=n)) :=
  Integrable.fintype_prod (fun _ => broad_int)

theorem wide_pos (x : Cube n) : 0<wide x := Finset.prod_pos (fun _ _ => Real.exp_pos _)

theorem wide_le (x : Cube n) : wide x≤1 := by
  exact Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le) fun _ _ =>
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))

structure Light (f : Cube n → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x,0<f x
  dom : ∃ C : ℝ,0≤C ∧ ∀ x,f x≤C*wide x

theorem light_int {f : Cube n → ℝ} (h : Light f) : Integrable f := by
  obtain ⟨C,_,hc⟩ := h.dom
  exact ((wide_int _).const_mul C).mono' h.cont.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (h.pos x).le]
    exact hc x)

def splice (p : ℝ × Cube n) : Cube (n+1) := Fin.cons p.1 p.2

theorem splice_cont (n : ℕ) : Continuous (splice (n:=n)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [splice]
    exact continuous_fst
  · simp [splice]
    fun_prop

theorem splice_preserve (n : ℕ) : MeasurePreserving (splice (n:=n)) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm =
      (splice (n:=n) : ℝ × Cube n → Cube (n+1)) := by
    funext p
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq,splice]
  rw [←he]
  exact h

theorem splice_wide (x : Cube n) (t : ℝ) : wide (splice (t,x))=broad t*wide x := by
  simp only [wide,Fin.prod_univ_succ,splice,Fin.cons_zero,Fin.cons_succ]

def marg (f : Cube (n+1) → ℝ) (x : Cube n) := ∫ t,f (splice (t,x))

variable {f : Cube (n+1) → ℝ} (h : Light f)
include h

theorem slice_density (x : Cube n) : Density (fun t => f (splice (t,x))) := by
  have hc : Continuous (fun t => f (splice (t,x))) :=
    h.cont.comp ((splice_cont n).comp (continuous_id.prodMk continuous_const))
  obtain ⟨C,hC,hb⟩ := h.dom
  refine ⟨hc,fun _ => h.pos _,((broad_int.const_mul C).mul_const (wide x)).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)⟩
  rw [Real.norm_of_nonneg (h.pos _).le, mul_assoc,← splice_wide]
  exact hb _

end UV.SlabPhoton
