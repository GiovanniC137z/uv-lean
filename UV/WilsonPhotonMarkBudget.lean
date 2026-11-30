import UV.WilsonChargeWeightBudget
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! All finite powers of the spatial mark bounds remain integrable
under the actual shared return and common Gaussian photon field. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Set Finset Real UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ENNReal Topology
private abbrev M := normalizedTorusVolume

def powerSize (X : Torus→ℝ) (n : ℕ) := 1+∫ x,|X x|^(2*n) ∂M
def markSize (X : Fin 4→Bool→Torus→ℝ) (n : ℕ) := sumB (fun j b => powerSize (X j b) n)

theorem mark_size_zero (X : Fin 4→Bool→Torus→ℝ) : markSize X 0=16 := by
  norm_num [markSize,sumB,powerSize,Fin.sum_univ_succ]

theorem mark_size_pos (X : Fin 4→Bool→Torus→ℝ) (n : ℕ) : 0≤markSize X n := by
  unfold markSize sumB
  apply sum_nonneg
  intro j _
  apply add_nonneg <;> unfold powerSize <;> exact add_nonneg zero_le_one (integral_nonneg fun x => by positivity)

private theorem general_slot_marks {X : Torus→ℝ} (hx : Measurable X) (mom : ∀ n : ℕ,MemLp (fun x => |X x|^n) 2 M) (n : ℕ) (e : ℝ) :
    ‖phaseLp hx mom n e‖≤powerSize X n ∧ ‖∫ x,phaseMark n e (X x) ∂M‖≤powerSize X n := by
  let V := fun x => |X x|^n
  have vpos (x) : 0≤V x := pow_nonneg (abs_nonneg _) _
  have eq : ‖phaseLp hx mom n e‖^2 = ∫ x,V x^2 ∂M := by
    rw [UV.SectorPlane.WilsonKernel.l2_norm_square]
    apply integral_congr_ae
    filter_upwards [show (⇑(phaseLp hx mom n e):Torus→ℂ) =ᵐ[M] (fun x => phaseMark n e (X x)) from MemLp.coeFn_toLp _] with x h
    rw [h,phase_mark_norm]
  have vi : Integrable V M := (mom n).integrable (by norm_num)
  have sq : Integrable (fun x => V x^2) M := (mom n).integrable_sq
  have size : powerSize X n=1+∫ x,V x^2 ∂M := by simp only [powerSize,V,←pow_mul,Nat.mul_comm n 2]
  rw [size]
  constructor
  · nlinarith only [eq,sq_nonneg (‖phaseLp hx mom n e‖-1/2)]
  · apply (norm_integral_le_integral_norm _).trans
    simp only [phase_mark_norm]
    calc
      _ ≤ ∫ x,1+V x^2 ∂M := integral_mono vi ((integrable_const _).add sq) (fun x => by nlinarith only [sq_nonneg (V x-1/2)])
      _ = _ := by simp [integral_add (integrable_const _) sq]

theorem mark_norm_budget (m w g : ℝ) : ∃ C : ℝ,0≤C ∧ ∀ (h : Fin 4→ℝ), (∀ j,h j∈Icc (1:ℝ) 2) →
    ∀ {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
      (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 M) (n : ℕ) (e : ℝ),
    ‖(chargeTraceMark m w g h X n e,chargeKernelMark m w g h meas mom n e)‖≤C*markSize X n := by
  obtain ⟨C,hC,gen⟩ := charge_mark_majorants m w g
  refine ⟨C,hC,?_⟩
  intro h hh X meas mom n e
  have b := gen h hh meas mom e n (fun j b => powerSize (X j b) n)
    (fun j b => (general_slot_marks (meas j b) (mom j b) n e).1)
    (fun j b => (general_slot_marks (meas j b) (mom j b) n e).2)
  exact max_le b.2 b.1

theorem mixed_spatial_budget {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω→Fin 4→Bool→Torus→ℝ}
    (joint : ∀ j b (n : ℕ), MemLp (fun q : Ω×Torus => |X q.1 j b q.2|^n) 2 (μ.prod M))
    (n p : ℕ) : MemLp (fun y => markSize (X y) n) p μ := by
  have slot (j : Fin 4) (b : Bool) : MemLp (fun y => powerSize (X y j b) n) p μ := by
    let V (q : Ω×Torus) := |X q.1 j b q.2|^(2*n)
    have pos (q) : 0≤V q := pow_nonneg (abs_nonneg _) _
    have vi : Integrable V (μ.prod M) := (joint j b _).integrable (by norm_num)
    have vp : Integrable (fun q => V q^p) (μ.prod M) := by
      simpa only [V,←pow_mul] using (joint j b ((2*n)*p)).integrable (by norm_num)
    let Y (y : Ω) := ∫ x,V (y,x) ∂M
    have yi : Integrable Y μ := vi.integral_prod_left
    have yp (y) : 0≤Y y := integral_nonneg fun x => pos _
    apply (memLp_const (1:ℝ)).add (g:=Y)
    by_cases pz : p=0
    · subst p; simpa using yi.aestronglyMeasurable
    apply (integrable_norm_rpow_iff yi.aestronglyMeasurable (by exact_mod_cast pz) (by simp)).mp
    simp only [ENNReal.toReal_natCast,Real.rpow_natCast]
    apply vp.integral_prod_left.mono' (((continuous_id.pow p).comp_aestronglyMeasurable yi.aestronglyMeasurable.norm))
    filter_upwards [vi.prod_right_ae,vp.prod_right_ae] with y iy ip
    have jensen := (convexOn_pow (𝕜:=ℝ) p).map_integral_le (continuous_id.pow p).continuousOn isClosed_Ici
      (.of_forall fun x => pos (y,x)) iy ip
    simpa only [id_eq,Real.norm_eq_abs,abs_pow,abs_abs,abs_of_nonneg (yp y)] using jensen
  exact memLp_finset_sum Finset.univ (fun j _ => (slot j true).add (slot j false))

end UV.WilsonCharge
