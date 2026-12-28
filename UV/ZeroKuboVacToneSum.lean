import UV.ZeroKuboVacGate
import UV.ZeroKuboVacSpace

/-! Rectangular Gaussian projections. At each spatial mode and quadrature we keep a finite sum in the continuous orthonormal time basis with its exact white norm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Port := Bool × Option (Fin 3)
abbrev Key := Mode × Port × Tone
abbrev Board (s : Finset Mode) (n : Finset Tone) := s × Port × n
abbrev Coords (s : Finset Mode) (n : Finset Tone) := Board s n → ℝ

variable {s : Finset Mode} {n : Finset Tone} (Y : Coords s n)
    (i : s) (j : Port)

def signal (Y : Coords s n) (i : s) (j : Port) : Signal :=
  ∑ h : n, Y (i,j,h) • clockBasis h

def potential (Y : Coords s n) (i : s) (j : Port) (t : ℝ) :=
  ∑ h : n, Y (i,j,h)*sound h t

theorem tone_inner (h l : n) :
    ⟪clockBasis h.val,clockBasis l.val⟫ = if h=l then 1 else 0 := by
  classical
  by_cases he : h=l
  · subst l;rw [if_pos rfl,real_inner_self_eq_norm_sq,clockBasis.orthonormal.1]
    norm_num
  rw [if_neg he]
  exact clockBasis.orthonormal.2 (fun (hh : h.val=l.val) => he (Subtype.ext hh))

theorem white_norm :
    ‖signal Y i j‖^2=∑ h : n,Y (i,j,h)^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq,signal,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,tone_inner]
  simp [mul_ite,sq]

theorem channel_cost :
    (∑ d : s, ‖signal Y d j‖^2) ≤ ∑ l,Y l^2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Fintype.sum_prod_type,white_norm]
  exact Finset.single_le_sum (f:=fun l : Port => ∑ h : n,Y (d,l,h)^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem potential_cont : Continuous (potential Y i j) :=
  continuous_finset_sum _ fun _ _ => continuous_const.mul (sound_cont _)

theorem potential_ae : potential Y i j =ᵐ[volume] (signal Y i j) := by
  classical
  let y (h : n) := Y (i,j,h)
  suffices ∀ t : Finset n,(fun u => ∑ h∈t, y h*sound h u) =ᵐ[volume]
      ⇑(∑ h∈t,y h • clockBasis h) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℝ 2 volume).symm
  | @insert h t ht ih =>
    simp only [Finset.sum_insert ht]
    filter_upwards [Lp.coeFn_add (y h • clockBasis h) (∑ l∈t,y l • clockBasis l),
      Lp.coeFn_smul (y h) (clockBasis h),sound_ae h,ih] with t h₁ h₂ h₃ h₄
    rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃,h₄]

theorem potential_budget : Budget volume (potential Y i j) (‖signal Y i j‖^2) := by
  have he : (fun t => potential Y i j t^2) =ᵐ[volume] fun t => signal Y i j t^2 := by
    filter_upwards [potential_ae Y i j] with t ht
    rw [ht]
  exact ⟨(signal_budget _).1.congr he.symm,(integral_congr_ae he).le.trans
    (signal_budget _).2⟩

end UV.SlabPhoton.Vacuum
