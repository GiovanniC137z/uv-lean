import UV.ZeroKuboSpread

/-! Packing of disjoint unit balls gives a uniform sum at every translated lattice center, independent of the cell or mesh. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Metric
def Spaced (b : Frame) := ∀ w : Net b,w≠0 → 2≤‖(w:V)‖
def ballMass := (volume : Measure V).real (ball 0 1)
def ceiling (s : ℝ) := (Real.exp s*mass s)/ballMass
theorem ball_pos : 0<ballMass := ENNReal.toReal_pos (measure_ball_pos volume (0:V) (show (0:ℝ)<1 by norm_num)).ne' measure_ball_lt_top.ne
theorem ceiling_nonneg (s : ℝ) : 0≤ceiling s :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (mass_nonneg _)) ball_pos.le

variable {b : Frame} (hb : Spaced b) {s : ℝ} (hs : 0<s) (z : V)
def piece (s : ℝ) (p : V) := (ball p 1).indicator (fun _ => fade s p)

theorem piece_int (p : V) : Integrable (piece s p) :=
  (integrableOn_const (s:=ball p 1) (C:=fade s p) measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
theorem piece_value (p : V) : (∫ x,piece s p x)=fade s p*ballMass := by
  rw [piece,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_comm]
  unfold ballMass
  have he : ball (0:V) 1 = (fun x => p+x) ⁻¹' ball p 1 := by
    ext x
    simp only [mem_ball,mem_preimage,dist_zero_right,dist_eq_norm,add_sub_cancel_left]
  rw [he,measureReal_def,measureReal_def,measure_preimage_add]

include hb hs
theorem packing (S : Finset (Net b)) : (∑ w∈S,fade s ((w:V)+z)) ≤ ceiling s := by
  classical
  let p := fun w : Net b => (w:V)+z
  have h (x : V) : (∑ w∈S, piece s (p w) x) ≤ Real.exp s*fade s x := by
    by_cases hh : ∃ w∈S,x∈ball (p w) 1
    · obtain ⟨w,hw,hx⟩ := hh
      rw [Finset.sum_eq_single_of_mem w hw]
      · rw [piece,indicator_of_mem hx,fade,fade,←Real.exp_add,Real.exp_le_exp]
        have ht := dist_triangle x (p w) 0
        rw [dist_zero_right,dist_zero_right] at ht
        nlinarith [mem_ball.mp hx]
      intro v _ hv
      apply indicator_of_notMem
      intro hy
      have hd := hb (w-v) (sub_ne_zero.mpr (Ne.symm hv))
      have he : dist (p w) (p v)=‖((w-v : Net b):V)‖ := by
        rw [dist_eq_norm,Submodule.coe_sub]
        unfold p;rw [add_sub_add_right_eq_sub]
      have ht := dist_triangle (p w) x (p v)
      rw [he,dist_comm (p w)] at ht
      linarith [mem_ball.mp hy,mem_ball.mp hx]
    push Not at hh
    rw [Finset.sum_eq_zero (f:=fun w => piece s (p w) x) fun w hw => indicator_of_notMem (hh w hw) _]
    exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have ha := integral_mono
    (integrable_finset_sum S fun w _ => piece_int (s:=s) (p w)) ((fade_int hs).const_mul _) h
  rw [integral_finset_sum S (fun w _ => piece_int _),integral_const_mul] at ha
  simp_rw [piece_value] at ha
  rw [ceiling,le_div_iff₀ ball_pos,Finset.sum_mul]
  exact ha

theorem packed :
    Summable (fun w : Net b => fade s ((w:V)+z)) ∧
    (∑' w : Net b,fade s ((w:V)+z))≤ceiling s := by
  have h := summable_of_sum_le (f:=fun w : Net b => fade s ((w:V)+z))
    (fun _ => (Real.exp_pos _).le) (packing hb hs z)
  exact ⟨h,le_of_tendsto h.hasSum (Eventually.of_forall (packing hb hs z))⟩

end UV.SlabPhoton.Periodic
