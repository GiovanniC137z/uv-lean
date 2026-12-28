import UV.ZeroKuboImages
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The periodized Wilson kernel has a jointly continuous spin entry even across the seam of the periodic cell. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open Real
variable {b : Frame} {a : ℝ} {A : V → V}

theorem lift_local (ha : 0<a) (x : V) (w : V) {D : ℝ} (hD : ‖x‖≤D) :
    liftSize a (w+x)≤peak a*exp D*fade 1 w := by
  apply (fade_major ha _).trans
  rw [mul_assoc,fade,fade,←exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (peak_nonneg _)
  have h := norm_sub_le (w+x) x
  rw [add_sub_cancel_right] at h
  linarith [norm_nonneg (w+x)]

theorem entry_continuous (hb : Spaced b) (ha : 0<a) (e : ℝ)
    (hA : Continuous A) (i j : Fin 4) :
    Continuous (fun p : V × V => endpointSpin b a e A p.1 p.2 (i,j)) := by
  let v := fun (w : Net b) (p : V × V) => (w:V)+(p.2-p.1)
  let f := fun (w : Net b) (p : V × V) => liftedEntry a e A p.1 (v w p) i j
  have h (w : Net b) : Continuous (f w) := by
    have hv : Continuous (v w) := continuous_const.add (continuous_snd.sub continuous_fst)
    apply ((chord_continuous e hA).comp (continuous_fst.prodMk hv)).mul
    simp only [spinKernel,diracSlash,Matrix.smul_apply, Matrix.sum_apply]
    unfold density wilsonHeatWindow; fun_prop
  have hu : Summable (fun w : Net b => fade 1 (w:V)) := by
    simpa only [add_zero] using (packed hb (show (0:ℝ)<1 by norm_num) 0).1
  simp_rw [entry_sum b ha]
  rw [continuous_iff_continuousAt]
  intro p
  let D := ‖p.2-p.1‖+1
  let S := {z : V × V | ‖z.2-z.1‖ < D}
  have hn : S ∈ 𝓝 p := (isOpen_lt (continuous_snd.sub continuous_fst).norm
    continuous_const).mem_nhds (show ‖p.2-p.1‖<D from lt_add_one _)
  apply ContinuousOn.continuousAt (s:=S) _ hn
  exact continuousOn_tsum (fun w => (h w).continuousOn) (hu.mul_left (peak a*exp D))
    fun w x hx => (lift_entry_le ha e A x.1 (v w x) i j).trans
      (lift_local ha (x.2-x.1) (w:V) (le_of_lt hx))

theorem cell_rebase (hp : LatticePeriodic b A) (ha : 0<a) (e : ℝ)
    (x y : V) (u v : Net b) (i j : Fin 4) :
    endpointSpin b a e A ((u:V)+x) ((v:V)+y) (i,j) =
    endpointSpin b a e A x y (i,j) := by
  rw [entry_sum b ha,entry_sum b ha]
  apply Eq.trans _ ((Equiv.addRight (v-u)).tsum_eq
    (fun w : Net b => liftedEntry a e A x ((w:V)+(y-x)) i j))
  apply tsum_congr
  intro w
  change _ = liftedEntry a e A x (((w+(v-u):Net b):V)+(y-x)) i j
  rw [Submodule.coe_add,Submodule.coe_sub,
    show (w:V)+(v+y-(u+x))=(w:V)+(v-u : V)+(y-x) by abel]
  have he (z : V) : chordPhase e A (u+x) z=chordPhase e A x z := by
    unfold chordPhase
    simp_rw [add_assoc (u:V) x,hp u]
  rw [liftedEntry,he]
  rfl

end UV.SlabPhoton.Periodic
