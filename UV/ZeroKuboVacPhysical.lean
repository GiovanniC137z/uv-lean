import UV.ZeroKuboVacCurrent
import UV.ZeroKuboVacVertices

/-! Identification with the determinant integrand before any estimates. Every vertical insertion is at the departure position. The straight hop occurs at the arrival time. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R : ℝ} (B : Background R) {n : ℕ}
def link (B : Background R) (w : Wind) (x y : Step) :=
  twoBandDirectedLinkAction B.field B.scalarPart (side R) (side R) (side R) (winding w) x y

def line (B : Background R) (w : Fin n → Wind) (v : Walk n) :=
  ∑ j,link B (w j) (v j) (v (finRotate _ j))

theorem actual_leg (w : Fin (n+1) → Wind) (v : Walk (n+1)) (i : Fin (n+1)) :
    action B (cycle R w v) i (v 0) = link B (w i) (v i) (v (finRotate _ i)) := by
  obtain ⟨ht,hu,h,hx⟩ := coordinates R w v i
  let a := cycle R w v
  let z := (a i).2
  have hz : z=(twoBandLiftedStep (side R) (side R) (side R)
      (winding (w i)) (v i) (v (finRotate _ i))).2 :=
    by unfold z a;rw [cycle_step];rfl
  have hy (r : ℝ) : (v 0).2+segment a i r=(v i).2+r • z+wind R h := by
    rw [segment,←add_assoc,show (v 0).2+(beginStep a i).2=_ from hx]
    exact add_right_comm ..
  simp only [action,vertical,across,ht,hu,hx,B.ps,link,twoBandDirectedLinkAction]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  change B.field (_,(v 0).2+segment a i r) z=_
  rw [hy,B.pf,hz]

theorem actual_current (w : Fin (n+1) → Wind) (v : Walk (n+1)) :
    current B (cycle R w v) (v 0) = line B w v :=
  Finset.sum_congr rfl fun i _ => actual_leg B w v i

theorem link_cont (w : Wind) :
    Continuous (fun z : Step × Step => link B w z.1 z.2) := by
  let inc := fun z : Step × Step => z.2.2-z.1.2+wind R (winding w)
  have hi : Continuous inc := by unfold inc;fun_prop
  have ht : Continuous (fun z : Step × Step =>
      ∫ t in z.1.1..z.2.1,B.scalarPart (t,z.1.2)) := by
    have hm (f : Step × Step → ℝ) (hf : Continuous f) :
        Continuous (fun z => ∫ t in (0:ℝ)..f z,B.scalarPart (t,z.1.2)) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ hf
      dsimp [Function.uncurry]
      exact B.cs.comp (by fun_prop)
    have he (z : Step × Step) := primitive_move z.1.1 z.2.1
      (f:=fun t => B.scalarPart (t,z.1.2))
      (B.cs.comp (continuous_id.prodMk continuous_const))
    simp_rw [he]
    exact (hm _ (by fun_prop)).sub (hm _ (by fun_prop))
  refine ht.add (g:=fun z => ∫ r in (0:ℝ)..1,B.field (z.2.1,z.1.2+r • inc z) (inc z)) ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hc := B.cf
  dsimp [Function.uncurry]
  fun_prop

theorem compose_two {X : Type} [TopologicalSpace X] (f : Step → Step → ℝ)
    (hf : Continuous (fun p : Step × Step => f p.1 p.2)) (x y : X → Step)
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => f (x t) (y t)) := hf.comp (hx.prodMk hy)

theorem line_cont (w : Fin n → Wind) : Continuous (line B w) := by
  have hc (i j : Fin n) : Continuous (fun v : Walk n => link B (w i) (v i) (v j)) :=
    compose_two (link B (w i)) (link_cont B (w i))
      (fun v : Walk n => v i) (fun v : Walk n => v j)
      (continuous_apply i) (continuous_apply j)
  exact continuous_finset_sum Finset.univ fun i _ => hc i (finRotate n i)

end UV.SlabPhoton.Vacuum
