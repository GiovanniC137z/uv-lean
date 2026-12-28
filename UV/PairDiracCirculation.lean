import UV.PairDiracRim

/-! Full charged-momentum equality at each point of the contour,
then on the whole contour. The root cancellation is an equality
of integrals, not an equality of the original densities. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X ι : Type} [TopologicalSpace X] [MeasurableSpace X]
  [SecondCountableTopology X] [BorelSpace X] [DecidableEq ι]
  {u v : X → ι → Momentum} {r : X → ι → ℝ}

theorem same_rim (s : Bool) (S : Finset ι)
    (hu : ∀ i,Continuous (fun x => u x i)) (hn : ∀ x i,‖u x i‖≤1)
    (hr : ∀ i,Continuous (fun x => r x i))
    (hv : ∀ i,Continuous (fun x => v x i)) (hd : ∀ x i,‖v x i‖≤1) :
    ∃ A, Uniform circulation A ∧ ∀ x,
      Integrable (fun k => ∫ w,lineTerm .closed (u x) (fun i => r x i • v x i) S k s w) ∧
      (∫ k,∫ w,lineTerm .closed (u x) (fun i => r x i • v x i) S k s w)=
        (∏ i∈S,r x i) • (∫ p,A x p ∂circulation) := by
  obtain ⟨A,hA,eA⟩ := rooted_side s S hu hn hr hv hd
  let q := fun x i => r x i • v x i
  have h := bare_uniform (q:=q) s S hu hn (fun i => (hr i).smul (hv i))
  refine ⟨A,hA,fun x => ?_⟩
  have ha : Integrable (bareSide u q S s x) (volume.prod volume) := fiber_int h x
  have hb : Integrable (A x) (volume.prod volume) := fiber_int hA x
  refine ⟨ha.integral_prod_right,?_⟩
  change (∫ k,∫ w,bareSide u q S s x (w,k))= _ • (∫ p,A x p ∂volume.prod volume)
  rw [←integral_prod_symm _ ha,integral_prod _ ha,integral_prod _ hb,←integral_smul]
  apply integral_congr_ae
  filter_upwards with w
  change (∫ k,multiplier s w • jet (w,s) (u x) (q x) ∅ packet S k)=_
  rw [integral_smul,gauge_at_root (hn x),←integral_smul,←integral_smul]
  exact integral_congr_ae (ae_of_all _ fun k => eA x w k)

theorem rooted_packet (S : Finset ι)
    (hu : ∀ i,Continuous (fun x => u x i)) (hn : ∀ x i,‖u x i‖≤1)
    (hr : ∀ i,Continuous (fun x => r x i))
    (hv : ∀ i,Continuous (fun x => v x i)) (hd : ∀ x i,‖v x i‖≤1) :
    ∃ A, Uniform circulation A ∧ ∀ x,
      Integrable (rowValue .closed (u x) (fun i => r x i • v x i) S) ∧
      (∫ k,rowValue .closed (u x) (fun i => r x i • v x i) S k)=
        (∏ i∈S,r x i) • (∫ p,A x p ∂circulation) := by
  obtain ⟨A,hA,eA⟩ := same_rim false S hu hn hr hv hd
  obtain ⟨B,hB,eB⟩ := same_rim true S hu hn hr hv hd
  refine ⟨_,fiber_const (fiber_sub hA hB) denomC⁻¹,fun x => ?_⟩
  refine ⟨((eA x).1.sub (eB x).1).smul denomC⁻¹,?_⟩
  unfold rowValue
  rw [integral_smul,integral_sub (eA x).1 (eB x).1,
    (eA x).2,(eB x).2,←smul_sub,integral_smul,
    integral_sub (fiber_int hA x) (fiber_int hB x),smul_comm]

end UV.PairPlane.Diagonal
