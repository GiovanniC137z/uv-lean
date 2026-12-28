import UV.PairDiracRepairCauchy

/-! A path of n + 1 time edges has n independent interior frequencies. The exterior frequencies remain free until the last trace. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

abbrev Wires (n : ℕ) := Fin n → ℝ
abbrev Circuit := ℕ → Edge
def rest (A : Circuit) : Circuit := fun i => A (i+1)

def cutWires (n : ℕ) : Wires (n+1) ≃ᵐ ℝ × Wires n :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0

theorem wire_law (n : ℕ) : MeasurePreserving (cutWires n) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0

theorem empty_mass : (volume : Measure (Wires 0)) univ = 1 :=
  Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))

def chain (T : ℝ) : (n : ℕ) → Circuit → ℝ → ℝ → Wires n → ℂ
  | 0,A,u,v,_ => port T (A 0) u v
  | n+1,A,u,v,w =>
    port T (A 0) u (cutWires n w).1 * chain T n (rest A) (cutWires n w).1 v (cutWires n w).2

theorem chain_meas (T : ℝ) {X : Type*} [MeasurableSpace X]
    (n : ℕ) (A : Circuit) (u v : X → ℝ) (w : X → Wires n)
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun x => chain T n A (u x) (v x) (w x)) := by
  induction n generalizing u A with
  | zero =>
    have he := (port_meas T (A 0)).comp (hu.prodMk hv)
    simpa only [chain,Function.comp_def] using he
  | succ n ih =>
    have h := (cutWires n).measurable.comp hw
    have hq := (port_meas T (A 0)).comp (hu.prodMk h.fst)
    have he := ih (rest A) _ _ h.fst h.snd
    simpa only [chain,Function.comp_def] using hq.mul he

def interior (T : ℝ) : ℕ → Circuit → ℝ
  | 0,_ => 1
  | n+1,A => portCost T (A 1) * interior T n (rest A)

theorem interior_nonneg {T : ℝ} (ht : 0≤T) (n : ℕ) (A : Circuit) : 0 ≤ interior T n A := by
  induction n generalizing A with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (portCost_nonneg ht _) (ih _)

def chainMass (T : ℝ) (n : ℕ) (A : Circuit) (u v : ℝ) :=
  ∫ w, ‖chain T n A u v w‖

theorem next_cost (T : ℝ) (n : ℕ) (A : Circuit) (u v : ℝ) :
    chainMass T (n+1) A u v =
      ∫ z : ℝ × Wires n, ‖port T (A 0) u z.1 * chain T n (rest A) z.1 v z.2‖ :=
  (wire_law n).integral_comp' (fun z => ‖port T (A 0) u z.1 * chain T n (rest A) z.1 v z.2‖)

theorem norm_step (T : ℝ) (n : ℕ) (A : Circuit) (u v : ℝ)
    (hi : ∀ x, Integrable (chain T n (rest A) x v))
    (B : ℝ) (hB : Integrable
      (fun x => ‖port T (A 0) u x‖ * chainMass T n (rest A) x v))
    (hb : (∫ x, ‖port T (A 0) u x‖ * chainMass T n (rest A) x v) ≤ B) :
    Integrable (chain T (n+1) A u v) ∧ chainMass T (n+1) A u v ≤ B := by
  let f := fun z : ℝ × Wires n => port T (A 0) u z.1 * chain T n (rest A) z.1 v z.2
  have hm : Measurable f :=
    ((port_meas T (A 0)).comp (measurable_const.prodMk measurable_fst)).mul
      (chain_meas T n (rest A) _ _ _ measurable_fst measurable_const measurable_snd)
  have he (x : ℝ) : (∫ w : Wires n,‖f (x,w)‖) =
      ‖port T (A 0) u x‖ * chainMass T n (rest A) x v := by
    simp only [f,norm_mul,integral_const_mul,chainMass]
  have hf : Integrable f (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => (hi x).const_mul (port T (A 0) u x),?_⟩
    simp_rw [he]
    exact hB
  refine ⟨(wire_law n).integrable_comp_of_integrable hf,?_⟩
  rw [next_cost]
  change (∫ z, ‖f z‖ ∂volume.prod volume) ≤ B
  rw [integral_prod _ hf.norm]
  change (∫ x,∫ w : Wires n,‖f (x,w)‖) ≤ B
  simp_rw [he]
  exact hb

end UV.FixedShell
