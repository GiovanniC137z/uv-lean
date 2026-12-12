import UV.CTRootedDepthRoot

/-! Power bound for every fixed mixed electric coefficient of the
relative logarithm. The power is independent of the background
photon transfers and the auxiliary coupling. The latter is integrated
inside the charged-loop kernel as in the fixed-depth theorem. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

namespace CTRootedSource

variable (U : CTRootedSource Q P K) (D : CTDepthModel ι) [Nonempty ι]

def interpolated (r : CTDepth) (t : CTLambda) :=
  (U.action (D.M r).rooted).source (D.M r).mass (r := fun _ => t.val) measurable_const
    (fun _ => by rw [abs_of_nonneg t.property.1]; exact t.property.2)

def depthRoute (w : CTVariation P) (i j : K) : CTDepthField Q Mat :=
  fun r s t x => (U.interpolated D r t).route s ((D.M r).chargedPoint x) w i j

theorem route_depth (hU : U.straight) (w : CTVariation P) (i j : K) :
    CTDepthChain D (U.depthRoute D w i j) := by
  induction w generalizing i with
  | root vs => exact D.root_chain (U.shift i) (U.hopping_depth D hU vs i j)
  | add a b ha hb => exact (ha i).add (hb i)
  | neg a ha => exact (ha i).neg
  | insert v vs a ha =>
    let V := fun (l : K) (r : CTDepth) s (t : CTLambda) x =>
      ctJet (v::vs) ((U.interpolated D r t).D i l s ((D.M r).chargedPoint x)) 0
    have h (l : K) : CTDepthChain D (fun r s t x =>
        D.green (U.shift i) r s t x * V l r s t x * U.depthRoute D a l j r s t x) := by
      exact (ha l).insert (fun s => (U.shift i s).1)
        ((U.operator_budget D hU v vs i l).comp (fun r (p : Q × CTLambda × GradedChargedLoop) =>
          (p.1,(D.M r).chargedPoint p.2.2,p.2.1))) (D.green_bound (U.shift i))
    exact CTDepthChain.sum (Finset.univ.image (U.target i)) h

theorem depth_bound (hU : U.straight) (us : List P) (k : K) :
    CTBudget (fun r s => ∫ x,
      ‖((U.action (D.M r).rooted).torusCoefficient us k s x)‖ ∂gradedChargedMeasure) := by
  obtain ⟨G,hi,hc,h⟩ := (U.route_depth D hU (CTVariation.mixed us) k k).close
  apply hc.mono
  intro r s
  let A := U.action (D.M r).rooted
  obtain ⟨_,hb⟩ := (A.torus_bounds us k).2
  apply integral_mono (hb s).1.norm (hi r s)
  intro x
  have hf : volume (Set.Icc (0:ℝ) 1) < ⊤ := measure_Icc_lt_top
  have ht (t : ℝ) (hI : t ∈ Set.Icc (0:ℝ) 1) :
      ‖A.rootDensity (D.M r).mass us k s ((D.M r).chargedPoint x) t‖ ≤ G r s x := by
    rw [CTAction.rootDensity,dif_pos hI]
    exact h r s ⟨t,hI⟩ x
  apply (norm_setIntegral_le_of_norm_le_const hf ht).trans
  simp

end CTRootedSource
end UV.SectorPlane
