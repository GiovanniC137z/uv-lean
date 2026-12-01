import UV.WilsonChargeElectricPartition
import UV.WilsonChargeOpenJets
import UV.WilsonChargeOpenCorrelation
import UV.WilsonChargePlacements

/-! Finite electromagnetic orders of the compact charged-probe numerator
at a fixed paired Wilson background, retaining the fermionic determinant
signs, the physical free weight and every closed/open mark allocation. -/
noncomputable section
namespace UV.WilsonCharge
open Finset Filter MeasureTheory UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace Topology
private abbrev Op := ChargedSpace→L[ℂ]ChargedSpace
private def readProbe (u v : ChargedSpace) : Op →L[ℝ] ℂ :=
  ((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ ChargedSpace v)).restrictScalars ℝ

private theorem jet_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ→E} (s : ContDiff ℝ (⊤:ℕ∞) F) (p : ℕ) (e : ℝ) :
    HasDerivAt (iteratedDeriv p F) (iteratedDeriv (p+1) F e) e := by
  rw [iteratedDeriv_succ]
  exact ((s.differentiable_iteratedDeriv p (ENat.natCast_lt_of_coe_top_le_withTop le_rfl p)) e).hasDerivAt

theorem scalar_product_orders {J : Type*} [Fintype J] [DecidableEq J]
    (B : J→ℕ→ℝ→ℂ) (step : ∀ i k e,HasDerivAt (B i k) (B i (k+1) e) e) (p : ℕ) :
    iteratedDeriv p (fun e => ∏ i,B i 0 e)=fun e => placeMarks (fun i k => B i k e) p 0 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [iteratedDeriv_succ,ih]; exact funext fun e => (placements_derivative B step p 0 e).deriv

variable {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (hh : ∀ j,1≤h j)
    {X : Fin 4→Bool→Torus→ℝ} (mx : ∀ j b,Measurable (X j b))
    (mom : ∀ j b (k : ℕ),MemLp (fun x => |X j b x|^k) 2 normalizedTorusVolume)
    (rev : ∀ j x,X j false x= -X j true (x-wilsonAxisDisplacement j (h j)))
    {J : Type*} [Fintype J] [DecidableEq J] (u v : J→ChargedSpace)

/-- Matrix of signed, ordered electric insertions between external charged probes. -/
def electricOpenMatrix (p : ℕ) (e : ℝ) : Matrix J J ℂ :=
  let R := openRelativeInverse (m:=m) (w:=w) h mx mom
  let A := openHopMark (m:=m) (w:=w) h mx mom
  let D := principalDivision hm hw
  fun i j => ⟪u i,((openMarkWords p).map (openMarkedWord (R e) (fun k => A k e) D)).sum (v j)⟫

include hh rev in
theorem electric_open_minor_orders (p : ℕ) (e : ℝ) :
    let R := openRelativeInverse (m:=m) (w:=w) h mx mom
    let D := principalDivision hm hw
    iteratedDeriv p (fun t => openMinor (R t*D) u v) e =
      determinantMarks (fun k => electricOpenMatrix hm hw h mx mom u v k e) p := by
  intro R D
  let S := fun t => R t*D
  let B := fun (k : ℕ) (e : ℝ) (i j : J) => readProbe (u i) (v j) (iteratedDeriv k S e)
  have smooth := physical_open_operator_smooth hm hw h hh mx mom rev
  have step (k e i j) : HasDerivAt (fun t => B k t i j) (B (k+1) e i j) e :=
    (readProbe (u i) (v j)).hasFDerivAt.comp_hasDerivAt e (jet_step smooth k e)
  have eq (k t) : B k t=electricOpenMatrix hm hw h mx mom u v k t := by
    funext i j
    dsimp only [B,S]
    rw [physical_open_ordered_jets hm hw h hh mx mom rev]
    rfl
  have out := congrFun ((finite_determinant_marks B step).2 p) e
  change iteratedDeriv p (fun t => openMinor (R t*D) u v) e = determinantMarks (fun k => B k e) p at out
  simpa only [eq] using out

include rev in
/-- Exact derivative of the full unnormalized fixed-sample charged minor.
The boolean placement index allocates each labelled derivative to the vacuum
determinant or the external minor. -/
theorem physical_electric_probe_orders (p : ℕ) :
    let R := openRelativeInverse (m:=m) (w:=w) h mx mom
    let D := principalDivision hm hw
    iteratedDeriv p (fun e => chargeWeight m w 1 h mx mom e * openMinor (R e*D) u v) 0 =
      placeMarks (fun b : Bool => if b then fun k =>
        (wilsonZeroPhotonWeight m w h:ℂ) * ∑ c : OrderedFinpartition k,∏ j,connectedElectricJet hm hw h hh mx mom (c.partSize j)
        else fun k => determinantMarks (fun i => electricOpenMatrix hm hw h mx mom u v i 0) k) p 0 := by
  intro R D
  let W := chargeWeight m w 1 h mx mom
  let N := fun e => openMinor (R e*D) u v
  let Y := fun (b : Bool) (k : ℕ) => if b then iteratedDeriv k W else iteratedDeriv k N
  have sw := (all_sample_charge_orders m w 1 h mx mom).1
  have sN : ContDiff ℝ (⊤:ℕ∞) N := by
    let T := fun t => R t*D
    let B := fun (k : ℕ) (e : ℝ) (i j : J) => readProbe (u i) (v j) (iteratedDeriv k T e)
    have smooth := physical_open_operator_smooth hm hw h hh mx mom rev
    exact (finite_determinant_marks B (fun k e i j =>
      (readProbe (u i) (v j)).hasFDerivAt.comp_hasDerivAt e (jet_step smooth k e))).1
  have step (b k e) : HasDerivAt (Y b k) (Y b (k+1) e) e := by
    cases b
    · exact jet_step sN k e
    · exact jet_step sw k e
  have id : (fun e => W e*N e)=fun e => ∏ b,Y b 0 e := by
    funext e
    simp [Y]
  change iteratedDeriv p (fun e => W e*N e) 0=_
  rw [id,scalar_product_orders Y step]
  apply congrArg (fun P => placeMarks P p 0)
  funext b k
  cases b
  · exact electric_open_minor_orders hm hw h hh mx mom rev u v k 0
  · exact physical_electric_weight_orders hm hw h hh mx mom rev k

end UV.WilsonCharge
