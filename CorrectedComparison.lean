import UV.VisitDeterminant
import UV.RoughCurvatureCorrected
import UV.ManuscriptReviewNovInfiniteArrows
import UV.RoughCurvatureTwoVertexObstruction

/-! Regression contracts for the two corrected statements. Changing a cited
theorem to require an extra hypothesis, e.g. a common diagonalization or
joint measurability of b, must break this file. The counterexamples at
the end are kept in the same comparison. Run after building both modules. -/

noncomputable section
open Filter UV.VisitCycle UV.ThermalPair.Duhamel
open scoped Topology ENNReal

section
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {H : V → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]

-- The assumption is on the singular-number sums of *individual* arrows.
-- No path expansions, trace bounds, projected limits or inverses are input.
example (src dst : E → V) (T : ∀ e, H (src e) →L[ℂ] H (dst e)) (w : E → ℝ)
    (hw : ∀ e, w e ∈ Set.Icc (0:ℝ) 1)
    (summ : ∀ e, 0 < w e → Summable (fun n => approxNo (T e) n ^ (w e)⁻¹))
    (hc : ∀ {n}, ∀ p : Word src dst n, p.SimpleCycle → 1 ≤ p.weight w)
    (ha : (∑ e, ‖T e‖) < 1) :
    let A := assemble src dst T
    let U := jointHilbert A
    (1-U) * solve U = 1 ∧ solve U * (1-U) = 1 ∧
    (∀ S u f, gaussian S A u f 0 ≠ 0 ∧
      HasDerivAt (fun z => gaussian S A u f z / gaussian S A u f 0) (twoPoint S A u f) 0) ∧
    ∃ D : ℂ, D ≠ 0 ∧
      (∀ (I : V → Type*) (b : ∀ i, HilbertBasis (I i) ℂ (H i)) (s : List V),
        s.Nodup ∧ s.toFinset = Finset.univ → AllOrdinary b A s ∧ charge b A s = D) ∧
      ∀ (X : Type*) (l : Filter X) (S : X → ∀ i, SectionSpace (H i)),
        (∀ i y, Tendsto (fun x => (S x i).P y) l (𝓝 y)) →
          Tendsto (fun x => bare A (S x)) l (𝓝 D) ∧
          ∀ (i j : V) (f : H i →L[ℂ] ℂ) (u : H j),
            Tendsto (fun x => twoPoint (S x) A (Pi.single j u) (Pi.single i f)) l
              (𝓝 (f (solve U (WithLp.toLp 2 (Pi.single j u)) i))) := by
  obtain ⟨_,_,left,right,_,mark,D,nz,orders,lim⟩ :=
    finite_arrow_determinant src dst T w hw summ hc ha
  exact ⟨left,right,fun S u f => ⟨(mark S u f).1,(mark S u f).2.2⟩,D,nz,orders,
    fun X l S h => ⟨(lim X l S h).1,(lim X l S h).2.2.2⟩⟩

-- Unfold one elimination step. In particular ordinary includes the very
-- same exponent-one test, plus a concrete summable rank-one expansion.
example (A : Table H) {I : V → Type*} (b : ∀ i, HilbertBasis (I i) ℂ (H i))
    (v : V) (t : List V) (h : AllOrdinary b A (v::t)) :
    (∃ J : Type, ∃ C, NuclearCost J (A v v) C) ∧ IsUnit (1-A v v) ∧
    Summable (approxNo (A v v)) ∧ pivotDet (b v) (A v v) ≠ 0 ∧
    (∀ [DecidableEq (I v)], Tendsto (fun s : Finset (I v) =>
      (1-UV.SectorPlane.schurSection (b v) s (A v v)).det) atTop (𝓝 (pivotDet (b v) (A v v)))) ∧
    AllOrdinary b (fun i j => A i j + (A i v).comp ((solve (A v v)).comp (A v j))) t := by
  obtain ⟨⟨n,u,nz,tr,sec⟩,tail⟩ := h
  exact ⟨n,u,by simpa using tr one_pos,nz,@sec,tail⟩
end

section
open MeasureTheory Real UV.ExpandedNormalWord UV.ExpandedPositiveHeatGreen
open UV.RoughCurvature UV.RoughCurvatureAE UV.ContinueCollarHSIdentity
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

example {n : ℕ} (b : Fin (n+2) → ℝ → AngularProfile)
    (hm : ∀ i ℓ, AEMeasurable (fun r => fourierCoeff (b i r) ℓ) radialMeasure)
    (M : Fin (n+2) → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hb : ∀ i, ∀ᵐ r ∂radialMeasure, fourierCoeff (b i r) 0 = 0 ∧ ‖b i r‖ ≤ M i) :
    roughRadialDurationFirstCost canonicalNormalWordSpectra b ≤
      ENNReal.ofReal (((2/3)*sqrt (1+Real.pi^2/12))^(n+2) * ∏ i,M i) :=
  (rough_curvature_corrected b hm M hM hb).1

example (b : ℝ → AngularProfile) (h : ∀ᵐ r ∂radialMeasure, fourierCoeff (b r) 0 = 0) :
    ∀ᵐ r ∂radialMeasure, ∀ j t,
      ((r ^ (-2 : ℝ) : ℝ) : ℂ) * fourierCoeff (b r) (j - j) *
        (modeHeatKernel canonicalNormalWordSpectra j t r r : ℂ) = 0 :=
  (zero_mean_one_insertion b h).1

example (n : ℕ) : roughRadialDurationFirstCost (n:=n+1) canonicalNormalWordSpectra
    (fun _ _ => Lp.const 2 _ (-12:ℂ)) = ⊤ := bare_curvature_actual_diverges n
end

#print axioms UV.VisitCycle.finite_arrow_determinant
#print axioms UV.RoughCurvatureAE.rough_curvature_corrected
#print axioms UV.RoughCurvatureAE.zero_mean_one_insertion
#print axioms UV.RoughCurvatureAE.bare_curvature_actual_diverges
#print axioms UV.CountableVisitArrows.visit_cycle_counterexample
#print axioms UV.RoughCurvature.rough_two_vertex_absolute_heat_nonmeasurable
