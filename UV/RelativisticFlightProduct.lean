import UV.RelativisticFlightSymmetry
import UV.RelativisticFlightGenerating
import UV.RelativisticFlightCampbell

/-! Finite families of shells. The jump functional is integrated over the very same configuration used for each marked insertion. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {A:Type} [MeasurableSpace A] [Zero A]
variable (ρ:ℕ→Measure A) [∀ s,IsFiniteMeasure (ρ s)]

variable {𝕂:Type} [RCLike 𝕂] {g:A→𝕂}

theorem family (D:Finset ℕ) (hm:Measurable g) (hg:∀ s, Integrable g (ρ s)):
    Integrable (fun w:Stream A=>∏ s∈D,Config.tensor g (w s)) (process ρ) ∧
    (∫ w:Stream A,∏ s∈D,Config.tensor g (w s) ∂process ρ)=
    ∏ s∈D,∫ x,Config.tensor g x ∂cloud (ρ s):=by
  let F: (D→Config A)→𝕂:=fun x=>∏ i:D,Config.tensor g (x i)
  have e:(fun w:Stream A=>∏ s∈D,Config.tensor g (w s))=F ∘ D.restrict:=by
    funext w
    exact (Finset.prod_coe_sort D (fun s=>Config.tensor g (w s))).symm
  have m:Integrable F (Measure.pi fun i:D=>cloud (ρ i)):=
    Integrable.fintype_prod (f:=fun _:D=>Config.tensor g) fun i=>tensor_int _ hm (hg i)
  rw [e,process]
  constructor
  · apply Integrable.comp_measurable _ D.measurable_restrict
    rw [Measure.infinitePi_map_restrict]
    exact m
  change (∫ w,F (D.restrict w) ∂Measure.infinitePi (fun s=>cloud (ρ s)))=_
  rw [integral_restrict_infinitePi (s:=D) (fun s=>cloud (ρ s)) m.aestronglyMeasurable]
  unfold F
  rw [integral_fintype_prod_eq_prod (E:=fun _:D=>Config A) (fun _=>Config.tensor g),
    Finset.prod_coe_sort D (fun s=>∫ x,Config.tensor g x ∂cloud (ρ s))]

theorem fourier (D:Finset ℕ) {f:A→ℂ} (hm:Measurable f) (hg:∀ s,Integrable f (ρ s)):
    (∫ w:Stream A,∏ s∈D,Config.tensor f (w s) ∂process ρ)=
    Complex.exp (∑ s∈D,∫ x,f x-1 ∂ρ s):=by
  rw [(family ρ D hm hg).2,Complex.exp_sum]
  exact Finset.prod_congr rfl fun s _=>tensor_complex _ hm (hg s)

def budget (D:Finset ℕ) (f:A→ℝ) (w:Stream A):=∑ s∈D,Config.total f (w s)

theorem budget_exp (D:Finset ℕ) {f:A→ℝ} (hm:Measurable f) (hg:∀ s,Integrable (fun x=>exp (f x)) (ρ s)):
    Integrable (fun w:Stream A=>exp (budget D f w)) (process ρ) ∧
    (∫ w,exp (budget D f w) ∂process ρ)=
    exp (∑ s∈D,∫ x,exp (f x)-1 ∂ρ s):=by
  have e:(fun w:Stream A=>exp (budget D f w))=fun w=>∏ s∈D,Config.tensor (fun x=>exp (f x)) (w s):=by
    funext w
    simp only [budget,Config.total,Config.tensor,Real.exp_sum]
  have a:=family ρ D hm.exp hg
  rw [e,a.2,Real.exp_sum]
  exact ⟨a.1,Finset.prod_congr rfl fun s _=>tensor_real _ hm.exp (hg s)⟩

theorem shell_mass (s:ℕ) {g:A→ℝ≥0∞} (hg:Measurable g):
    (∫⁻ w,Config.total g (w s) ∂process ρ)=∫⁻ x,g x ∂ρ s:=by
  rw [(project ρ s).lintegral_comp (Config.total_m hg),campbell _ hg]


end UV.Flight
