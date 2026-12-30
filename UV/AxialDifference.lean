import UV.AxialCircleBasis

/-! Trace class of an angular inverse difference conditional only on the scalar summability tested below. This argument never subtracts divergent traces. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

open UV.ExpandedRadialOperator UV.ThermalPair.Duhamel


def term (a : ℝ) (j : ℤ) := F j - F (j-a)
def difference (a : ℝ) := ∑' j,term a j

theorem full_relative {a : ℝ} (h : Summable (term a)) :
    (∃ ι : Type,NuclearCost ι (relativeInverse a) (∑' j,|term a j|)) ∧
    ∀ {κ : Type*} (B : HilbertBasis κ ℂ Circle),
      HasSum (fun p => ⟪B p,relativeInverse a (B p)⟫_ℂ) (↑(difference a):ℂ) := by
  choose ι B L hL using fun j : ℤ => delta_basis j (j-a)
  have hs (j : ℤ) := delta_sum j (j-a) (B j) (L j) (hL j)
  let E := circleBasis (fun j => complexRadialBasis (B j))
  let e := fun p : Σ j,ι j => L p.1 p.2
  have hd (p) : relativeInverse a (E p)=(e p:ℂ) • E p := by
    rcases p with ⟨j,i⟩
    simp only [E,e,circleBasis_apply,unitMode,complexRadialBasis_apply,
      relative_mode,hL j i,map_smul,Complex.coe_smul,←lp.single_smul]
  have hl (j) : (∑' i,|L j i|)=|term a j| := (hs j).2.tsum_eq
  have hab : Summable (fun p => |e p|) :=
    (summable_sigma_of_nonneg fun _ => abs_nonneg _).mpr
      ⟨fun j => (hs j).2.summable,h.abs.congr fun j => (hl j).symm⟩
  have sm := summable_abs_iff.mp hab
  constructor
  · refine ⟨Σ j,ι j,?_⟩
    simpa only [hab.tsum_sigma,e,hl] using signed_cost E hd sm
  intro κ C
  have ht : (∑' p,e p)=difference a := by
    rw [sm.tsum_sigma]
    exact tsum_congr fun j => (hs j).1.tsum_eq
  rw [←ht]
  exact signed_trace E hd sm C

end UV.AxialGreen
