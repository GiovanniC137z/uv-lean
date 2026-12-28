import UV.PairDiracOpenCost
import UV.PairDiracSource
import UV.PairDiracMatrixElements

/-! A marked open line has no charged loop momentum. Keep its two
spectral boundaries inside the joint integration and treat the
endpoint momentum as a free parameter. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {ι : Type} [DecidableEq ι] {f : ℂ → ℂ} (hf : Frame f)
    (a : ℝ) {S : Finset ι}

def rescale (a : ℝ) (x : Data ι) (i : ι) := a⁻¹ • transfers x i
def endpoint (S : Finset ι) (s : Bool) (x : Data ι × Momentum) :=
  lineTerm (.charged f hf) (pol x.1) (rescale a x.1) S (a⁻¹ • x.2) s

theorem endpoint_cont (S : Finset ι) (s : Bool) :
    Continuous (Function.uncurry (endpoint hf a S s)) := by
  have h := jets_word (X:=(Data ι × Momentum) × ℝ)
    (u:=fun p => pol p.1.1) (q:=fun p => rescale a p.1.1)
    s continuous_snd (fun i => by unfold pol;fun_prop)
    (fun p i => (p.1.1.1 i).property.le)
    (fun i => by unfold rescale transfers lengthAt direction;fun_prop) ∅ [false] S
  have hc : Continuous (fun p : (Data ι × Momentum) × ℝ => (p,a⁻¹ • p.1.2)) := by fun_prop
  exact ((mult_cont (.charged f hf) s).comp continuous_snd).smul ((smooth h).comp hc)

def chainDensity (S : Finset ι) (x : Data ι × Momentum) (w : ℝ) :=
  ((a:ℂ)⁻¹^S.card*denomC⁻¹) • (endpoint hf a S false x w-endpoint hf a S true x w)

theorem endpoint_int (hS : S≠∅) (s) (x : Data ι × Momentum) :
    Integrable (endpoint hf a S s x) := term_int _ _ _ hS _ _

theorem chain_value (hS : S≠∅) (x : Data ι × Momentum) :
    (∫ w,chainDensity hf a S x w) =
      ((a:ℂ)⁻¹^S.card) • rowValue (.charged f hf) (pol x.1) (rescale a x.1) S
        (a⁻¹ • x.2) := by
  unfold chainDensity
  rw [integral_smul,integral_sub (endpoint_int hf a hS false x)
    (endpoint_int hf a hS true x),rowValue,smul_smul]
  rfl

theorem chain_cost (hS : S≠∅) :
    ∃ C : ℝ,0≤C ∧ ∀ x,Integrable (chainDensity hf a S x) ∧
      (∫ w,‖chainDensity hf a S x w‖)≤C := by
  obtain ⟨C,hc,h⟩ := chain_uniform hf hS
  let c := (a:ℂ)⁻¹^S.card*denomC⁻¹
  refine ⟨‖c‖*(C+C),by positivity,fun x => ?_⟩
  have hi := endpoint_int hf a hS false x
  have hj := endpoint_int hf a hS true x
  refine ⟨(hi.sub hj).smul c,?_⟩
  simp only [chainDensity,norm_smul,integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  have hh (s) : (∫ w,‖endpoint hf a S s x w‖)≤C :=
    h (pol x.1) (fun i => (x.1.1 i).property.le) _ _ s
  apply (integral_mono (hi.sub hj).norm (hi.norm.add hj.norm)
    (fun w => norm_sub_le _ _)).trans
  simp only [Pi.add_apply]
  rw [integral_add hi.norm hj.norm]
  exact add_le_add (hh false) (hh true)

theorem open_element [Fintype ι] (hS : S≠∅) (P : Spin →L[ℂ] ℂ) :
    Bound volume (fun x w => P (chainDensity hf a S x w)) := by
  apply element_cost P _ (chain_cost hf a hS)
  have h := (endpoint_cont hf a S false).sub (endpoint_cont hf a S true)
  exact (continuous_const.smul h).measurable

end UV.PairPlane.Diagonal
