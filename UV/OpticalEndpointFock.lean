import UV.OpticalEndpointSlab
import UV.OpticalVacuumTensor

/-! Identify the normalized real incoming column with the Fock vacuum diagonal. Finite mode restrictions retain both singly occupied spectator states and every spin copy. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Model
open UV.OpticalPairVolume.Tensor UV.OpticalPairVolume.Tensor.Occupation

variable (M : Model)

def onsite (p : M.Path) (k : Site) (t : ℝ) := M.symbol (p.val t) (M.momentum k)
def bare (p : M.Path) (k : Site) := M.field p (fun _=>1) k
def slot (p : M.Path) (k : Site) (t : ℝ) := exp (-(M.m*t))*(Flow.y M.m (M.bare p k) t).re
def doublet (p : M.Path) (k : Site) (t : ℝ) := exp (-(M.m*t))*(Flow.x M.m (M.bare p k) t).re

theorem bare_cont (p : M.Path) (k : Site) : Continuous (M.bare p k) :=
  M.drive_c p (M.momentum k) continuous_const

theorem bare_real (p : M.Path) (k : Site) (t : ℝ) : M.bare p k t=(M.onsite p k t:ℂ) := by
  simp [bare,field,drive,onsite]

theorem slot_eq (p : M.Path) (k : Site) :
    (M.slot p k M.T:ℂ)=M.factor p (fun _=>1) k := by
  have a:=Flow.real_y M.m (M.bare_cont p k) (fun s=>by simp [M.bare_real]) M.T
  rw [slot,Complex.ofReal_mul,a]
  rfl

theorem slot_d (p : M.Path) (k : Site) (t : ℝ) :
    HasDerivAt (M.slot p k) (M.onsite p k t*M.doublet p k t) t := by
  have d:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (Flow.dy M.m (M.bare_cont p k) t)
  apply (((((hasDerivAt_id' t).const_mul M.m).neg).exp).mul d).congr_deriv
  simp [doublet,M.bare_real,Complex.re_ofReal_mul]
  ring

theorem doublet_d (p : M.Path) (k : Site) (t : ℝ) :
    HasDerivAt (M.doublet p k) (M.onsite p k t*M.slot p k t-2*M.m*M.doublet p k t) t := by
  have d:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (Flow.dx M.m (M.bare_cont p k) t)
  apply (((((hasDerivAt_id' t).const_mul M.m).neg).exp).mul d).congr_deriv
  simp [doublet,slot,M.bare_real,Complex.re_ofReal_mul]
  ring

def normalized (p : M.Path) (k : Site) : PairEvolution M.m M.T (M.onsite p k) where
  vacuum := M.slot p k
  pair := M.doublet p k
  vacuum_zero := by simp [slot,Flow.y_zero M.m (M.bare_cont p k)]
  pair_zero := by simp [doublet,Flow.x_zero M.m (M.bare_cont p k)]
  continuous_vacuum := (continuous_iff_continuousAt.mpr
    (fun t=>(M.slot_d p k t).continuousAt)).continuousOn
  continuous_pair := (continuous_iff_continuousAt.mpr
    (fun t=>(M.doublet_d p k t).continuousAt)).continuousOn
  deriv_vacuum t _ := M.slot_d p k t
  deriv_pair t _ := M.doublet_d p k t

theorem occupation (N : ℕ) (s : Finset Site) (p : M.Path) :
    let b := fun i : Fin N × ↥s=>M.onsite p i.2.val
    ∃ ψ : ℝ→((Fin N × ↥s)→Occupation)→ℝ,
      (∀ z, ψ 0 z = if z = fun _=>empty then 1 else 0) ∧
      (∀ z, ContinuousOn (fun t=>ψ t z) (Icc 0 M.T) ∧
        ∀ t ∈ Ioo 0 M.T, HasDerivAt (fun w=>ψ w z) (rate M.m b t (ψ t) z) t) ∧
      (ψ M.T (fun _=>empty):ℂ) = (∏ k∈s,M.factor p (fun _=>1) k)^N := by
  intro b
  let x:=fun i : Fin N × ↥s=> M.normalized p i.2.val
  refine ⟨amplitude x,tensor_initial x,tensor_evolution x,?_⟩
  simp only [amplitude,component,x,normalized,Fintype.prod_prod_type,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Complex.ofReal_pow,Complex.ofReal_prod,slot_eq]
  rw [Finset.prod_subtype s (fun _=>Iff.rfl)]

end Model

end UV.OpticalMoment
