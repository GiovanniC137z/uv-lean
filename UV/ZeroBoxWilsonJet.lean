import UV.CTFinishChains
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiating a translated Wilson mark introduces a unit-direction slot at zero transfer. Its extra chord coordinate integrates to one under the actual path law. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped SchwartzMap Matrix.Norms.L2Operator
variable {Q ι : Type*} [MeasurableSpace Q] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

theorem forget_fraction {n : ℕ} (f : (Fin n → ℝ) → Mat) :
    (∫ t : Fin (n+1) → ℝ,f (fun j => t j.succ) ∂twoBandPathFractions (n+1)) =
      ∫ t,f t ∂twoBandPathFractions n := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 1)
  haveI : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hp : MeasurePreserving e (twoBandPathFractions (n+1)) (μ.prod (twoBandPathFractions n)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) 0
  have hh := hp.integral_comp e.measurableEmbedding (fun y => f y.2)
  rw [integral_fun_snd,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hh
  refine Eq.trans ?_ hh
  apply integral_congr_ae
  filter_upwards with x
  change f _ = f (fun i => x ((0 : Fin (n+1)).succAbove i))
  simp

def more (w : RootWilsonRoute Q) (v : UnitVector Spatial) : RootWilsonRoute Q where
  order := w.order+1
  direction := Fin.cons v w.direction
  base := w.base
  photon := Fin.cons (fun _ => 0) w.photon
  base_measurable := w.base_measurable
  photon_measurable := by
    intro i
    cases i using Fin.cases with
    | zero => exact measurable_const
    | succ j => simpa only [Fin.cons_succ] using w.photon_measurable j

def jet (σ : 𝓢(Spatial,Matrix ι ι ℂ)) {n : ℕ} (u : Fin n → UnitVector Spatial)
    (x : Spatial) : Matrix ι ι ℂ :=
  iteratedFDeriv ℝ n (σ : Spatial → Matrix ι ι ℂ) x (fun i => (u i).val)

variable (f : 𝓢(Spatial,Matrix ι ι ℂ)) {n : ℕ}
  (u : Fin n → UnitVector Spatial) (v : UnitVector Spatial)

theorem jet_cont : Continuous (jet f u) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Spatial) Mat
    (fun i => (u i).val)).continuous.comp
      (f.smooth (n := (n:ℕ∞))).continuous_iteratedFDeriv'

theorem jet_bound (x : Spatial) : ‖jet f u x‖ ≤ SchwartzMap.seminorm ℝ 0 n f := by
  apply le_trans _ (f.norm_iteratedFDeriv_le_seminorm ℝ n x)
  simpa only [fun i => (u i).property,Finset.prod_const_one,mul_one] using
    (iteratedFDeriv ℝ n f x).le_opNorm (fun i => (u i).val)

theorem jet_step (x : Spatial) (t : ℝ) :
    HasDerivAt (fun s : ℝ => jet f u (x+s • v.val))
      (jet f (Fin.cons v u) (x+t • v.val)) t := by
  let D := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Spatial) Mat
    (fun i => (u i).val)
  have hd := (f.smooth (n+1)).differentiable_iteratedFDeriv (m:=n)
    (by exact_mod_cast Nat.lt_succ_self n)
  have hp : HasDerivAt (fun s : ℝ => x+s • v.val) v.val t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const v.val).const_add x
  have hh := D.hasFDerivAt.comp_hasDerivAt t
    ((hd (x+t • v.val)).hasFDerivAt.comp_hasDerivAt t hp)
  have he : jet f (Fin.cons v u) (x+t • v.val) =
      D (fderiv ℝ (iteratedFDeriv ℝ n f) (x+t • v.val) v.val) := by
    rw [jet,iteratedFDeriv_succ_apply_left,Fin.cons_zero]
    rfl
  rw [he]
  exact hh

theorem more_eq (w : RootWilsonRoute Q) (s : Q) (x : Spatial) :
    (more w v).value f s x =
      ∫ t,jet f (Fin.cons v w.direction)
        (x+(w.base s+∑ j,t j • w.photon j s)) ∂twoBandPathFractions w.order := by
  rw [←forget_fraction]
  unfold RootWilsonRoute.value gradedWilsonMark
  apply integral_congr_ae
  filter_upwards with t
  simp [more,Fin.sum_univ_succ,jet]

end UV.BoxLimit