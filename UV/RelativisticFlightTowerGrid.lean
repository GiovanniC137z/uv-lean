import UV.RelativisticFlightTowerKernel
import UV.EuclideanLatticeGaussianLimit

/-! Fundamental cells of a translated rectangular reciprocal lattice. No limiting constraint on aspect ratios or shifts. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
open UV.EuclideanLattice
variable {N:ℕ}
namespace Grid
variable {d:Fin N→ℝ} (hd:∀ i,0<d i) (y:UV.EuclideanLattice.Point N)

def point (d:Fin N→ℝ) (y:UV.EuclideanLattice.Point N) (j:UV.EuclideanLattice.Index N):UV.EuclideanLattice.Point N:=
  (WithLp.toLp 2 (fun i=>d i*(j i:ℝ)))+y
def tag (d:Fin N→ℝ) (y:UV.EuclideanLattice.Point N) (p:UV.EuclideanLattice.Point N):UV.EuclideanLattice.Index N:=fun i=>⌊(p i-y i)/d i⌋
def chosen (d:Fin N→ℝ) (y:UV.EuclideanLattice.Point N) (p:UV.EuclideanLattice.Point N):UV.EuclideanLattice.Point N:=point d y (tag d y p)

theorem tag_measurable (d:Fin N→ℝ) (y:UV.EuclideanLattice.Point N):Measurable (tag d y):=by
  apply measurable_pi_lambda
  intro i
  exact Int.measurable_floor.comp (((PiLp.continuous_apply 2 (fun _:Fin N=>ℝ) i).sub
    continuous_const).div_const _).measurable

theorem chosen_m (d:Fin N→ℝ) (y:UV.EuclideanLattice.Point N):Measurable (chosen d y):=
  (measurable_of_countable (point d y)).comp (tag_measurable d y)

include hd in
theorem near (p:UV.EuclideanLattice.Point N):‖p-chosen d y p‖≤∑ i,d i:=by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _=>(hd i).le)).mp
  rw [EuclideanSpace.norm_sq_eq]
  apply le_trans _ (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _=>(hd i).le))
  refine Finset.sum_le_sum fun i _=>pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have a:=(le_div_iff₀ (hd i)).mp (Int.floor_le ((p i-y i)/d i))
  have b:=(div_lt_iff₀ (hd i)).mp (Int.lt_floor_add_one ((p i-y i)/d i))
  change ‖p i-(d i*(⌊(p i-y i)/d i⌋:ℝ)+y i)‖≤_
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

include hd in
theorem accounted (F : UV.EuclideanLattice.Point N→ℝ) (hi : Integrable (fun p => F (chosen d y p))) :
    HasSum (fun j : UV.EuclideanLattice.Index N => (∏ i,d i)*F (point d y j)) (∫ p, F (chosen d y p)) := by
  let cell := fun j : UV.EuclideanLattice.Index N => (tag d y) ⁻¹' {j}
  have hm (j : UV.EuclideanLattice.Index N) : MeasurableSet (cell j) := (measurableSet_singleton j).preimage (tag_measurable d y)
  have hdj : Pairwise (fun i j => Disjoint (cell i) (cell j)) :=
    fun _ _ ne => disjoint_left.mpr (fun _ h h' => ne (h.symm.trans h'))
  have cover : ⋃ j : UV.EuclideanLattice.Index N, cell j = univ := eq_univ_of_forall fun p => mem_iUnion.mpr ⟨tag d y p,rfl⟩
  have volume_cell (j : UV.EuclideanLattice.Index N) : volume.real (cell j) = (∏ i,d i) := by
    let l := fun i => d i*(j i:ℝ)+y i
    let u := fun i => l i+d i
    let box := univ.pi fun i => Ico (l i) (u i)
    have id : cell j = WithLp.ofLp ⁻¹' box := by
      ext p
      change (fun i => ⌊(p i-y i)/d i⌋) = j ↔ ∀ i ∈ (univ : Set (Fin N)), p i ∈ Ico (l i) (u i)
      simp only [funext_iff,Int.floor_eq_iff,mem_univ,true_implies,mem_Ico,le_div_iff₀ (hd _),div_lt_iff₀ (hd _)]
      apply forall_congr'
      intro i
      dsimp [u,l]
      constructor <;> rintro ⟨h,l⟩ <;> constructor <;> linarith
    have hb : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    rw [id,Measure.real,(PiLp.volume_preserving_ofLp (Fin N)).measure_preimage hb.nullMeasurableSet]
    rw [Real.volume_pi_Ico_toReal (a:=l) (b:=u) (fun i => le_add_of_nonneg_right (hd i).le)]
    simp [u]
  have h := hasSum_integral_iUnion hm hdj hi.integrableOn
  rw [cover,setIntegral_univ] at h
  apply h.congr_fun
  intro j
  symm
  calc
    _ = ∫ _p in cell j, F (point d y j) := by
      apply setIntegral_congr_fun (hm j)
      intro p hp
      change F (point d y (tag d y p)) = _
      rw [show tag d y p = j from hp]
    _ = _ := by rw [setIntegral_const,smul_eq_mul,volume_cell]

end Grid
end Tower
end Model
end UV.OpticalMoment
