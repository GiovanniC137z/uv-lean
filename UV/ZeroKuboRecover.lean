import UV.ZeroKuboDiagonal
import UV.ZeroKuboUnwrap

/-! At every fixed period the normalized finite determinant tends to the ordinary source determinant. The mesh shift may change with the direction, background and mesh. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.CellSpectrum UV.BoundedHop UV.WilsonCharge FiniteHop Cells
variable {b : Frame} {a : ℝ} (hb : Spaced b) (ha : 0<a)
    (e m : ℝ) (F : Connection b)
    {I : ℕ → Type} [∀ n,Fintype (I n)] {ε : ℕ → ℝ}
    (P : ∀ n,Partition b (ε n) (I n)) (hε : Tendsto ε atTop (𝓝 0))
    (y : ℕ → V)

include hb hε
theorem recover_kernel (c : ℝ) (hc : 0<c) :
    ∀ᶠ n in atTop, ∀ x z,‖(step (P n) (y n) ha e F.A).val x z -
      (UV.BoundedHop.kernel b ha F.toField 0 e).val x z‖≤c := by
  have h (i j : Fin 4) : ∀ᶠ n in atTop,∀ p q : V × V,dist p q ≤ ε n →
      dist (endpointSpin b a e F.A p.1 p.2 (i,j))
        (endpointSpin b a e F.A q.1 q.2 (i,j)) < c := by
    obtain ⟨δ,hd,hh⟩ := Metric.uniformContinuous_iff.mp
      (uniform_entry hb ha e F.ha F.periodic i j) c hc
    filter_upwards [hε.eventually (gt_mem_nhds hd)] with n hn
    exact fun p q hp => hh (hp.trans_lt hn)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (h i))] with n hn
  intro x z
  obtain ⟨u,hu⟩ := sample_near (P n) (y n) x.1
  obtain ⟨v,hv⟩ := sample_near (P n) (y n) z.1
  have H := hn x.2 z.2 ((u:V)+x.1,(v:V)+z.1)
    (sample (P n) (y n) (shifted (P n) (y n) x.1),sample (P n) (y n) (shifted (P n) (y n) z.1))
    (show max _ _ ≤ ε n from max_le hu hv)
  dsimp only at H
  rw [cell_rebase F.periodic ha e,dist_comm,dist_eq_norm] at H
  rw [step_value]
  simp only [UV.BoundedHop.kernel,entry_zero b ha]
  exact H.le

variable [∀ n,DecidableEq (I n)]

theorem recover_det :
    Tendsto (fun n => (1+model (P n) (y n) e F.A a m).det)
      atTop (𝓝 (weightAt ha e m F:ℂ)) := by
  simp_rw [←step_det _ _ ha e m F,exact_weight ha e m F]
  exact restored_limit (spinVolume b) m (blockBasis (position b)) _ _
    (recover_kernel hb ha e F P hε y)

theorem recover_log :
    Tendsto (fun n => radial (model (P n) (y n) e F.A a m) 1)
      atTop (𝓝 (logAt ha e m F)) := by
  have h := (recover_det hb ha e m F P hε y).norm
  rw [Complex.norm_real,Real.norm_of_nonneg (weight_pos ha e m F).le] at h
  simpa only [radial,compressedPencil,Complex.ofReal_one,one_smul,logAt] using
    h.log (weight_pos ha e m F).ne'

end UV.SlabPhoton.Periodic
