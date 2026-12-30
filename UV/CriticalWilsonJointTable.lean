import UV.CriticalWilsonJointKernel
import UV.ZeroWindowLimit
import UV.ZeroProbeRate

/-! Simultaneous convergence of the marked Wilson matrices at every fixed real charge. The finite border carrying the open probes stays in place. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Simultaneous

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.WilsonCharge UV.BoundedHop
variable {X I J : Type} [MeasurableSpace X] [Countable I] {L : Filter J}

open UV.CellSpectrum UV.RelativeSoft UV.ChargeGrowth
variable (G : J → UV.BoundedHop.Field) (F : UV.BoundedHop.Field)
    (hb : ∀ i, (G i).M ≤ F.M)
    (h : ∀ x, Tendsto (fun i => (G i).A x) L (𝓝 (F.A x)))
    (D : ChordFrame) {σ : ℝ} (hs : 0 < σ)
    {n : ℕ} (v w : Fin n → Fiber D 4) (m : ℝ)

include hb h

theorem table_truncation [L.IsCountablyGenerated] (k : ℕ) (e : ℝ) :
    Tendsto (fun i => jetTable D.basis hs (G i) (spinBasis D 4) m k e)
      L (𝓝 (jetTable D.basis hs F (spinBasis D 4) m k e)) := by
  have hh := table_converges (L:=L) (spinVolume D.basis) (spinBasis D 4)
    (fun i => UV.BoundedHop.kernel D.basis hs (G i) k e) (UV.BoundedHop.kernel D.basis hs F k e)
    (C:=F.M^k * UV.BoundedHop.cost D.basis hs k)
    (fun i => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (G i).hm (hb i) k)
      (cost_nonneg _ _ _))
    (fun x y => endpoint_limit G F hb h D.basis hs k e x.1 y.1 x.2 y.2)
  exact tendsto_const_nhds.prodMk_nhds (hh.const_smul (m:ℂ)⁻¹)

theorem bordered_truncation [L.IsCountablyGenerated] (k : ℕ) (e : ℝ) :
    Tendsto (fun i => iteratedDeriv k (jointTable D hs (G i) v w m) e)
      L (𝓝 (iteratedDeriv k (jointTable D hs F v w m) e)) := by
  let A := extendTable WholeIndex (Fin n)
  have he (P : UV.BoundedHop.Field) : jointTable D hs P v w m =
      fun t => constantBorder D v w m + A (jetTable D.basis hs P (spinBasis D 4) m 0 t) :=
    funext (joint_affine D hs id v w m P)
  simp_rw [he]
  have hl := (A.continuous.tendsto _).comp (table_truncation G F hb h D hs m k e)
  cases k with
  | zero => exact hl.const_add _
  | succ j =>
    have hc (P : UV.BoundedHop.Field) :
        iteratedDeriv (j+1) (fun t => constantBorder D v w m +
          A (jetTable D.basis hs P (spinBasis D 4) m 0 t)) e =
        A (jetTable D.basis hs P (spinBasis D 4) m (j+1) e) := by
      rw [iteratedDeriv_const_add (Nat.succ_pos _)]
      change iteratedDeriv (j+1) (A ∘ jetTable D.basis hs P (spinBasis D 4) m 0) e = _
      have hm := table_smooth D.basis hs P (spinBasis D 4) m
      rw [linear_derivative A hm.1,hm.2]
    simp_rw [hc]
    exact hl

end UV.CriticalWilson.Simultaneous
