import UV.ParityAnalyticOptical

/-! Bare ultraviolet divergence for the parity-even determinant,
conditional on the signed mass pole and physical optical test. The
coefficient of the lower logarithm comes from the rank of the
normalized pole, even if the remaining flavors have no mass atom. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open UV.SectorPlane
open scoped RealInnerProductSpace
variable {n r : ℕ} {G : Covariance n} {a m : ℝ}

theorem determinant_obstruction (hg : Holomorphic G)
    (A : Atom G m r) (hm : 0<m) (hr : 1≤r) (ha : 0<a)
    (f : ℝ → ℂ) (h : Inclusive A a f)
    (Q : ScalarMomentum) (hq : Q≠0) (u : UnitVector ScalarMomentum) (hQ : ⟪u.val,Q⟫=0) :
    (∀ e>0,IntegrableOn (determinantHeat G Q u) (Ioi e)) ∧
    (∃ C : ℝ,∀ R≥4*m^2,
      (r:ℝ)/(12*Real.pi^2)*Real.log (R/(4*m^2))-C≤detector G Q u (R⁻¹)) ∧
    (∀ e>0,e≤1 → |detector G Q u e|≤
      (n:ℝ)/(2*Real.pi^2)*Real.log (e⁻¹)+|detector G Q u 1|) ∧
    Tendsto (detector G Q u) (𝓝[>] 0) atTop ∧
    (∀ z : ℂ,z≠0 → Tendsto (fun e => ‖z‖^2*detector G Q u e) (𝓝[>] 0) atTop) ∧
    (∀ e,‖(0:ℂ)‖^2*detector G Q u e=0) := by
  have hx := sq_pos_of_pos (norm_pos_iff.mpr hq)
  obtain ⟨_,⟨C,hc⟩,hu,hd,_,_⟩ := optical_log A hm hr f (optical_of_physical hg ha h) hx
  have hv := fun {e} (he : 0<e) => detector_value G Q u hq hQ he
  have ht : Tendsto (detector G Q u) (𝓝[>] 0) atTop := by
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (hv he).2.symm
  refine ⟨fun _ he => (hv he).1,⟨C,?_⟩,?_,ht,
    fun z hz => ht.const_mul_atTop (sq_pos_of_pos (norm_pos_iff.mpr hz)),by simp⟩
  · intro R hR
    rw [(hv (inv_pos.mpr ((show 0<4*m^2 by positivity).trans_le hR))).2]
    exact hc R hR
  intro e he h1
  rw [(hv he).2,(hv zero_lt_one).2]
  exact hu e he h1

end UV.ParityFinish
