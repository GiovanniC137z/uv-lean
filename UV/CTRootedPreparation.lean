import UV.CTRootedVacuum
import UV.ContinueTwoBandGradedPairs

/-! Long on-site preparation in every massive spectral direction.
Instead of appealing to a diagonalization of pairs, the anticommutator
of the Hamiltonian and the grading gives the initial vector directly.
The proof includes repeated eigenvalues and zero hopping modes. -/

noncomputable section
open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

namespace UV.SectorPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The energy shift removes the harmless growing scalar of the pulse.
For the filled band both H and β below are the negatives of their
physical values. -/
theorem ct_onsite_pulse (H B : V →L[ℝ] V) {m d : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hb : ∀ x, B (B x) = x) (hanti : ∀ x, H (B x) + B (H x) = (2*m) • x)
    (v : V) (hv : v ≠ 0) (he : H v = d • v) :
    ∃ p : ℝ → V, B (p 0) = p 0 ∧ p 0 ≠ 0 ∧
      (∀ t, HasDerivAt p (H (p t) - d • p t) t) ∧
      (∀ t, H (p t - v) = (-d) • (p t - v)) ∧ Tendsto p atTop (𝓝 v) := by
  let c := m/d
  have hc : 0 < 1+c := by unfold c; positivity
  have hcd : d*c = m := by unfold c; field_simp
  let z := (1+c)⁻¹ • (v+B v)
  have hbz : B z = z := by rw [show B z = _ from map_smul B (1+c)⁻¹ (v+B v),map_add,hb,add_comm (B v) v]
  have ha : H (B v) = (2*m) • v - d • B v := by
    have h := hanti v
    rw [he,map_smul] at h
    exact eq_sub_of_add_eq h
  have hz : H z + d • z = (2*d) • v := by
    apply (smul_right_injective V hc.ne')
    dsimp only
    unfold z
    rw [smul_add,map_smul,map_add,he,ha,smul_inv_smul₀ hc.ne',smul_comm (1+c) d,
      smul_inv_smul₀ hc.ne',smul_smul]
    rw [show (1+c)*(2*d) = 2*d+2*m by linear_combination 2*hcd]
    module
  have hnz : z ≠ 0 := by
    intro hz0
    have hne := smul_ne_zero (by positivity : 2*d ≠ 0) hv
    apply hne
    rw [←hz,hz0,map_zero,smul_zero,add_zero]
  let w := z-v
  have hw : H w = (-d) • w := by
    unfold w
    rw [map_sub,he,eq_sub_of_add_eq hz]
    module
  let p := fun t : ℝ => v + Real.exp (-(2*d)*t) • w
  have hp : p 0 = z := by simp [p,w]
  refine ⟨p,hp ▸ ?_,?_,?_,?_,?_⟩
  · exact hbz
  · rw [hp]; exact hnz
  · intro t
    have hd' : HasDerivAt (fun s : ℝ => -(2*d)*s) (-(2*d)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(2*d))
    convert (hd'.exp.smul_const w).const_add v using 1
    unfold p
    rw [map_add,map_smul,he,hw]
    module
  · intro t
    change H (v + Real.exp (-(2*d)*t) • w - v) = (-d) • (v + Real.exp (-(2*d)*t) • w - v)
    rw [add_sub_cancel_left,map_smul,hw,smul_comm]
  · have h : Tendsto (fun t : ℝ => Real.exp (-(2*d)*t)) atTop (𝓝 0) := by
      simpa only [neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < 2*d))
    simpa only [zero_smul,add_zero] using (tendsto_const_nhds (x := v)).add (h.smul_const w)

namespace GradedHopping

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "slotOp" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)
local notation "Slot" => EuclideanSpace ℂ ι

theorem grading_anticommutator (A : GradedHopping ι) (m : ℝ) (x : Slot) :
    slotOp (A.hamiltonian m) (slotOp A.beta x) + slotOp A.beta (slotOp (A.hamiltonian m) x) =
      (2*m) • x := by
  have he : A.hamiltonian m * A.beta + A.beta * A.hamiltonian m =
      ((2*m:ℝ):ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [hamiltonian,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,A.involution,A.odd,
      Complex.ofReal_mul,Complex.ofReal_ofNat]
    module
  change (slotOp (A.hamiltonian m)*slotOp A.beta + slotOp A.beta * slotOp (A.hamiltonian m)) x = _
  rw [←map_mul,←map_mul,←map_add,he,map_smul,map_one,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,Complex.coe_smul]

def energySign (e : ℝ) : ℝ := if 0 < e then 1 else -1

theorem prepared_direction (A : GradedHopping ι) {m : ℝ} (hm : 0<m) (j : ι) :
    let h := A.hamiltonian_hermitian m
    let σ := energySign (h.eigenvalues j)
    ∃ p : ℝ → Slot, slotOp A.beta (p 0) = σ • p 0 ∧ p 0 ≠ 0 ∧
      (∀ t, HasDerivAt p (σ • slotOp (A.hamiltonian m) (p t) - |h.eigenvalues j| • p t) t) ∧
      (∀ t, σ • slotOp (A.hamiltonian m) (p t - h.eigenvectorBasis j) =
        (-|h.eigenvalues j|) • (p t - h.eigenvectorBasis j)) ∧
      Tendsto p atTop (𝓝 (h.eigenvectorBasis j)) := by
  intro h σ
  let e := h.eigenvalues j
  let v := h.eigenvectorBasis j
  let L := (slotOp (A.hamiltonian m)).restrictScalars ℝ
  let B := (slotOp A.beta).restrictScalars ℝ
  have hσ : σ*σ=1 := by unfold σ energySign; split <;> norm_num
  have hs : σ*e = |e| := by
    change energySign e * e = _
    unfold energySign
    split
    · rename_i hp; rw [abs_of_pos hp,one_mul]
    · rename_i hn; rw [abs_of_nonpos (le_of_not_gt hn),neg_one_mul]
  have hv : v ≠ 0 := h.eigenvectorBasis.orthonormal.ne_zero j
  have he : L v = e • v := by
    apply WithLp.ofLp_injective
    exact h.mulVec_eigenvectorBasis j
  have hB : ∀ x, (σ • B) ((σ • B) x) = x := by
    intro x
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,smul_smul,hσ,one_smul]
    exact A.beta_twice _
  have ha : ∀ x, (σ • L) ((σ • B) x) + (σ • B) ((σ • L) x) = (2*m) • x := by
    intro x
    simp only [ContinuousLinearMap.smul_apply,map_smul,smul_smul,hσ,one_smul]
    exact A.grading_anticommutator m x
  have hev : (σ • L) v = |e| • v := by rw [ContinuousLinearMap.smul_apply,he,smul_smul,hs]
  obtain ⟨p,hp,hz,hd,hw,ht⟩ := ct_onsite_pulse _ _ hm (hm.trans_le (A.vacuum_gap hm j)) hB ha v hv hev
  refine ⟨p,?_,hz,hd,hw,ht⟩
  change B (p 0) = _
  have ht' := congrArg (fun y => σ • y) hp
  simpa only [ContinuousLinearMap.smul_apply,smul_smul,hσ,one_smul] using ht'

end GradedHopping
end UV.SectorPlane
