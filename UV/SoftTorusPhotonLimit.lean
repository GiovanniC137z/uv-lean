import UV.SoftTorusChordGrid
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Simultaneous mesh and soft limits for the photon part. No individual
divided vertex limit is assumed. The lattice sum tracks the continuum
integral at the *moving* external momentum. -/
noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.EuclideanLattice
open scoped Classical Topology
namespace UV.HeatLinkMarks.HeatSewing
open Soft
variable {h t : ℕ} {V : Type} [DecidableEq V] [Fintype V]
variable (G : HeatSewing h t V (Fin 2)) {a m : ℝ}

def divided (a m e : ℝ) (U : Tests h t (Fin 2)) (k : K) (tree : Fin t → Chord h → K)
    (z : Chord h) := G.sewn a m e U ![k,-k] tree z / (‖k‖^2:ℂ)

theorem divided_envelope (ha : 0<a) (hm : 0<m) (e : ℝ) :
    ∃ B : ℝ, 0≤B ∧ ∀ (U : Tests h t (Fin 2)) (k : K) (tree : Fin t → Chord h → K)
      (z : Chord h), ‖G.divided a m e U k tree z‖ ≤ B*env a z := by
  obtain ⟨C,hC,H⟩ := G.vertex_bounds ha hm
  let D (v : V) := C v * |e|^(G.r v)
  have hd (v) : 0≤D v := mul_nonneg (hC v) (by positivity)
  have hh := Finset.prod_nonneg (s:=Finset.univ) (fun v _ => hd v)
  refine ⟨_,hh,fun U k tree z => ?_⟩
  have hg : 0≤env a z := Finset.prod_nonneg fun _ _ => (exp_pos _).le
  by_cases hk : k = 0
  · simp only [divided,hk,norm_zero,Complex.ofReal_zero,zero_pow (by decide : 2≠0),div_zero,norm_zero]
    exact mul_nonneg hh hg
  rw [divided,norm_div,norm_pow,Complex.norm_real,norm_norm,div_le_iff₀ (by positivity)]
  apply (closed_sewing_pointwise a G.src G.dst G.ext U.left U.right (flow tree z) ![k,-k] _ D hd
    (H e U ![k,-k] tree z)).trans
  have hp : (∏ i : Fin 2,softLeg a (![k,-k] i)) ≤ ‖k‖^2 := by
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,pow_two]
    exact mul_le_mul (softLeg_le_norm ha k) ((softLeg_le_norm ha (-k)).trans_eq (norm_neg k))
      (mul_nonneg (exp_pos _).le (w_nn _)) (norm_nonneg _)
  rw [Fintype.prod_sum_type]
  have hu : (∏ i : Fin t,exp (-(2*a*‖flow tree z (.inr i)‖))) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => (exp_pos _).le) fun _ _ => exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (mul_nonneg (by positivity) (norm_nonneg _)))
  have hl : 0 ≤ ∏ i : Fin h,exp (-(2*a*‖flow tree z (.inl i)‖)) := hg
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hp hh)
    (mul_le_of_le_one_right hl hu) (mul_nonneg hl (Finset.prod_nonneg fun _ _ => (exp_pos _).le)) (mul_nonneg hh (sq_nonneg _))).trans
  rw [mul_right_comm]
  exact le_rfl

private theorem null_kernel {L : Chord h →L[ℝ] K} (hL : L≠0) :
    ∀ᵐ z ∂volume,L z ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_submodule volume (LinearMap.ker L.toLinearMap)
    (fun he => hL (by apply ContinuousLinearMap.ext; intro x; exact LinearMap.mem_ker.mp (show x∈LinearMap.ker L.toLinearMap by rw [he]; exact Submodule.mem_top)))

def route (L : Fin t → Chord h →L[ℝ] K) (δ : Fin t → K) (i : Fin t) (z : Chord h) := L i z + δ i

private theorem proper_limit (L : Fin t → Chord h →L[ℝ] K) (hL : ∀ i,L i≠0) :
    ∀ᵐ z ∂volume,∀ i,flow (route L 0) z i ≠ 0 := by
  apply eventually_all.mpr
  intro i
  cases i with
  | inl i =>
    have hp : ∀ᵐ x : K ∂volume,x ≠ 0 := by simp [ae_iff]
    exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin h => (volume : Measure K)) (i:=i)).eventually hp
  | inr i => simpa [flow,route] using null_kernel (hL i)

private theorem routed_limit (L : Fin t → Chord h →L[ℝ] K) {δ : ℕ → Fin t → K}
    (hδ : Tendsto δ atTop (𝓝 0)) {y : ℕ → Chord h} {z : Chord h} (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => flow (route L (δ n)) (y n)) atTop (𝓝 (flow (route L 0) z)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  cases i with
  | inl i => exact tendsto_pi_nhds.mp hy i
  | inr i => exact ((L i).continuous.continuousAt.tendsto.comp hy).add (tendsto_pi_nhds.mp hδ i)

private theorem grid_tracking (ha : 0<a) (d : ℕ → ℝ) (hd : ∀ n,0<d n)
    (hu : ∀ n,d n≤1) (F : ℕ → Chord h → ℂ) (hf : ∀ n,Measurable (F n))
    {B : ℝ} (hb : 0≤B) (H : ∀ n z,‖F n z‖ ≤ B*env a z)
    (ht : ∀ᵐ z ∂volume,Tendsto (fun n => F n (sample (d n) z) - F n z) atTop (𝓝 0)) :
    Tendsto (fun n => (∑' j : Modes h, ((d n)^4)^h • F n (grid (d n) j)) - ∫ z,F n z)
      atTop (𝓝 0) := by
  let g := fun z : Chord h => (B*exp (10*a)^h)*env a z
  let f := fun n z => F n (sample (d n) z)
  have hi := (env_int h ha).const_mul B
  have hj : Integrable g := (env_int h ha).const_mul _
  have hs (n) : Measurable (f n) := (hf n).comp (sample_measurable _)
  have he (n z) : ‖f n z‖ ≤ g z := by
    apply (H n _).trans
    unfold g
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (env_sample ha (hd n) (hu n) z) hb
  have hfi (n) := hj.mono' (hs n).aestronglyMeasurable (ae_of_all _ (he n))
  have hFi (n) := hi.mono' (hf n).aestronglyMeasurable (ae_of_all _ (H n))
  have hlim := tendsto_integral_of_dominated_convergence (fun z => g z+B*env a z)
    (F:=fun n z => f n z-F n z) (f:=fun _ => 0) (fun n => ((hs n).sub (hf n)).aestronglyMeasurable)
    (hj.add hi) (fun n => ae_of_all _ fun z => (norm_sub_le ..).trans (add_le_add (he n z) (H n z))) ht
  rw [integral_zero] at hlim
  apply hlim.congr
  intro n
  rw [integral_sub (hfi n) (hFi n),(chord_grid_sum (hd n) (F n) (hfi n)).tsum_eq]

/-- Normalized photon sums with continuum charged vertices track the
moving continuum integral. Each tree edge has a nonzero chord coefficient
in a proper graph. The result allows the first lattice mode and densities
with no separately known limit at zero transfer. -/
theorem divided_continuum_grid_error (ha : 0<a) (hm : 0<m) (e : ℝ)
    (U : Tests h t (Fin 2)) (k : ℕ → K) (hk : Tendsto k atTop (𝓝 0))
    (d : ℕ → ℝ) (hd : ∀ n,0<d n) (hu : ∀ n,d n≤1) (mesh : Tendsto d atTop (𝓝 0))
    (L : Fin t → Chord h →L[ℝ] K) (hL : ∀ i,L i ≠ 0)
    (δ : ℕ → Fin t → K) (hδ : Tendsto δ atTop (𝓝 0)) :
    let F := fun n => G.divided a m e U (k n) (route L (δ n))
    Tendsto (fun n => (∑' j : Modes h, ((d n)^4)^h • F n (grid (d n) j)) - ∫ z,F n z)
      atTop (𝓝 0) := by
  intro F
  obtain ⟨B,hB,H⟩ := G.divided_envelope ha hm e
  refine grid_tracking ha d hd hu F ?_ hB (fun n z => H U _ _ z) ?_
  · intro n
    have ht (i) : Measurable (route L (δ n) i) := (L i).continuous.measurable.add_const _
    have hq (i) : Measurable (fun z => flow (route L (δ n)) z i) := by
      cases i with
      | inl i => exact measurable_pi_apply i
      | inr i => exact ht i
    apply Measurable.div_const
    apply Measurable.mul
    · exact Finset.measurable_prod _ (fun i _ => Complex.continuous_ofReal.measurable.comp
        (((wilson_transverse_entry_measurable (U.left i) (U.right i)).comp (hq i)).div ((hq i).norm.pow_const 2)))
    · exact Finset.measurable_prod _ (fun v _ => G.measurable_vertex ha hm e U _ _ ht v)
  · filter_upwards [proper_limit L hL] with z hz
    have h := G.divided_graph_tracking ha hm e U k hk _ _ _
      (routed_limit L hδ (sample_limit d hd mesh z)) (routed_limit L hδ tendsto_const_nhds) hz
    simp only [sub_div] at h
    exact h

end UV.HeatLinkMarks.HeatSewing
