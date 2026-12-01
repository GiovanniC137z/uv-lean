import UV.HeatLinkSoftNovSewing
import UV.HeatLinkRoutedWords
import UV.ContinueWilsonOpenChain
import UV.ContinueWilsonHardPhoton

/-! Continuum open heat-link chains. Each end is an actual square-integrable
spinor packet. Routed shifts are measurable four-momenta in a common
orthonormal sector chart, with fixed unit directions at the contacts. -/
noncomputable section
namespace UV.HeatLinkMarks
open MeasureTheory Real Filter UV.SectorPlane
open scoped Matrix.Norms.L2Operator

local instance softOpenMatrixMeasurable : MeasurableSpace DiracMatrix := borel _
local instance softOpenMatrixBorel : BorelSpace DiracMatrix := ⟨rfl⟩

private theorem propagator_measurable {m : ℝ} (hm : 0<m) (σ : ℝ) :
    Measurable (propagator m σ) := by
  let q := fun k : OSFourSpace => exp (-(σ^2*‖k‖^2)) • k
  have hq : Measurable q :=
    ((measurable_const.mul (measurable_norm.pow_const (2:ℕ))).neg.exp).smul measurable_id
  have hN : Continuous (freeDiracNumerator m) := by
    unfold freeDiracNumerator diracSlash
    apply Continuous.add _ continuous_const
    apply continuous_const.smul
    apply continuous_finset_sum
    intro j _
    exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous).smul continuous_const
  have he (k) : propagator m σ k = freeDiracPropagator m (q k) := by
    simpa only [propagator,q,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map] using
      (locked_free_inverse hm σ (UV.HeatMaxwell.heatSectorCoordinates.symm k)).1
  change Measurable (fun k => propagator m σ k)
  simp_rw [he,freeDiracPropagator]
  exact (Complex.continuous_ofReal.measurable.comp ((hq.norm.pow_const 2).add_const (m^2))).inv.smul
    (hN.measurable.comp hq)

variable {Z : Type*} [MeasurableSpace Z]

/-- Routing data for one finite ordered chain. The final free inverse is
retained, including in the case of zero marked contacts. -/
structure OpenHeatRoute (Z : Type*) [MeasurableSpace Z] {l : ℕ} (n : Fin l → ℕ) where
  directions : (i : Fin l) → Fin (n i+1) → UnitVector OSFourSpace
  incoming : Fin l → Z → OSFourSpace
  transfers : (i : Fin l) → Fin (n i+1) → Z → OSFourSpace
  last : Z → OSFourSpace
  total : Z → OSFourSpace
  incoming_measurable : ∀ i, Measurable (incoming i)
  transfers_measurable : ∀ i j, Measurable (transfers i j)
  last_measurable : Measurable last
  total_measurable : Measurable total

variable {l : ℕ} {n : Fin l → ℕ}
def OpenHeatRoute.vertex (R : OpenHeatRoute Z n) (z : Z) (i : Fin l) : Vertex (n i) :=
  ⟨R.directions i, fun j => R.transfers i j z, R.incoming i z⟩

def OpenHeatRoute.word (R : OpenHeatRoute Z n) (m σ : ℝ) (z : Z) (k : OSFourSpace) :=
  chain (R.vertex z) m σ k * propagator m σ (k+R.last z)

theorem OpenHeatRoute.word_measurable (R : OpenHeatRoute Z n) {m : ℝ} (hm : 0<m) (σ : ℝ) :
    Measurable (fun x : Z × OSFourSpace => R.word m σ x.1 x.2) := by
  have hinv := propagator_measurable hm σ
  have hb (i : Fin l) : Measurable (fun x : Z × OSFourSpace => (R.vertex x.1 i).block m σ x.2) := by
    apply ((hinv.comp (measurable_snd.add ((R.incoming_measurable i).comp measurable_fst))).mul ?_)
    let f := fun t : (Z × OSFourSpace) × (Fin (n i+1) → ℝ) =>
      mark σ (R.directions i) (t.1.2 + (R.incoming i t.1.1 + ∑ j,t.2 j • R.transfers i j t.1.1))
    have h : Measurable f := by
      have hsum : Measurable (fun t : (Z × OSFourSpace) × (Fin (n i+1) → ℝ) =>
          ∑ j,t.2 j • R.transfers i j t.1.1) := Finset.measurable_sum Finset.univ (fun j _ =>
        ((measurable_pi_apply j).comp measurable_snd).smul ((R.transfers_measurable i j).comp
          (measurable_fst.comp measurable_fst)))
      exact (mark_continuous σ (R.directions i)).measurable.comp
        ((measurable_snd.comp measurable_fst).add (((R.incoming_measurable i).comp
          (measurable_fst.comp measurable_fst)).add hsum))
    exact h.stronglyMeasurable.integral_prod_right' (ν:=twoBandPathFractions (n i+1)) |>.measurable
  have hlist (js : List (Fin l)) : Measurable (fun x : Z × OSFourSpace =>
      (js.map (fun i => (R.vertex x.1 i).block m σ x.2)).prod) := by
    induction js with
    | nil => exact measurable_const
    | cons i js ih => exact (hb i).mul ih
  have hc : Measurable (fun x : Z × OSFourSpace => chain (R.vertex x.1) m σ x.2) := by
    simpa only [chain,normalOrderedWord,List.map_ofFn,Function.comp_def] using hlist (List.ofFn fun i : Fin l => i)
  exact hc.mul (hinv.comp (measurable_snd.add (R.last_measurable.comp measurable_fst)))

/-- Hölder at the translated packet momenta gives the homogeneous
product of the two L² norms, uniformly even at exceptional transfer. -/
theorem packet_pair_l2 (φ ψ : WilsonPacket) (Q : OSFourSpace) {A : OSFourSpace → DiracMatrix}
    (hA : Measurable A) {M : ℝ} (hM : 0≤M) (hb : ∀ k, ‖A k‖≤M) :
    let F := fun k => wilsonPacketPair φ ψ k Q (A k)
    Integrable F ∧ (∫ k, ‖F k‖) ≤ M*(sqrt φ.cost*sqrt ψ.cost) := by
  intro F
  have hi := (wilson_open_word_integral φ ψ hA Q hb).1
  let f := fun k => ‖φ.value (k+Q)‖
  let g := fun k => ‖ψ.value k‖
  have mp := measurePreserving_add_right (volume : Measure OSFourSpace) Q
  have hf : MemLp f 2 volume := φ.square.norm.comp_measurePreserving mp
  have hg : MemLp g 2 volume := ψ.square.norm
  have fg := hf.integrable_mul hg
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=f) (g:=g) (ae_of_all volume fun _ => norm_nonneg _) (ae_of_all volume fun _ => norm_nonneg _)
    (by simpa using hf) (by simpa using hg)
  have hs : (∫ k,f k^2) = φ.cost := mp.integral_comp (Homeomorph.addRight Q).measurableEmbedding (fun k => ‖φ.value k‖^2)
  have ht : (∫ k,g k^2) = ψ.cost := rfl
  have hcs : (∫ k,f k*g k) ≤ sqrt φ.cost*sqrt ψ.cost := by
    simpa only [Real.rpow_two,←Real.sqrt_eq_rpow,hs,ht] using hc
  have hpt (k) : ‖F k‖ ≤ M*(f k*g k) := by
    apply (norm_inner_le_norm (𝕜:=ℂ) _ _).trans
    have h := (Matrix.l2_opNorm_mulVec (A k) (ψ.value k)).trans
      (mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by dsimp [f,g]; ring)
  refine ⟨hi,(integral_mono hi.norm (fg.const_mul M) hpt).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hcs hM

/-- An arbitrary finite family of physical open heat-link words can share
the same photon and closed-component variables. Every endpoint momentum
is integrated. The bound retains the product of the L² packet norms. -/
theorem open_heat_chains_sewing {V : Type*} [Fintype V] (l : V → ℕ) (n : (v : V) → Fin (l v) → ℕ)
    {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) :
    ∃ K : V → ℝ, (∀ v, 0≤K v) ∧
    ∀ (μ : Measure Z) [SFinite μ] (w : Z → ℂ), Measurable w → Integrable w μ →
    ∀ (R : (v : V) → OpenHeatRoute Z (n v)) (φ ψ : V → WilsonPacket),
      let F := fun v z k => wilsonPacketPair (φ v) (ψ v) k ((R v).total z) ((R v).word m σ z k)
      let ν := Measure.pi (fun _ : V => (volume : Measure OSFourSpace))
      Integrable (wilsonJointFactors w F) (μ.prod ν) ∧
      (∫ t, ‖wilsonJointFactors w F t‖ ∂μ.prod ν) ≤ (∫ z, ‖w z‖ ∂μ) *
        ∏ v, K v*(sqrt (φ v).cost*sqrt (ψ v).cost) := by
  let b : NormalReciprocalBasis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  choose C hC hword using fun v => chain_uniform b hm (n v)
  let K := fun v => C v*σ^(∑ i,n v i)*m⁻¹
  have hK (v) : 0≤K v := mul_nonneg (mul_nonneg (hC v) (pow_nonneg hσ.le _)) (inv_nonneg.mpr hm.le)
  refine ⟨K,hK,?_⟩
  intro μ _ w hmw hw R φ ψ F ν
  have hb (v z k) : ‖(R v).word m σ z k‖ ≤ K v :=
    (norm_mul_le ..).trans (mul_le_mul (hword v σ hσ _ _) (propagator_norm hm σ _)
      (norm_nonneg _) (mul_nonneg (hC v) (pow_nonneg hσ.le _)))
  have h (v z) := packet_pair_l2 (φ v) (ψ v) ((R v).total z)
    (((R v).word_measurable hm σ).comp (measurable_const.prodMk measurable_id)) (hK v) (hb v z)
  exact wilson_joint_factors_bound μ hmw hw
    (fun v => wilson_packet_pair_measurable (φ v) (ψ v) measurable_snd
      ((R v).total_measurable.comp measurable_fst) ((R v).word_measurable hm σ))
    (fun v z => (h v z).1) _ (fun v z => (h v z).2)

/-- Each free photon carries the actual transverse projector between
unit polarizations and a harmonic multiplier at both ends. -/
def openPhotonWeight {h : ℕ} (a : ℝ) (u v : Fin h → UnitVector OSFourSpace)
    (p : Fin h → OSFourSpace) : ℂ :=
  ∏ i, ((wilsonTransverseEntry (u i) (v i) (p i)*photon a (p i) : ℝ) : ℂ)

theorem open_photon_weight_integrable {h : ℕ} {a : ℝ} (ha : 0<a) (u v : Fin h → UnitVector OSFourSpace) :
    Measurable (openPhotonWeight a u v) ∧ Integrable (openPhotonWeight a u v) := by
  have hmeas : Measurable (photon a) := by unfold photon; fun_prop
  have hp (p) : 0≤photon a p := div_nonneg (exp_pos _).le (sq_nonneg _)
  have hproj (i : Fin h) := wilson_transverse_entry_measurable (u i) (v i)
  have hfac (i : Fin h) : Integrable (fun p => ((wilsonTransverseEntry (u i) (v i) p*photon a p : ℝ) : ℂ)) := by
    apply (continuum_soft_edge_budgets ha).1.mono'
      (Complex.continuous_ofReal.measurable.comp ((hproj i).mul hmeas)).aestronglyMeasurable
    apply ae_of_all _ fun p => ?_
    simp only [Function.comp_apply]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp p)]
    exact mul_le_of_le_one_left (hp p) (wilson_transverse_entry_bound ..)
  exact ⟨Finset.measurable_prod _ (fun i _ => (Complex.continuous_ofReal.measurable.comp
    ((hproj i).mul hmeas)).comp (measurable_pi_apply i)),Integrable.fintype_prod hfac⟩

/-- Continuum sector of the common-sink corollary with no closed charged
loops: any finite photon sewing of the open chains, including coincident
contacts and self-contractions. All photon momenta are independent after
the open endpoints are smeared. -/
theorem open_only_graph_integrable {V : Type*} [Fintype V] {h : ℕ} (l : V → ℕ)
    (n : (v : V) → Fin (l v) → ℕ) {m σ a : ℝ} (hm : 0<m) (hσ : 0<σ) (ha : 0<a)
    (u v : Fin h → UnitVector OSFourSpace) (R : (j : V) → OpenHeatRoute (Fin h → OSFourSpace) (n j))
    (φ ψ : V → WilsonPacket) :
    Integrable (wilsonJointFactors (openPhotonWeight a u v) (fun j z k =>
      wilsonPacketPair (φ j) (ψ j) k ((R j).total z) ((R j).word m σ z k))) := by
  obtain ⟨_,_,H⟩ := open_heat_chains_sewing (Z:=Fin h → OSFourSpace) l n hm hσ
  obtain ⟨hmw,hw⟩ := open_photon_weight_integrable ha u v
  exact (H volume _ hmw hw R φ ψ).1

end UV.HeatLinkMarks
