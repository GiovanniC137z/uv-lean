import UV.WilsonChargeBoundaryGraphBound
import UV.WilsonChargeReturn
import UV.WilsonWienerAveragedTrace
import UV.ContinueWilsonVisitLengthTest

/-! Graphwise electromagnetic orders of the Wilson source at g = 1.
The four shared lengths must be integrated before taking norms. We keep
the depth, photon momenta and all charged circulations simultaneous.
The final averaging uses the same zero-photon determinant in the numerator
and in the normalization. No identification with the full source derivative
is used in this graphwise result. -/
noncomputable section
namespace UV.WilsonCharge
open Classical MeasureTheory Set Finset UnitAddTorus UV.WilsonWiener UV.FurtherCurvatureShell
open scoped ENNReal ComplexConjugate Matrix.Norms.L2Operator

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- One orientation and one Wick choice of an electric graph. Long
closed words have at least two visits. The two pieces of a single-visit
trace are the subtracted trace and the principal translation. Routing
offsets and the constraint on the surviving momenta are unrestricted. -/
structure ElectricGraph where
  mixed : ℕ
  boundary : ℕ
  ports : BoundaryGraphPorts mixed boundary
  photons : ℕ
  i : Fin photons → Fin 4
  j : Fin photons → Fin 4
  s : Fin photons → Bool
  t : Fin photons → Bool
  branch : Fin photons → Bool
  cycles : ℕ
  n : Fin cycles → ℕ
  axis : (a : Fin cycles) → Fin (n a+2) → Fin 4
  dir : (a : Fin cycles) → Fin (n a+2) → Bool
  off : (Fin photons → Frequency) → (a : Fin cycles) → Fin (n a+2) → TorusMode
  cin : (Fin photons → Frequency) → (a : Fin cycles) → Fin (n a+2) → TorusMode
  remainders : ℕ
  axisR : Fin remainders → Fin 4
  dirR : Fin remainders → Bool
  offR : (Fin photons → Frequency) → Fin remainders → TorusMode
  cinR : (Fin photons → Frequency) → Fin remainders → TorusMode
  chains : ℕ
  len : Fin chains → ℕ
  U : Fin chains → ChargedSpace
  V : Fin chains → ChargedSpace
  axisO : (a : Fin chains) → Fin (len a) → Fin 4
  dirO : (a : Fin chains) → Fin (len a) → Bool
  offO : (a : Fin chains) → (Fin photons → Frequency) → Fin (len a) → TorusMode
  cinO : (a : Fin chains) → (Fin photons → Frequency) → Fin (len a) → TorusMode
  left : (a : Fin chains) → (Fin photons → Frequency) → TorusMode
  right : (a : Fin chains) → (Fin photons → Frequency) → TorusMode
  r : Fin 4 → ℕ
  σ : (a : Fin 4) → Fin (r a) → Bool
  q : (Fin photons → Frequency) →
    (((Fin cycles → TorusMode) × (Fin remainders → TorusMode)) × (Fin chains → OpenRoute)) → Frequency
  keep : (Fin photons → Frequency) →
    (((Fin cycles → TorusMode) × (Fin remainders → TorusMode)) × (Fin chains → OpenRoute)) →
    ((a : Fin 4) → Fin (r a) → Frequency) → Bool

namespace ElectricGraph

variable (G : ElectricGraph)

abbrev Photon := Fin G.photons → Frequency
abbrev Charged :=
  ((Fin G.cycles → TorusMode) × (Fin G.remainders → TorusMode)) × (Fin G.chains → OpenRoute)
abbrev Principal := (a : Fin 4) → Fin (G.r a) → Frequency
abbrev Routing := G.Photon × G.Charged × G.Principal

def spin (m w : ℝ) (p : G.Photon) (k : G.Charged) (h : Chart) : DiracMatrix :=
  (cellSpinTraces m w G.n G.axis G.dir (G.off p) (G.cin p) k.1.1 h *
   cellRemainderLoops m w G.axisR G.dirR (G.offR p) (G.cinR p) k.1.2 h) *
   (List.ofFn (fun a => cellOpenChain m w (G.U a) (G.V a) (G.axisO a) (G.dirO a)
     (G.offO a p) (G.cinO a p) (G.left a p) (G.right a p) (k.2 a) h)).prod

def order := 2*G.photons+G.mixed

def jet (w : ℝ) : ℂ := (-Complex.I)^G.order*(-2*(w:ℂ))^(∑ a,G.r a)

def marks (H : ℝ) (p : G.Photon) (h : Chart) : ℂ :=
  ∏ a,cellWickAmplitude H h (G.i a) (G.j a) (G.s a) (G.t a) (G.branch a) (p a)

def integrand (m w : ℝ) (ρ : Fin 4 → ℝ → ℝ) (a : G.Routing)
    (H : ℝ) (x : LengthTorus) : DiracMatrix :=
  principalCellPhase G.r G.σ a.2.2 (G.q a.1 a.2.1) (cellLength x) •
    (G.ports.cell H (cellLength x) • (realSpin (preparedVacuum m w ρ x) *
      ((G.jet w • G.spin m w a.1 a.2.1 (cellLength x)) *
        (G.marks H a.1 (cellLength x) • (1 : DiracMatrix)))))

def principalWeight (m w : ℝ) (l : G.Principal) :=
  ∏ a,∏ z,(wilsonPrincipal m w (l a z))⁻¹

def row (m w : ℝ) (ρ : Fin 4 → ℝ → ℝ) (a : G.Routing) (H : ℝ) : DiracMatrix :=
  if G.keep a.1 a.2.1 a.2.2 then
    G.principalWeight m w a.2.2 • ∫ x,G.integrand m w ρ a H x
  else 0

variable {m w d : ℝ} (hm : 0<m) (hw : 0≤w) (hd : 0<d)
  (ρ : Fin 4 → ℝ → ℝ) (sm : ∀ j,ContDiff ℝ (⊤:ℕ∞) (ρ j))
  (hs : ∀ j,Function.support (ρ j) ⊆ Icc (1:ℝ) 2)

include hm hw in
private theorem spin_bound : LengthSpinFamilyBound (G.spin m w) := by
  let word := fun a p k h => cellOpenChain m w (G.U a) (G.V a) (G.axisO a) (G.dirO a)
    (G.offO a p) (G.cinO a p) (G.left a p) (G.right a p) k h
  have chains a : LengthSpinFamilyBound (word a) :=
    open_chain_length_family hm hw (G.U a) (G.V a) (G.axisO a) (G.dirO a)
      (G.offO a) (G.cinO a) (G.left a) (G.right a)
  exact long_remainder_spectator_family hm hw G.n G.axis G.dir G.off G.cin G.axisR G.dirR
    G.offR G.cinR (LengthSpinFamilyBound.ordered word chains)

private theorem visit_continuous {p : TorusMode} (hp : p≠0) :
    Continuous (fun H : VisitDepth => wilsonVisitFactor H (modeEnergy p)) := by
  have eq (H : VisitDepth) : wilsonVisitFactor H (modeEnergy p) =
      2*((H:ℝ)*modeEnergy p-1+Real.exp (-((H:ℝ)*modeEnergy p)))/((H:ℝ)*modeEnergy p)^2 := by
    rw [wilsonVisitFactor,if_neg H.2.ne',wilson_visit_closed_form H.2 (mode_energy_pos hp)]
  simp only [eq]
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro H
  exact pow_ne_zero _ (mul_ne_zero H.2.ne' (mode_energy_pos hp).ne')

private theorem transfer_continuous {p : TorusMode} (hp : p≠0) :
    Continuous (fun H : VisitDepth => wilsonBoundaryTransfer H (modeEnergy p)) := by
  simp only [wilson_boundary_transfer_formula (Subtype.property _) (mode_energy_pos hp)]
  exact Continuous.div (by fun_prop) (by fun_prop) (fun H => mul_ne_zero H.2.ne' (mode_energy_pos hp).ne')

private theorem marks_continuous (p : G.Photon) :
    Continuous (fun x : VisitDepth × Chart => G.marks x.1 p x.2) := by
  unfold marks
  apply continuous_finset_prod
  intro a _
  by_cases hz : p a=0
  · simp only [cellWickAmplitude,if_pos hz]; exact continuous_const
  have cov : Continuous (fun x : VisitDepth × Chart =>
      wilsonVisitedMatrix x.1 (p a) (G.i a) (G.j a)) := by
    have cont := (visit_continuous hz).comp (continuous_fst (Y:=Chart))
    simp only [wilsonVisitedMatrix,Function.comp_def,modeEnergy] at *
    fun_prop
  simp only [cellWickAmplitude,if_neg hz,wickSignedAmplitude]
  have mark (j : Fin 4) (s : Bool) : Continuous (fun x : VisitDepth × Chart =>
      wilsonSegmentMark (p a j) ((wilsonHopSign s:ℝ)*x.2 j)) :=
    (wilson_segment_continuous _).comp (by fun_prop)
  split_ifs <;> fun_prop

private theorem ports_continuous :
    Continuous (fun x : VisitDepth × Chart => G.ports.cell x.1 x.2) := by
  unfold BoundaryGraphPorts.cell
  apply continuous_const.mul
  apply continuous_finset_prod
  intro a _
  have trans := (transfer_continuous (G.ports.probe a).1.2).comp (continuous_fst (Y:=Chart))
  have mark : Continuous (fun x : VisitDepth × Chart =>
      wilsonSegmentMark ((G.ports.probe a).1.val (G.ports.axis a))
        ((wilsonHopSign (G.ports.direction a):ℝ)*x.2 (G.ports.axis a))) :=
    (wilson_segment_continuous _).comp (by fun_prop)
  simp only [Function.comp_def] at trans
  unfold hermitianChoice
  split_ifs <;> fun_prop

private theorem phase_continuous (a : G.Routing) :
    Continuous (principalCellPhase G.r G.σ a.2.2 (G.q a.1 a.2.1)) := by
  unfold principalCellPhase wilsonMarkCharacter
  fun_prop

include hm hw sm hs in
theorem continuous_integrand (a : G.Routing) :
    Continuous (fun y : VisitDepth × LengthTorus => G.integrand m w ρ a y.1 y.2) := by
  obtain ⟨L,_,hL,hl,_⟩ := segment_budget
  let h : LengthTorus → Chart := fun x i => reciprocalOn L (x i)
  have ch : Continuous h := by
    apply continuous_pi
    intro i
    exact hL.continuous.comp (Complex.continuous_re.comp ((fourier 1).continuous.comp (continuous_apply i)))
  have box (x : LengthTorus) (hx : ∀ j,cellLength x j ∈ Icc (1:ℝ) 2) : h x=cellLength x := by
    funext i
    change L ((fourier 1) (x i)).re=_
    conv_lhs => rw [←(cell_read x).2]
    rw [wave_on_lengthPoint,Complex.exp_ofReal_mul_I_re,Int.cast_one,one_mul,hl _ (hx i)]
  obtain ⟨_,_,spinFam⟩ := G.spin_bound hm hw
  obtain ⟨F,_,rep,_,read⟩ := spinFam a.1
  obtain ⟨_,vac⟩ := prepared_vacuum_symbol hm hw ρ sm hs
  let C := fun y : VisitDepth × LengthTorus =>
    principalCellPhase G.r G.σ a.2.2 (G.q a.1 a.2.1) (h y.2) •
      (G.ports.cell y.1 (h y.2) • (realSpin (preparedVacuum m w ρ y.2) *
        ((G.jet w • F a.2.1 y.2) * (G.marks y.1 a.1 (h y.2) • (1 : DiracMatrix)))))
  have eq (y : VisitDepth × LengthTorus) : G.integrand m w ρ a y.1 y.2=C y := by
    by_cases hx : ∀ j,cellLength y.2 j ∈ Icc (1:ℝ) 2
    · have spin_eq := read a.2.1 (cellLength y.2) hx
      rw [(cell_read y.2).2] at spin_eq
      simp only [C,integrand,box y.2 hx,spin_eq]
    · push Not at hx
      obtain ⟨i,hi⟩ := hx
      have zero : ρ i (cellLength y.2 i)=0 := not_ne_iff.mp (fun he => hi (hs i he))
      have hv : preparedVacuum m w ρ y.2=0 := by
        rw [preparedVacuum,prod_eq_zero (mem_univ i) zero,zero_mul]
      simp [integrand,C,hv,realSpin]
  simp_rw [eq]
  have e : Continuous (fun y : VisitDepth × LengthTorus => (y.1,h y.2)) :=
    continuous_fst.prodMk (ch.comp continuous_snd)
  exact ((G.phase_continuous a).comp (ch.comp continuous_snd)).smul
    ((G.ports_continuous.comp e).smul ((vac.continuous.comp continuous_snd).mul
      (((rep a.2.1).continuous.comp continuous_snd |>.const_smul _).mul
        (((G.marks_continuous a.1).comp e).smul continuous_const))))

private theorem length_slice (f : VisitDepth × LengthTorus → DiracMatrix)
    (hf : Continuous f) (H : VisitDepth) :
    Integrable (fun x : LengthTorus => f (H,x)) := by
  have h : Continuous (fun x : LengthTorus => f (H,x)) :=
    hf.comp ((continuous_const (y:=H)).prodMk (continuous_id (X:=LengthTorus)))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include hm hw sm hs in
theorem integrable_lengths (a : G.Routing) (H : VisitDepth) :
    Integrable (G.integrand m w ρ a H) := by
  exact length_slice (fun y => G.integrand m w ρ a y.1 y.2)
    (G.continuous_integrand hm hw ρ sm hs a) H

include hm hw sm hs in
private theorem row_measurable (a : G.Routing) :
    StronglyMeasurable (fun H : VisitDepth => G.row m w ρ a H) := by
  unfold row
  split_ifs
  · have h : StronglyMeasurable (fun H : VisitDepth => ∫ x,G.integrand m w ρ a H x) := by
      apply StronglyMeasurable.integral_prod_right
      exact (G.continuous_integrand hm hw ρ sm hs a).stronglyMeasurable
    exact h.const_smul (G.principalWeight m w a.2.2)
  · exact stronglyMeasurable_const

include hm hw in
private theorem row_norm (a : G.Routing) (H : ℝ) :
    ‖G.row m w ρ a H‖ₑ =
      if G.keep a.1 a.2.1 a.2.2 then
         ENNReal.ofReal ‖∫ x,G.integrand m w ρ a H x‖ *
         ∏ i,∏ z,ENNReal.ofReal ((wilsonPrincipal m w (a.2.2 i z))⁻¹)
      else 0 := by
  have hp (i : Fin 4) (z : Fin (G.r i)) : 0≤(wilsonPrincipal m w (a.2.2 i z))⁻¹ := by
    unfold wilsonPrincipal
    positivity
  have hq (i : Fin 4) : 0≤∏ z,(wilsonPrincipal m w (a.2.2 i z))⁻¹ :=
    prod_nonneg (fun z _ => hp i z)
  have hwgt : 0≤G.principalWeight m w a.2.2 := prod_nonneg (fun i _ => hq i)
  rw [row]
  split_ifs
  · rw [←ofReal_norm_eq_enorm,norm_smul,Real.norm_of_nonneg hwgt,ENNReal.ofReal_mul hwgt,
      mul_comm,principalWeight,ENNReal.ofReal_prod_of_nonneg (fun i _ => hq i)]
    congr 1
    exact prod_congr rfl (fun i _ => ENNReal.ofReal_prod_of_nonneg (fun z _ => hp i z))
  · exact enorm_zero

include hm hw hd sm hs in
private theorem raw_budget :
    (∫⁻ H in Ioi (0:ℝ),∑' a,‖G.row m w ρ a H‖ₑ ∂wilsonNormalReturnMeasure d)<⊤ := by
  have eq (H : ℝ) : (∑' a,‖G.row m w ρ a H‖ₑ)=
      ∑' (p : G.Photon) (k : G.Charged) (l : G.Principal),‖G.row m w ρ (p,k,l) H‖ₑ := by
    rw [ENNReal.tsum_prod']
    apply tsum_congr
    intro p
    exact ENNReal.tsum_prod'
  simp only [eq]
  simp only [G.row_norm hm hw ρ]
  exact mixed_open_closed_boundary_wick_absolute G.ports hm hw hd ρ sm hs
    G.n G.axis G.dir G.off G.cin G.axisR G.dirR G.offR G.cinR
    G.len G.U G.V G.axisO G.dirO G.offO G.cinO G.left G.right G.r G.σ
    G.i G.j G.s G.t G.branch G.q G.keep

include hm hw hd sm hs in
theorem integrated_absolute_budget :
    (∑' a,∫⁻ H : VisitDepth,‖G.row m w ρ a H‖ₑ ∂normalizedReturn d)<⊤ := by
  have budget := G.raw_budget hm hw hd ρ sm hs
  have support : ∀ᵐ H ∂wilsonNormalReturnMeasure d,H∈Ioi (0:ℝ) := by
    rw [wilsonNormalReturnMeasure,ae_withDensity_iff (by fun_prop)]
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ h _ => h
  rw [Measure.restrict_eq_self_of_ae_mem support] at budget
  have hmapp := (MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a:=(0:ℝ)))).lintegral_map
    (μ:=normalizedReturn d) (fun H => ∑' a,‖G.row m w ρ a H‖ₑ)
  rw [normalized_return_projection,lintegral_smul_measure,smul_eq_mul] at hmapp
  rw [←lintegral_tsum (fun a => (G.row_measurable hm hw ρ sm hs a).enorm.aemeasurable),
    ←hmapp]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (return_mass_exact hd).2.1) budget

/-- The shared zero-photon partition in the same Haar cell coordinates
as the graph numerator. The common change of volume factors cancels. -/
def normalization (m w : ℝ) (ρ : Fin 4 → ℝ → ℝ) :=
  ∫ x : LengthTorus, preparedVacuum m w ρ x

private theorem midpoint_cell :
    cellLength (lengthPoint (fun _ => 3/2))=(fun _ => 3/2) := by
  let y : Ioc (0:ℝ) (0+1) := ⟨(3/2)/(2*Real.pi),by
    refine ⟨by positivity,?_⟩
    rw [zero_add,div_le_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]⟩
  funext j
  change 2*Real.pi*((AddCircle.equivIoc (1:ℝ) 0) ((AddCircle.equivIoc (1:ℝ) 0).symm y)).val=3/2
  rw [Equiv.apply_symm_apply]
  change 2*Real.pi*((3/2)/(2*Real.pi))=3/2
  field_simp

include hm hw sm hs in
theorem normalization_pos (nonneg : ∀ i x,0≤ρ i x) (positive : ∀ i,0<ρ i (3/2)) :
    0<normalization m w ρ := by
  obtain ⟨_,h⟩ := prepared_vacuum_symbol hm hw ρ sm hs
  have ct : Continuous (preparedVacuum m w ρ) := by
    simpa [realSpin] using Complex.continuous_re.comp (h.continuous.matrix_elem 0 0)
  apply ct.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) _ (x:=lengthPoint (fun _ => 3/2))
  · unfold preparedVacuum
    rw [midpoint_cell]
    exact (mul_pos (prod_pos (fun i _ => positive i)) (Real.exp_pos _)).ne'
  · intro x
    exact mul_nonneg (prod_nonneg (fun i _ => nonneg i _)) (Real.exp_pos _).le

def averagedRow (m w d : ℝ) (ρ : Fin 4 → ℝ → ℝ) (a : G.Routing) :=
  ∫ H : VisitDepth,G.row m w ρ a H ∂normalizedReturn d

include hm hw hd sm hs in
/-- Every individual routed length coefficient is depth integrable.
The joint sum of photon and charged momenta commutes with the marked
return, and the averaged series is absolutely summable. -/
theorem averaged_graph :
    (∀ a, Integrable (fun H : VisitDepth => G.row m w ρ a H) (normalizedReturn d)) ∧
    Summable (fun a => ‖G.averagedRow m w d ρ a‖) ∧
    HasSum (G.averagedRow m w d ρ)
      (∫ H : VisitDepth,∑' a,G.row m w ρ a H ∂normalizedReturn d) := by
  let f := fun a (H : VisitDepth) => G.row m w ρ a H
  let μ := normalizedReturn d
  have bd := G.integrated_absolute_budget hm hw hd ρ sm hs
  have hI (a : G.Routing) : Integrable (f a) μ :=
    ⟨(G.row_measurable hm hw ρ sm hs a).aestronglyMeasurable,
      (ENNReal.le_tsum (f:=fun b => ∫⁻ H,‖f b H‖ₑ ∂μ) a).trans_lt bd⟩
  have hsums : Summable (fun a => ∫ H, ‖f a H‖ ∂μ) := by
    simp_rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all μ (fun H => norm_nonneg (f _ H))) (hI _).norm.aestronglyMeasurable,
      ofReal_norm_eq_enorm]
    exact ENNReal.summable_toReal bd.ne
  exact ⟨hI,hsums.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun a => norm_integral_le_integral_norm (f a)),
    hasSum_integral_of_summable_integral_norm hI hsums⟩

end ElectricGraph
end UV.WilsonCharge
