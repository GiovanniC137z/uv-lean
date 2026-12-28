import UV.PairPlanePhoton
import UV.ContinueWilsonIncidenceRouting

/-! The transverse propagator in a four-dimensional Euclidean
sector chart. Its direction is unit, including in data stored at
exceptional transfers. The projector is set to zero on the omitted
zero mode. Physical pole prescriptions are unchanged. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped RealInnerProductSpace
abbrev Direction := SectorPlane.UnitVector OSFourSpace
def normal (k : OSFourSpace) : Direction :=
  ⟨if k=0 then (osAxis 0).val else ‖k‖⁻¹ • k,by
    by_cases h : k=0
    · rw [if_pos h];exact (osAxis 0).property
    rw [if_neg h,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr h)]⟩

theorem restore (k : OSFourSpace) : ‖k‖ • (normal k).val=k := by
  by_cases h : k=0
  · simp [h]
  simp only [normal,if_neg h,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

theorem normal_meas : Measurable normal := by
  apply Measurable.subtype_mk
  exact Measurable.ite (measurableSet_singleton 0)
    measurable_const (measurable_id.norm.inv.smul measurable_id)

theorem normal_cont {k : OSFourSpace} (hk : k≠0) : ContinuousAt normal k := by
  apply ContinuousAt.subtype_mk
  have e : (fun p : OSFourSpace => if p=0 then (osAxis 0).val else ‖p‖⁻¹ • p)
      =ᶠ[𝓝 k] (fun p => ‖p‖⁻¹ • p) := by
    filter_upwards [eventually_ne_nhds hk] with p hp using if_neg hp
  exact ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hk)).smul continuousAt_id).congr e.symm

def projectionT (a b : Direction) (k : OSFourSpace) : ℝ :=
  if k=0 then 0 else ⟪a.val,b.val⟫-⟪a.val,(normal k).val⟫*⟪b.val,(normal k).val⟫

theorem unit_pair (a b : Direction) : |⟪a.val,b.val⟫|≤1 := by
  simpa only [a.property,b.property,one_mul] using abs_real_inner_le_norm a.val b.val

theorem projection_bound (a b : Direction) (k : OSFourSpace) :
    |projectionT a b k|≤2 := by
  unfold projectionT
  split
  · norm_num
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith [unit_pair a b,mul_le_mul (unit_pair a (normal k))
    (unit_pair b (normal k)) (abs_nonneg _) zero_le_one]

theorem projection_meas (a b : Direction) : Measurable (projectionT a b) := by
  have h := normal_meas.subtype_val
  unfold projectionT
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  fun_prop

theorem projection_cont (a b : Direction) {k : OSFourSpace} (hk : k≠0) :
    ContinuousAt (projectionT a b) k := by
  have h := (normal_cont hk).subtype_val
  have e : projectionT a b =ᶠ[𝓝 k] (fun p =>
      ⟪a.val,b.val⟫-⟪a.val,(normal p).val⟫*⟪b.val,(normal p).val⟫) := by
    filter_upwards [eventually_ne_nhds hk] with p hp using if_neg hp
  apply ContinuousAt.congr _ e.symm
  fun_prop

end UV.PairPlane.Diagonal

end

/-! The two end readouts multiply to the physical shell square.
For closed legs the radial gains cancel the full Maxwell
denominator. Open graphs also admit the prescribed bounded
infrared replacement without changing any hard momentum. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {δ : Type} [Fintype δ]
    (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ) (L : ℝ)
def shell (q : OSFourSpace) := normalShellCharacteristic (L • T q)

theorem shell_cont : Continuous (shell T L) :=
  normal_shell_characteristic_continuous.comp (continuous_const.smul T.continuous)

theorem shell_bound (q : OSFourSpace) : ‖shell T L q‖≤1 := normal_shell_characteristic_le_one _

theorem shell_even (q : OSFourSpace) : shell T L (-q)=shell T L q := by
  rw [shell,map_neg,smul_neg,normal_shell_characteristic_radial (norm_neg _)]
  rfl

theorem shell_pair (q : OSFourSpace) : shell T L q*shell T L (-q)=edge T L q := by
  rw [shell_even]
  change shell T L q*shell T L q=↑(‖shell T L q‖^2)
  have h : ((shell T L q).re:ℂ)=shell T L q := normal_shell_characteristic_real _
  rw [←h,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow,sq]

def link (a b : Direction) (q : OSFourSpace) := shell T L q*shell T L (-q)*projectionT a b q

theorem link_bound (a b : Direction) (q : OSFourSpace) :
    ‖link T L a b q‖≤2*edge T L q := by
  rw [link,shell_pair,norm_mul,Complex.norm_real,Real.norm_of_nonneg (edge_bound _ _ _).1,
    Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (projection_bound a b q) (edge_bound _ _ _).1

theorem link_meas (a b : Direction) : Measurable (link T L a b) :=
  ((shell_cont T L).measurable.mul ((shell_cont T L).measurable.comp measurable_neg)).mul
    (Complex.measurable_ofReal.comp (projection_meas a b))

theorem link_cont (a b : Direction) {q : OSFourSpace} (hq : q≠0) :
    ContinuousAt (link T L a b) q :=
  ((shell_cont T L).continuousAt.mul ((shell_cont T L).comp continuous_neg).continuousAt).mul
    (Complex.continuous_ofReal.continuousAt.comp (projection_cont a b hq))

theorem closed_link (a b : Direction) (q : OSFourSpace) :
    (‖q‖:ℂ)*↑‖-q‖*(link T L a b q/↑(‖q‖^2:ℝ))=link T L a b q := by
  by_cases h : q=0
  · simp [h,link,projectionT]
  rw [norm_neg,Complex.ofReal_pow,←sq,mul_div_cancel₀ _ (pow_ne_zero _ (by
    exact_mod_cast (norm_ne_zero_iff.mpr h)))]

def IRBound (P : OSFourSpace → ℝ) (C : ℝ) :=
  Measurable P ∧ 0≤C ∧ ∀ q,|P q|*(1+‖q‖)^2≤C

def cap (r : ℝ) (q : OSFourSpace) := (max r ‖q‖ ^2)⁻¹

theorem cap_bound {r : ℝ} (hr : 0<r) : IRBound (cap r) (r⁻¹+1)^2 := by
  refine ⟨by unfold cap;fun_prop,sq_nonneg _,fun q => ?_⟩
  have hh := hr.trans_le (le_max_left r ‖q‖)
  rw [cap,abs_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_add,mul_one]
  exact add_le_add ((le_mul_inv_iff₀ hr).mpr (by rw [one_mul];exact le_max_left _ _))
    (le_max_right _ _)

end UV.PairPlane.Diagonal

end

/-! Use the grounded incidence basis of the contracted photon
multigraph. Chords include self-loops. Properness is checked by
the incidence deletion test, independently of external momenta. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open MeasureTheory.Measure
variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ} {A : E → Fin n → ℝ}
    (R : WilsonIncidenceBasis A)

abbrev Chords (R : WilsonIncidenceBasis A) := R.Chord → OSFourSpace
abbrev freeMeasure := Measure.pi (fun _ : R.Chord => (volume : Measure OSFourSpace))

def ProperGraph (A : E → Fin n → ℝ) :=
  ∀ e,A e ∈ Submodule.span ℝ (A '' {j | j≠e})

theorem routes_meas (b : Fin n → OSFourSpace) :
    Measurable (R.flow b) := by
  apply measurable_pi_lambda
  intro e
  by_cases h : e∈R.tree
  · simp only [WilsonIncidenceBasis.flow,dif_pos h,WilsonIncidenceBasis.onTree]
    exact (wilson_affine_transfer_continuous _ _).measurable
  · simp only [WilsonIncidenceBasis.flow,dif_neg h]
    exact measurable_pi_apply _

theorem routes_cont {b : ℝ → Fin n → OSFourSpace} (hb : Continuous b) (z : Chords R) :
    Continuous (fun r => R.flow (b r) z) := by
  apply continuous_pi
  intro e
  by_cases h : e∈R.tree
  · let j : R.tree := ⟨e,h⟩
    have hc : Continuous (fun r => R.offset (b r) j) := by
      apply continuous_piLp.mpr
      intro k
      exact (R.basis.coord j).continuous_of_finiteDimensional.comp
        (show Continuous (fun r i => b r i k) by fun_prop)
    simp only [WilsonIncidenceBasis.flow,dif_pos h,WilsonIncidenceBasis.onTree,
      wilsonAffineTransfer]
    exact hc.add continuous_const
  · simp only [WilsonIncidenceBasis.flow,dif_neg h]
    exact continuous_const

theorem nonzero_route (h : ProperGraph A) (b : Fin n → OSFourSpace) :
    ∀ᵐ z ∂freeMeasure R,∀ e,R.flow b z e≠0 := by
  apply ae_all_iff.mpr
  intro e
  by_cases he : e∈R.tree
  · let j : R.tree := ⟨e,he⟩
    simp only [WilsonIncidenceBasis.flow,dif_pos he,WilsonIncidenceBasis.onTree]
    exact wilson_affine_transfer_null _ (R.active_of_deletion j (h e))
  · simp only [WilsonIncidenceBasis.flow,dif_neg he]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : R.Chord =>
      (volume : Measure OSFourSpace)) (⟨e,he⟩ : R.Chord)).ae
      (ae_neq (0 : OSFourSpace))

variable {δ : Type} [Fintype δ] (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ)

theorem chord_int {L : ℝ} (hL : 0<L) :
    Integrable (fun z : Chords R => ∏ c,edge T L (z c)) (freeMeasure R) :=
  Integrable.fintype_prod fun _ => edge_int T hL

end UV.PairPlane.Diagonal

end

