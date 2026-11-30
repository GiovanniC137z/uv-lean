import UV.WilsonPhotonSpatialMarks
import UV.ContinueWilsonWickTwoPoint
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Labelled Wick contractions of the actual signed compact Wilson intervals.
Each photon pair has its own reciprocal momentum on one shared geometry. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Finset UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ENNReal RealInnerProductSpace ComplexConjugate

abbrev IntervalPort := Fin 4 × Bool × Torus

def portSign (b : Bool) : ℝ := if b then 1 else -1
def orientedPortSlot (y : WilsonGeometry) (v : IntervalPort) := preparedSlot v.1 v.2.1 (y,v.2.2)

def intervalPairMode (y : WilsonGeometry) (u v : IntervalPort) (p : TorusMode) : ℝ :=
  (portSign u.2.1 * portSign v.2.1) * inner ℝ (photonMode (orientedPortSlot y u) p) (photonMode (orientedPortSlot y v) p)

/-- The real quadratures of the transverse Fourier matrix. Both interval
factors retain their own orientation and the zero mode is fixed. -/
theorem interval_pair_mode_symbol (y : WilsonGeometry) (u v : IntervalPort) (p : TorusMode) :
    let a := orientedPortSlot y u
    let b := orientedPortSlot y v
    intervalPairMode y u v p=if p=0 then 0 else
      (portSign u.2.1*portSign v.2.1)*(conj (segmentCharacter p u.1 a.2.2.1 a.2.2.2)*
        wilsonVisitedMatrix y.1 p u.1 v.1*segmentCharacter p v.1 b.2.2.1 b.2.2.2).re := by
  intro a b
  by_cases z : p=0
  · simp [intervalPairMode,photonMode,z]
  rw [if_neg z,intervalPairMode,real_inner_eq_re_inner ℂ]
  simp only [photonMode,if_neg z,inner_smul_left,inner_smul_right]
  change _ * (_ * (_ * inner ℂ (visitRootColumn y.1 p u.1) (visitRootColumn y.1 p v.1))).re=_
  rw [visit_root_column_gram y.1.2.le]
  exact congrArg ((portSign u.2.1*portSign v.2.1)*·) (congrArg Complex.re (by dsimp [a,b,orientedPortSlot,preparedSlot]; ring))

private theorem sign_norm (b : Bool) : |portSign b|=1 := by cases b <;> norm_num [portSign]

def intervalVarianceCap (L : VisitDepth) := (8*312*(1+|wilsonAxisSum|))/Real.sqrt (L:ℝ)

private theorem edge_sums (y : WilsonGeometry) (u v : IntervalPort) :
    let a := photonFeature (orientedPortSlot y u)
    let b := photonFeature (orientedPortSlot y v)
    HasSum (intervalPairMode y u v) ((portSign u.2.1*portSign v.2.1)*inner ℝ a b) ∧
      Summable (fun p => |intervalPairMode y u v p|) ∧
      (∑' p,|intervalPairMode y u v p|)≤ intervalVarianceCap y.1 := by
  intro a b
  have H : HasSum (intervalPairMode y u v) ((portSign u.2.1*portSign v.2.1)*inner ℝ a b) :=
    (lp.hasSum_inner (𝕜:=ℝ) a b).mul_left _
  let f := fun p => (‖a p‖^2+‖b p‖^2)*(1/2:ℝ)
  have sf : Summable f := ((photon_mode_square _).add (photon_mode_square _)).mul_right _
  have maj (p) : |intervalPairMode y u v p|≤f p := by
    simp only [intervalPairMode,abs_mul,sign_norm,one_mul]
    change |inner ℝ (a p) (b p)|≤(‖a p‖^2+‖b p‖^2)*(1/2)
    exact (abs_real_inner_le_norm ..).trans (by nlinarith only [sq_nonneg (‖a p‖-‖b p‖)])
  have summ := sf.of_nonneg_of_le (fun p => abs_nonneg _) maj
  refine ⟨H,summ,(summ.tsum_le_tsum maj sf).trans ?_⟩
  have sq (t : IntervalSlot) : (∑' p,‖photonMode t p‖^2)=‖photonFeature t‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (photonFeature t)).symm
  change (∑' p,(‖photonMode (orientedPortSlot y u) p‖^2+‖photonMode (orientedPortSlot y v) p‖^2)*(1/2:ℝ))≤_
  rw [tsum_mul_right,(photon_mode_square _).tsum_add (photon_mode_square _),sq,sq]
  have bu : ‖a‖^2≤ intervalVarianceCap y.1 := interval_variance_bound _
  have bv : ‖b‖^2≤ intervalVarianceCap y.1 := interval_variance_bound _
  change (‖a‖^2+‖b‖^2)*(1/2)≤_
  linarith

/-- One independent reciprocal momentum per edge, with translated reverse
endpoints. Coincident ports and self-contractions are allowed. -/
def intervalPairRows {J : Type*} (y : WilsonGeometry) (v : J→IntervalPort) (P : List (J×J))
    (q : Fin P.length→TorusMode) := ∏ i,intervalPairMode y (v (P.get i).1) (v (P.get i).2) (q i)

private theorem count_integral_eq {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : A→ℝ} (h : Integrable f Measure.count) : ∫ a,f a ∂Measure.count=∑' a,f a := by
  rw [integral_countable' h]
  exact tsum_congr fun a => by rw [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]

private theorem independent_sums {K : Type*} [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]
    {n : ℕ} (f : Fin n → K → ℝ)
    (hs : ∀ i,Summable (fun k => |f i k|)) :
    Summable (fun k : Fin n→K => |∏ i,f i (k i)|) ∧
      (∑' k : Fin n→K, ∏ i,f i (k i))=∏ i,∑' q,f i q := by
  have hi (i) : Integrable (f i) Measure.count := integrable_count_iff.mpr (hs i)
  have pc : Measure.pi (fun _ : Fin n => (Measure.count : Measure K))=Measure.count := by
    apply Measure.ext_of_singleton
    intro z
    rw [←Set.univ_pi_singleton z,Measure.pi_pi,Set.univ_pi_singleton]; simp
  have all := Integrable.fintype_prod hi
  rw [pc] at all
  refine ⟨integrable_count_iff.mp all,?_⟩
  calc
    _ = ∫ k : Fin n→K,∏ i,f i (k i) ∂Measure.count := (count_integral_eq all).symm
    _ = ∏ i,∫ k,f i k ∂Measure.count := by rw [←pc]; exact integral_fintype_prod_eq_prod f
    _ = _ := prod_congr rfl fun i _ => count_integral_eq (hi i)

theorem interval_pairing_absolute {J : Type*} (y : WilsonGeometry) (v : J→IntervalPort) (P : List (J×J)) :
    let row := intervalPairRows y v P
    Summable (fun k => |row k|) ∧ (∑' k,|row k|)≤(intervalVarianceCap y.1)^P.length ∧
    CurvatureWick.matchingWeight (fun i j => ∑' q,intervalPairMode y (v i) (v j) q) P=∑' k,row k := by
  intro row
  let f := fun (i : Fin P.length) => intervalPairMode y (v (P.get i).1) (v (P.get i).2)
  have hs (i) : Summable (fun q => |f i q|) := (edge_sums ..).2.1
  have H := independent_sums f hs
  refine ⟨H.1,?_,?_⟩
  · have eq := (independent_sums (fun i q => |f i q|) (fun i => by simpa using hs i)).2
    change (∑' k : Fin P.length→TorusMode,|∏ i,f i (k i)|)≤_
    simp_rw [Finset.abs_prod]
    rw [eq]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod (s:=univ) (f:=fun i => ∑' q,|f i q|) (g:=fun _ => intervalVarianceCap y.1)
        (fun _ _ => tsum_nonneg fun _ => abs_nonneg _) (fun _ _ => (edge_sums ..).2.2)
  · change _=∑' k : Fin P.length→TorusMode, ∏ i,f i (k i)
    rw [H.2]
    unfold CurvatureWick.matchingWeight
    conv_lhs => rw [←List.ofFn_get P,List.map_ofFn,List.prod_ofFn]
    rfl

/-- Gaussian expectation of any finite product of the true oriented Wilson
intervals. Every enumerated partner choice carries the full countable
photon momentum sum, including repeated marks on a common link. -/
theorem signed_interval_wick {ν : Measure PhotonSample} {Z : IntervalSlot→PhotonSample→ℝ}
    (field : IsIntervalField ν Z) (y : WilsonGeometry) {p : ℕ} (v : Fin p → IntervalPort) :
    let read := fun z => ∏ i,preparedInterval Z (y,z) (v i).1 (v i).2.1 (v i).2.2
    Integrable read ν ∧ (∫ z,read z ∂ν)=
      ((wilsonWickPartnerLists p).map (fun P => ∑' k,intervalPairRows y v P k)).sum := by
  intro read
  let a := fun i => photonFeature (orientedPortSlot y (v i))
  let c := fun i => portSign (v i).2.1
  let K := fun i j => inner ℝ (a i) (a j)
  let l := List.ofFn (id : Fin p→Fin p)
  have W := (osPositiveProcess_wick (formCovariance PhotonHilbert) ν field.1).reindex a
  have eq : read=ᵐ[ν] (fun z => (∏ i,c i)*osMonomial ((fun t (z : PhotonSample) => z t) ∘ a) l z) := by
    filter_upwards [ae_all_iff.mpr fun i : Fin p => field.2 (orientedPortSlot y (v i))] with z hz
    change (∏ i,c i*Z (orientedPortSlot y (v i)) z)=_
    simp only [hz,prod_mul_distrib,osMonomial,l,List.map_ofFn,List.prod_ofFn,Function.comp_def,id_eq,a]
  refine ⟨((W.integrable l).const_mul _).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_const_mul,W.moment p l (by simp only [l,List.length_ofFn]; omega)]
  have scale := VerifyCurvaturePairings.osWickMoment_scaled K (id : Fin p→Fin p) c p l
  rw [List.map_id] at scale
  have scalars : (l.map c).prod=∏ i,c i := by simp [l,List.prod_ofFn]
  rw [scalars] at scale
  change (∏ i,c i)*osWickMoment K p l=_
  rw [←scale]
  let E := fun i j => c i*c j*K i j
  have edges (i j) : E i j=∑' q,intervalPairMode y (v i) (v j) q := (edge_sums ..).1.tsum_eq.symm
  change osWickMoment E p l=_
  rw [wilson_labelled_wick_expansion p E id]
  apply congrArg List.sum
  apply List.map_congr_left
  intro P _
  rw [show E=fun i j => ∑' q,intervalPairMode y (v i) (v j) q from funext₂ edges]
  exact (interval_pairing_absolute y v P).2.2

private theorem cap_power (L : VisitDepth) (n : ℕ) :
    intervalVarianceCap L^n=(8*312*(1+|wilsonAxisSum|))^n*(L:ℝ)^(-(n:ℝ)/2) := by
  rw [intervalVarianceCap,div_pow,div_eq_mul_inv,Real.sqrt_eq_rpow,←Real.rpow_natCast ((L:ℝ)^(1/2:ℝ)) n,
    ←Real.rpow_mul L.property.le,←Real.rpow_neg L.property.le]
  congr 2
  ring

set_option maxHeartbeats 700000 in
/-- Each positional Wick pairing has finite total absolute mass after
summing all its photon momenta and integrating the original common depth.
The endpoints may depend measurably on that same geometry. -/
theorem return_pairing_momenta {S J : Type*} [MeasurableSpace S] {μ : Measure S} {d : ℝ}
    (hd : 0<d) (g : S→WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    (axis : J→Fin 4) (dir : J→Bool) (x : J→S→Torus) (mx : ∀ i,Measurable (x i)) (P : List (J×J)) :
    let row := fun k s => intervalPairRows (g s) (fun i => (axis i,dir i,x i s)) P k
    (∑' k,∫⁻ s,ENNReal.ofReal |row k s| ∂μ)<⊤ ∧
      Integrable (fun s => ∑' k,row k s) μ ∧ (∫ s,∑' k,row k s ∂μ)=∑' k,∫ s,row k s ∂μ := by
  intro row
  let slot := fun i s => preparedSlot (axis i) (dir i) (g s,x i s)
  have sm (i) : Measurable (slot i) := (prepared_slot_measurable _ _).comp (mg.prodMk (mx i))
  have rm (k) : Measurable (row k) := by
    apply Finset.measurable_prod
    intro i _
    let u := (P.get i).1
    let v := (P.get i).2
    have obs (j : J) : Measurable (fun s => photonMode (slot j s) (k i)) :=
      (photon_mode_measurable _).comp (sm j)
    change Measurable (fun s => (portSign (dir u)*portSign (dir v))*inner ℝ (photonMode (slot u s) (k i)) (photonMode (slot v s) (k i)))
    exact (Measurable.inner (𝕜:=ℝ) (obs u) (obs v)).const_mul (portSign (dir u)*portSign (dir v))
  have major := (depth.integrable_comp_of_integrable (normalized_depth_integrable hd (-(P.length:ℝ)/2))).const_mul
    ((8*312*(1+|wilsonAxisSum|))^P.length)
  have cap : Integrable (fun s => intervalVarianceCap (g s).1^P.length) μ := by
    simpa only [Function.comp_apply,cap_power] using major
  have cp (s) : 0≤ intervalVarianceCap (g s).1^P.length := by unfold intervalVarianceCap; positivity
  have upper (s) := interval_pairing_absolute (g s) (fun i => (axis i,dir i,x i s)) P
  have finite : (∑' k,∫⁻ s,ENNReal.ofReal |row k s| ∂μ)<⊤ := by
    rw [←lintegral_tsum (μ:=μ) (f:=fun k s => ENNReal.ofReal |row k s|)
      (fun k => (ENNReal.measurable_ofReal.comp (rm k).abs).aemeasurable)]
    refine (lintegral_mono (fun s => ?_)).trans_lt ((hasFiniteIntegral_iff_ofReal
      (.of_forall cp)).mp cap.hasFiniteIntegral)
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) (upper s).1]
    exact ENNReal.ofReal_le_ofReal (upper s).2.1
  have path_m : AEStronglyMeasurable (fun s => ∑' k,row k s) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (u:=Filter.atTop)
      (f:=fun (T : Finset (Fin P.length→TorusMode)) s => ∑ k∈T,row k s)
    · exact fun T => (Finset.measurable_sum T fun k _ => rm k).aestronglyMeasurable
    · refine .of_forall fun s => ?_
      have hs : Summable (fun k => ‖row k s‖) := (upper s).1
      exact hs.of_norm.hasSum
  have path_i := cap.mono' path_m (Filter.Eventually.of_forall fun s =>
    (norm_tsum_le_tsum_norm (upper s).1).trans (upper s).2.1)
  refine ⟨finite,path_i,integral_tsum (fun k => (rm k).aestronglyMeasurable) ?_⟩
  simpa only [←ofReal_norm_eq_enorm,Real.norm_eq_abs] using finite.ne

end UV.WilsonCharge
