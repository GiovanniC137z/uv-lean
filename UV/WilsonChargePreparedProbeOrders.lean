import UV.WilsonChargeNormalizedJet
import UV.WilsonChargeVacuumCoefficients
import UV.WilsonPhotonProbeSmooth

/-! Integrated physical electric orders of the compact charged-probe numerator. -/
noncomputable section
namespace UV.WilsonCharge
open Filter Finset MeasureTheory UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology
private abbrev M := normalizedTorusVolume

private theorem source_agreement {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (h : Fin 4→ℝ) (hh : ∀ i,1≤h i)
    {X : Fin 4→Bool→Torus→ℝ} (mx : ∀ j b,Measurable (X j b)) (mom : ∀ j b (k : ℕ),MemLp (fun x => |X j b x|^k) 2 M)
    (rev : ∀ j x,X j false x= -X j true (x-wilsonAxisDisplacement j (h j))) (e : ℝ)
    {F : Fin 4→Bool→Torus→ℂ} (idF : F=fun j b x => phaseMark 0 e (X j b x))
    (hs : Summable (fun q : FourierSpinSlot×FourierSpinSlot => ‖chargedKernel m w 1 h F q.1 q.2‖^2))
    (B : ChargedSpace→L[ℂ]ChargedSpace) (left : B*relativeBlock hs=1) (right : relativeBlock hs*B=1) :
    Complex.exp ((1:ℂ)*wilsonFirstWeight m w h F)*fredholmWeight (chargedKernel m w 1 h F) hs = chargeWeight m w 1 h mx mom e ∧
    B=openRelativeInverse (m:=m) (w:=w) h mx mom e := by
  subst F
  constructor
  · simp only [chargeWeight,chargeTraceMark,Complex.ofReal_one,hsDet,charge_weight_entry]
  · let T := 1+openHopMark (m:=m) (w:=w) h mx mom 0 e
    have eq : T=relativeBlock hs := open_block_eq hm hw h hh mx mom rev e
    rw [←eq] at left right
    let unit : (ChargedSpace→L[ℂ]ChargedSpace)ˣ := ⟨T,B,right,left⟩
    exact (Ring.inverse_unit unit).symm

variable {J : Type} [Fintype J] [DecidableEq J]
def preparedProbeOrder {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    {Z : IntervalSlot→PhotonSample→ℝ} (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (u v : J→ChargedSpace) (n : ℕ) (y : PreparedSample) : ℂ := by
  classical
  let h := fun j => (y.1.2 j:ℝ)
  let X := preparedInterval Z y
  let mx (j b) : Measurable (X j b) := (prepared_interval_measurable hZ j b).comp (measurable_const.prodMk measurable_id)
  exact if mom : ∀ j b (k : ℕ),MemLp (fun x => |X j b x|^k) 2 M then
    placeMarks (fun b : Bool => if b then fun k =>
        (wilsonZeroPhotonWeight m w h:ℂ) * ∑ c : OrderedFinpartition k,∏ j,connectedElectricJet hm hw h (fun i => (y.1.2 i).2.1) mx mom (c.partSize j)
        else fun k => determinantMarks (fun i => electricOpenMatrix hm hw h mx mom u v i 0) k) n 0 else 0

private theorem prepared_source_orders {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (marg : ∀ t : Unit→IntervalSlot, ν.map (fun z i => Z (t i) z)=(formCovariance PhotonHilbert).law (photonFeature ∘ t))
    (W : ℝ→PreparedSample→ℝ) (S : ℝ→PreparedSample→ChargedSpace→L[ℂ]ChargedSpace)
    (source : ∀ e y, ∃ (hs : Summable (fun q : FourierSpinSlot×FourierSpinSlot => ‖preparedKernel m w 1 e Z y q.1 q.2‖^2))
        (R : ChargedSpace→L[ℂ]ChargedSpace), R*relativeBlock hs=1 ∧ relativeBlock hs*R=1 ∧
        S e y=R*principalDivision hm hw ∧ (W e y:ℂ)=Complex.exp (((1:ℝ):ℂ)*wilsonFirstWeight m w (fun j => (y.1.2 j:ℝ)) (preparedPhase e Z y))*
          fredholmWeight (preparedKernel m w 1 e Z y) hs) (u v : J→ChargedSpace) :
    ∀ᵐ y ∂(((normalizedReturn d).prod η).prod ν), ∀ n,
      iteratedDeriv n (fun e => (W e y:ℂ)*openMinor (S e y) u v) 0=preparedProbeOrder hm hw hZ u v n y ∧
      iteratedDeriv n (fun e => W e y) 0=preparedElectricOrder hm hw hZ n y := by
  filter_upwards [(prepared_spatial_moments hd η hZ marg).2] with y mom
  let h := fun j => (y.1.2 j:ℝ)
  let X := preparedInterval Z y
  let mx (j b) : Measurable (X j b) := (prepared_interval_measurable hZ j b).comp (measurable_const.prodMk measurable_id)
  let R := openRelativeInverse (m:=m) (w:=w) h mx mom
  have rev (j x) : X j false x= -X j true (x-wilsonAxisDisplacement j (h j)) := by simp [X,h,preparedInterval,preparedSlot]
  have wt (e) : (W e y:ℂ)=chargeWeight m w 1 h mx mom e ∧ S e y=R e*principalDivision hm hw := by
    obtain ⟨hs,B,l,r,he,hwgt⟩ := source e y
    have eqF : preparedPhase e Z y=fun j b x => phaseMark 0 e (X j b x) :=
      funext fun j => funext fun b => funext fun x => prepared_phase_readout ..
    have res := source_agreement hm hw h (fun j => (y.1.2 j).2.1) mx mom rev e eqF hs B l r
    exact ⟨hwgt.trans res.1,he.trans (congrArg (·*principalDivision hm hw) res.2)⟩
  intro n
  constructor
  · rw [show (fun e => (W e y:ℂ)*openMinor (S e y) u v)=_ from funext fun e =>
      congrArg₂ (·*·) (wt e).1 (congrArg (fun U => openMinor U u v) (wt e).2)]
    unfold preparedProbeOrder
    rw [dif_pos mom]
    exact physical_electric_probe_orders hm hw h (fun j => (y.1.2 j).2.1) mx mom rev u v n
  · have eq : (fun e => W e y)=fun e => (chargeWeight m w 1 h mx mom e).re := funext fun e => congrArg Complex.re (wt e).1
    rw [eq,real_part_marks (all_sample_charge_orders m w 1 h mx mom).1]
    unfold preparedElectricOrder
    rw [dif_pos mom]
    exact congrArg Complex.re (physical_electric_weight_orders hm hw h (fun j => (y.1.2 j).2.1) mx mom rev n)

private theorem ofReal_orders {F : ℝ→ℝ} (hF : ContDiff ℝ (⊤:ℕ∞) F) (n : ℕ) :
    iteratedDeriv n (fun e => (F e:ℂ))=fun e => ((iteratedDeriv n F e:ℝ):ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext e
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt e
      ((hF.differentiable_iteratedDeriv n (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)) e).hasDerivAt).deriv

/-- With the same geometry and Gaussian field in numerator and denominator,
the normalized compact charged minor at g=1 has the stated finite signed
coefficient at every order. The optional square-integrable probe is retained
inside the numerator average. -/
theorem prepared_normalized_probe_electric_orders {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η] :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ)
      (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
      (W : ℝ→PreparedSample→ℝ) (S : ℝ→PreparedSample→ChargedSpace→L[ℂ]ChargedSpace),
      IsProbabilityMeasure ν ∧ IsIntervalField ν Z ∧
      (∀ {I : Type} [Fintype I] [DecidableEq I] (t : I→IntervalSlot),
        ν.map (fun z i => Z (t i) z)=(formCovariance PhotonHilbert).law (photonFeature ∘ t)) ∧
      let μ := ((normalizedReturn d).prod η).prod ν
      let P := fun e => ∫ y,W e y ∂μ
      (∀ e,0<P e) ∧ (∀ e y, ∃ (hs : Summable (fun q : FourierSpinSlot×FourierSpinSlot => ‖preparedKernel m w 1 e Z y q.1 q.2‖^2))
        (R : ChargedSpace→L[ℂ]ChargedSpace), R*relativeBlock hs=1 ∧ relativeBlock hs*R=1 ∧
        S e y=R*principalDivision hm hw ∧ (W e y:ℂ)=Complex.exp (((1:ℝ):ℂ)*wilsonFirstWeight m w (fun j => (y.1.2 j:ℝ)) (preparedPhase e Z y))*
          fredholmWeight (preparedKernel m w 1 e Z y) hs) ∧
      let empty := (fun i : Empty => i.elim : Empty→ChargedSpace)
      let D := fun k => (∫ y,preparedProbeOrder hm hw hZ empty empty k y ∂μ).re
      (∀ k,iteratedDeriv k P 0=D k) ∧ ∀ {I : Type} [Fintype I] [DecidableEq I]
        (u v : I→ChargedSpace) (f : PreparedSample→ℂ), MemLp f 2 μ →
        let Q := fun e => ∫ y,f y*((W e y:ℂ)*openMinor (S e y) u v) ∂μ
        let A := fun k => ∫ y,f y*preparedProbeOrder hm hw hZ u v k y ∂μ
        (∀ e,Integrable (fun y => f y*((W e y:ℂ)*openMinor (S e y) u v)) μ) ∧
        ∀ k, Integrable (fun y => f y*preparedProbeOrder hm hw hZ u v k y) μ ∧
          iteratedDeriv k Q 0=A k ∧ iteratedDeriv k (fun e => Q e/(P e:ℂ)) 0=normalizedElectricOrder A D k := by
  obtain ⟨ν,Z,W,S,prob,field,hZ,marg,pos,sp,base,obs⟩ := marked_smooth_open_correlations hd hm hw (g:=1) ⟨zero_le_one,le_rfl⟩ η
  letI : IsProbabilityMeasure ν := prob
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let μ := ((normalizedReturn d).prod η).prod ν
  let P := fun e => ∫ y,W e y ∂μ
  have coeff {I : Type} [Fintype I] [DecidableEq I] (u v : I→ChargedSpace) (f : PreparedSample→ℂ) (hf : MemLp f 2 μ) (k : ℕ) :
      Integrable (fun y => f y*preparedProbeOrder hm hw hZ u v k y) μ ∧
      iteratedDeriv k (fun e => ∫ y,f y*((W e y:ℂ)*openMinor (S e y) u v) ∂μ) 0=
        ∫ y,f y*preparedProbeOrder hm hw hZ u v k y ∂μ := by
    have eq := prepared_source_orders hd hm hw η hZ (fun t => marg t) W S (fun e y => (base e y).2) u v
    have ae := eq.mono (fun y h => congrArg (f y * ·) (h k).1)
    obtain ⟨hi,he,_⟩ := (obs u v f hf).2.2 k 0
    exact ⟨hi.congr ae,he.trans (integral_congr_ae ae)⟩
  refine ⟨ν,Z,hZ,W,S,prob,field,@marg,pos,fun e y => (base e y).2,?_⟩
  intro empty D
  have den (k : ℕ) : iteratedDeriv k P 0=D k := by
    have H := (coeff empty empty (fun _ => 1) (memLp_const 1) k).2
    have norm : (fun e => ∫ y,(1:ℂ)*((W e y:ℂ)*openMinor (S e y) empty empty) ∂μ)=fun e => (P e:ℂ) := by
      funext e
      simp [openMinor,P,integral_complex_ofReal]
    rw [norm,ofReal_orders sp] at H
    simpa only [D,one_mul,Complex.ofReal_re] using congrArg Complex.re H
  refine ⟨den,?_⟩
  intro I _ _ u v f hf Q A
  refine ⟨fun e => ((obs u v f hf).2.2 0 e).1,?_⟩
  intro k
  have co := coeff u v f hf
  refine ⟨(co k).1,(co k).2,?_⟩
  have num : (fun j => iteratedDeriv j Q 0)=A := funext fun j => (co j).2
  rw [normalized_electric_response Q P (obs u v f hf).2.1 sp pos k 0,num,funext den]

end UV.WilsonCharge
