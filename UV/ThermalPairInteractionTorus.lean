import UV.ThermalPairInteractionFibers
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Physical cubic torus geometry for the finite-volume interaction. Each
nonzero lattice vector has two unit transverse polarizations in the fixed
spatial carrier. Haar measure is multiplied by L³ and each mode by V⁻¹ᐟ². -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open MeasureTheory Real UV.SectorPlane
open scoped ComplexConjugate RealInnerProductSpace

abbrev Torus := UnitAddTorus (Fin 3)
abbrev Space := Fin 3 × Torus
abbrev NonzeroWave := {n : OrderedHopWinding // n≠0}

attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def haar : Measure Torus := volume
instance : IsProbabilityMeasure haar := by unfold haar; infer_instance

def measure (L : ℝ) : Measure Space := ENNReal.ofReal (L^3) • Measure.count.prod haar

instance (L : ℝ) : IsFiniteMeasure (measure L) := by
  constructor
  rw [measure,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- Total mass of the component integration, equal to three copies of the
spatial volume. -/
theorem volume (L : ℝ) (hL : 0<L) : (measure L).real Set.univ=3*L^3 := by
  simp [Measure.real,measure,Measure.prod_apply,measure_univ,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_pos hL 3).le,mul_comm]

def position (L : ℝ) (z : Space) : ChargeSpatialMomentum :=
  WithLp.toLp 2 (fun i => L*((AddCircle.measurableEquivIco (1:ℝ) 0 (z.2 i)).val))

theorem position_measurable (L : ℝ) : Measurable (position L) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply measurable_pi_lambda
  intro i
  exact measurable_const.mul (measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1:ℝ) 0).measurable.comp ((measurable_pi_apply i).comp measurable_snd)))

def direction (z : Space) : UnitVector ChargeSpatialMomentum :=
  ⟨EuclideanSpace.single z.1 1,by simp⟩

theorem direction_measurable : Measurable direction := by
  let a (i : Fin 3) : UnitVector ChargeSpatialMomentum := ⟨EuclideanSpace.single i 1,by simp⟩
  exact (Measurable.of_discrete (f:=a)).comp measurable_fst

private def momentum (d : ℝ) (k : {n : OrderedHopWinding // n≠0}) :=
  orderedTorusMomentum (fun _ => d) k.val

private theorem momentum_ne {d : ℝ} (hd : 0<d) (k : {n : OrderedHopWinding // n≠0}) : momentum d k≠0 :=
  norm_ne_zero_iff.mp (photonFrequency_pos hd (0,k)).ne'

private instance : Fact (Module.finrank ℝ ChargeSpatialMomentum=2+1) := ⟨finrank_euclideanSpace_fin⟩

private def basis {d : ℝ} (hd : 0<d) (k : {n : OrderedHopWinding // n≠0}) :=
  OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜:=ℝ) 2 (momentum_ne hd k)

def polarization {d : ℝ} (hd : 0<d) (j : MaxwellMode) : UnitVector ChargeSpatialMomentum :=
  ⟨(basis hd j.2 j.1).val,(basis hd j.2).orthonormal.norm_eq_one j.1⟩

theorem polarization_transverse {d : ℝ} (hd : 0<d) (j : MaxwellMode) :
    ⟪orderedTorusMomentum (fun _ => d) j.2.val,(polarization hd j).val⟫=0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (basis hd j.2 j.1).property

private theorem polarization_orthogonal {d : ℝ} (hd : 0<d) (k : {n : OrderedHopWinding // n≠0}) (a b : Fin 2) :
    ∑ c, (polarization hd (b,k)).val c*(polarization hd (a,k)).val c=if a=b then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (basis hd k).orthonormal a b
  change inner ℝ (polarization hd (a,k)).val (polarization hd (b,k)).val=_ at h
  simpa [EuclideanSpace.inner_eq_star_dotProduct,dotProduct] using h

/-- The signed pair of torus wave numbers has one common transverse
projector. Each of its two unit frames resolves that same projector. -/
theorem polarization_resolution {d : ℝ} (hd : 0<d) (k : NonzeroWave)
    (x y : ChargeSpatialMomentum) :
    (∑ a : Fin 2, inner ℝ x (polarization hd (a,k)).val*inner ℝ (polarization hd (a,k)).val y) =
      inner ℝ x ((ℝ ∙ momentum d k)ᗮ.starProjection y) := by
  have e := congrArg (fun z : (ℝ ∙ momentum d k)ᗮ => inner ℝ x z)
    ((basis hd k).orthogonalProjection_eq_sum y)
  simpa only [Submodule.starProjection_apply,Submodule.coe_sum,Submodule.coe_smul,inner_sum,
    inner_smul_right,smul_eq_mul,mul_comm] using e.symm

theorem polarization_opposite {d : ℝ} (hd : 0<d) (k : NonzeroWave)
    (x y : ChargeSpatialMomentum) :
    let k' : NonzeroWave := ⟨-k.val,neg_ne_zero.mpr k.property⟩
    (∑ a : Fin 2, inner ℝ x (polarization hd (a,k')).val*inner ℝ (polarization hd (a,k')).val y) =
      ∑ a : Fin 2, inner ℝ x (polarization hd (a,k)).val*inner ℝ (polarization hd (a,k)).val y := by
  intro k'
  have eq : momentum d k' = -momentum d k := by
    ext i
    change d*((-k.val) i:ℝ) = -(d*(k.val i:ℝ))
    simp [Pi.neg_apply]
  have h : (ℝ ∙ momentum d k') = ℝ ∙ momentum d k := by
    rw [eq]
    simpa only [neg_one_smul] using
      (Submodule.span_singleton_smul_eq (R := ℝ) (isUnit_one.neg) (momentum d k))
  rw [polarization_resolution hd k',polarization_resolution hd k]
  simp [h]

def vectorWave {d : ℝ} (hd : 0<d) (L : ℝ) (j : MaxwellMode) (f : C(Torus,ℂ)) : C(Space,ℂ) where
  toFun z := (((polarization hd j).val z.1 /sqrt (L^3):ℝ):ℂ) * f z.2
  continuous_toFun :=
    (continuous_of_discreteTopology (f:=fun i : Fin 3 => (((polarization hd j).val i /sqrt (L^3):ℝ):ℂ))).comp
      continuous_fst |>.mul (f.continuous.comp continuous_snd)

def wave {d : ℝ} (hd : 0<d) (L : ℝ) (j : MaxwellMode) : C(Space,ℂ) :=
  vectorWave hd L j (UnitAddTorus.mFourier j.2.val)

def mode {d : ℝ} (hd : 0<d) (L : ℝ) (j : MaxwellMode) : Lp ℂ 2 (measure L) :=
  ContinuousMap.toLp 2 (measure L) ℂ (wave hd L j)

private theorem character_inner (k l : OrderedHopWinding) :
    ∫ x, UnitAddTorus.mFourier l x*conj (UnitAddTorus.mFourier k x) ∂haar=if k=l then 1 else 0 :=
  (ContinuousMap.inner_toLp haar (UnitAddTorus.mFourier k) (UnitAddTorus.mFourier l)).symm.trans
    (orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier k l)

theorem vector_inner {d : ℝ} (hd : 0<d) (L : ℝ) (j l : MaxwellMode) (F G : C(Torus,ℂ)) :
    inner ℂ (ContinuousMap.toLp 2 (measure L) ℂ (vectorWave hd L j F))
      (ContinuousMap.toLp 2 (measure L) ℂ (vectorWave hd L l G))=((ENNReal.ofReal (L^3)).toReal:ℂ) *
      ∑ c : Fin 3, (((polarization hd l).val c/sqrt (L^3)*( (polarization hd j).val c/sqrt (L^3)):ℝ):ℂ)*
        (∫ x,G x*conj (F x) ∂haar) := by
  rw [ContinuousMap.inner_toLp,measure,integral_smul_measure,Complex.real_smul]
  congr 1
  let f := fun z : Space => vectorWave hd L l G z * conj (vectorWave hd L j F z)
  have hf : Continuous f := (vectorWave hd L l G).continuous.mul (Complex.continuous_conj.comp (vectorWave hd L j F).continuous)
  rw [integral_prod f (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),integral_count]
  apply Finset.sum_congr rfl
  intro c _
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp [f,vectorWave]; rw [map_mul,Complex.conj_ofReal]; push_cast; ring

/-- The character used by the magnetic spatial projection is the same
angular-frequency exponential as in the smeared fermion field, evaluated
at the representative of the physical cube of side L. -/
theorem physical_character {L : ℝ} (hL : 0<L) (k : OrderedHopWinding) (z : Space) :
    UnitAddTorus.mFourier k z.2 = Complex.exp (Complex.I*(inner ℝ
      (orderedTorusMomentum (fun _ => 2*π/L) k) (position L z):ℂ)) := by
  let ξ (i : Fin 3) := ((AddCircle.measurableEquivIco (1:ℝ) 0 (z.2 i)).val)
  have proj (i) : (ξ i : UnitAddCircle) = z.2 i := (AddCircle.equivIco (1:ℝ) 0).symm_apply_apply _
  have c (i) : fourier (k i) (z.2 i)=Complex.exp (Complex.I*(2*π*(k i:ℝ)*ξ i:ℝ)) := by
    rw [←proj i,fourier_coe_apply]
    dsimp only [ξ]; push_cast; ring_nf
  change ∏ i, fourier (k i) (z.2 i)=_
  simp_rw [c]
  rw [←Complex.exp_sum,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  unfold dotProduct
  push_cast
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change Complex.I*(2*Real.pi*(k i:ℂ)*(ξ i:ℂ))=Complex.I*(((L*ξ i:ℝ):ℂ)*(((2*Real.pi/L)*(k i:ℝ):ℝ):ℂ))
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hL.ne']

theorem vector_orthonormal {d L : ℝ} (hd : 0<d) (hL : 0<L)
    (f : {n : OrderedHopWinding // n≠0} → C(Torus,ℂ))
    (hf : ∀ k l, (∫ x,f l x*conj (f k x) ∂haar)=if k.val=l.val then 1 else 0) :
    Orthonormal ℂ (fun j : MaxwellMode => ContinuousMap.toLp 2 (measure L) ℂ (vectorWave hd L j (f j.2))) := by
  rw [orthonormal_iff_ite]
  rintro ⟨a,k⟩ ⟨b,l⟩
  rw [vector_inner,hf,ENNReal.toReal_ofReal (pow_pos hL 3).le]
  by_cases h : k=l
  · subst l
    simp only [if_true,mul_one,Prod.mk.injEq,and_true]
    have ident (x y : ℝ) : x/sqrt (L^3)*(y/sqrt (L^3))=(x*y)/(L^3) := by
      rw [div_mul_div_comm,←sq,sq_sqrt (pow_pos hL 3).le]
    simp_rw [ident]
    rw [←Complex.ofReal_sum,←Finset.sum_div,polarization_orthogonal]
    by_cases e : a=b <;> simp [e,Complex.ofReal_ne_zero.mpr hL.ne']
  · have diff : k.val≠l.val := fun h' => h (Subtype.ext h')
    simp [diff,h]

theorem modes_orthonormal {d L : ℝ} (hd : 0<d) (hL : 0<L) : Orthonormal ℂ (mode hd L) :=
  vector_orthonormal hd hL (fun k => UnitAddTorus.mFourier k.val) (fun k l => character_inner k.val l.val)

end UV.ThermalPair.Smeared.Interaction.Cube
