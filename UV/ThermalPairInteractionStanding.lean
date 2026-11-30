import UV.ThermalPairInteractionTorus

/-! Real cosine and sine photon standing modes on the same physical
three-torus and their Hilbert-self-adjoint magnetic current projections. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open MeasureTheory Real UV.SectorPlane ContinuousLinearMap
open scoped ComplexConjugate ComplexInnerProductSpace


private def index : OrderedHopWinding → ℕ := (Countable.exists_injective_nat OrderedHopWinding).choose
private theorem index_injective : Function.Injective index := (Countable.exists_injective_nat OrderedHopWinding).choose_spec

private theorem not_opposite (k : NonzeroWave) : k.val ≠ -k.val := by
  intro h
  apply k.property
  funext i
  have e := congrFun h i
  change k.val i = -k.val i at e
  change k.val i = 0
  omega

/-- Opposite wave numbers use the two real quadratures. Either ordering
of a reciprocal pair gives an orthonormal real basis of its harmonic plane. -/
def amplitude (k : OrderedHopWinding) : ℂ :=
  if index k < index (-k) then (sqrt 2:ℂ)⁻¹ else Complex.I*(sqrt 2:ℂ)⁻¹

theorem amplitude_opposite (k : NonzeroWave) :
    let c : ℂ := (sqrt 2:ℂ)⁻¹
    (amplitude k.val=c ∧ amplitude (-k.val)=Complex.I*c) ∨
      (amplitude k.val=Complex.I*c ∧ amplitude (-k.val)=c) := by
  intro c
  have different : index k.val≠index (-k.val) := fun h => not_opposite k (index_injective h)
  rcases lt_or_gt_of_ne different with h|h
  · left
    simp [amplitude,h,h.not_gt,c]
  · right
    simp [amplitude,h,h.not_gt,c]

def standingScalar (k : NonzeroWave) : C(Torus,ℂ) :=
  amplitude k.val • UnitAddTorus.mFourier k.val+conj (amplitude k.val) • UnitAddTorus.mFourier (-k.val)

theorem standing_real (k : NonzeroWave) (x : Torus) : conj (standingScalar k x)=standingScalar k x := by
  change conj (amplitude k.val*_+conj (amplitude k.val)*_)=_
  change conj (amplitude k.val*UnitAddTorus.mFourier k.val x+conj (amplitude k.val)*UnitAddTorus.mFourier (-k.val) x)=
    amplitude k.val*UnitAddTorus.mFourier k.val x+conj (amplitude k.val)*UnitAddTorus.mFourier (-k.val) x
  rw [UnitAddTorus.mFourier_neg,map_add,map_mul,map_mul,Complex.conj_conj,Complex.conj_conj,add_comm]

private theorem standing_inner (k l : NonzeroWave) :
    (∫ x,standingScalar l x*conj (standingScalar k x) ∂haar)=if k.val=l.val then 1 else 0 := by
  let U := ContinuousMap.toLp (E:=ℂ) 2 haar ℂ
  have he (p q : OrderedHopWinding) :
      inner ℂ (U (UnitAddTorus.mFourier p)) (U (UnitAddTorus.mFourier q))=if p=q then 1 else 0 :=
    orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier p q
  rw [←ContinuousMap.inner_toLp]
  change inner ℂ (U _) (U _)=_
  simp only [standingScalar,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,he,
    Complex.conj_conj,neg_inj]
  have sq : ((sqrt 2:ℂ)⁻¹)^2=(2:ℂ)⁻¹ := by
    rw [inv_pow,←Complex.ofReal_pow,sq_sqrt (by norm_num : (0:ℝ)≤2)]; norm_num
  by_cases h : k.val=l.val
  · have e : k=l := Subtype.ext h
    subst l
    simp only [if_true,if_neg (not_opposite k),if_neg (Ne.symm (not_opposite k)),mul_one,mul_zero,zero_add,add_zero]
    unfold amplitude
    split <;> simp only [map_inv₀,Complex.conj_ofReal,map_mul,Complex.conj_I]
    all_goals ring_nf; simp [sq]
  · by_cases opp : k.val = -l.val
    · have rev : -k.val=l.val := by rw [opp,neg_neg]
      have fresh := index_injective.ne (not_opposite l)
      simp only [if_neg h,if_pos opp,if_pos rev,mul_one,mul_zero,zero_add,add_zero]
      rw [opp]
      unfold amplitude
      rw [neg_neg]
      rcases lt_or_gt_of_ne fresh with lt|gt
      · simp only [if_neg lt.not_gt,if_pos lt,map_mul,map_inv₀,Complex.conj_I,Complex.conj_ofReal]; ring
      · simp only [if_neg gt.not_gt,if_pos gt,map_mul,map_inv₀,Complex.conj_I,Complex.conj_ofReal]; ring
    · have rev : -k.val≠l.val := fun e => opp (by rw [←e,neg_neg])
      simp [h,opp,rev]

theorem amplitude_nonzero (k : OrderedHopWinding) : amplitude k ≠ 0 := by
  unfold amplitude
  split <;> simp [Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne']

/-- A real standing mode has nonzero amplitude at its own signed wave
number, with the Fourier coefficient computed against normalized Haar. -/
theorem standing_character_coefficient (k : NonzeroWave) (q : OrderedHopWinding) :
    (∫ x,UnitAddTorus.mFourier q x*conj (standingScalar k x) ∂haar)=
      conj (amplitude k.val)*(if k.val=q then 1 else 0)+amplitude k.val*(if -k.val=q then 1 else 0) := by
  let U := ContinuousMap.toLp (E:=ℂ) 2 haar ℂ
  have he (a b : OrderedHopWinding) :
      inner ℂ (U (UnitAddTorus.mFourier a)) (U (UnitAddTorus.mFourier b))=if a=b then 1 else 0 :=
    orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier a b
  rw [←ContinuousMap.inner_toLp]
  change inner ℂ (U _) (U _)=_
  simp only [standingScalar,map_add,map_smul,inner_add_left,inner_smul_left,he,Complex.conj_conj]

theorem standing_character_at_mode (k : NonzeroWave) :
    (∫ x,UnitAddTorus.mFourier k.val x*conj (standingScalar k x) ∂haar)=conj (amplitude k.val) := by
  rw [standing_character_coefficient]
  simp [Ne.symm (not_opposite k)]

def standingMode {d : ℝ} (hd : 0<d) (L : ℝ) (j : MaxwellMode) : Lp ℂ 2 (measure L) :=
  ContinuousMap.toLp 2 (measure L) ℂ (vectorWave hd L j (standingScalar j.2))

theorem standing_modes_orthonormal {d L : ℝ} (hd : 0<d) (hL : 0<L) : Orthonormal ℂ (standingMode hd L) :=
  vector_orthonormal hd hL standingScalar standing_inner

theorem standing_mode_real {d : ℝ} (hd : 0<d) (L : ℝ) (j : MaxwellMode) :
    ∀ᵐ z ∂measure L, conj (standingMode hd L j z)=standingMode hd L j z := by
  filter_upwards [(vectorWave hd L j (standingScalar j.2)).coeFn_toLp (p:=2) (𝕜:=ℂ) (measure L)] with z hz
  change (ContinuousMap.toLp 2 (measure L) ℂ (vectorWave hd L j (standingScalar j.2))) z = _ at hz
  change conj ((ContinuousMap.toLp 2 (measure L) ℂ (vectorWave hd L j (standingScalar j.2))) z)=_
  rw [hz]
  change conj (((_:ℝ):ℂ)*standingScalar j.2 z.2)=standingMode hd L j z
  rw [map_mul,Complex.conj_ofReal,standing_real]
  exact hz.symm

theorem projected_real_selfadjoint {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {d V κ r : ℝ} (p : X → ChargeSpatialMomentum) (u : X → UnitVector ChargeSpatialMomentum)
    (v : Lp ℂ 2 μ) (hv : ∀ᵐ x ∂μ, conj (v x)=v x) :
    (projection d V κ r p u v).adjoint = projection d V κ r p u v := by
  let F := fun x => conj (v x) • current d V κ r (p x) (u x)
  change adjoint (∫ x,F x ∂μ)=∫ x,F x ∂μ
  by_cases hi : Integrable F μ
  · let A : EndOp →L⋆[ℂ] EndOp := adjoint.toContinuousLinearEquiv.toContinuousLinearMap
    change A (∫ x,F x ∂μ)=_
    rw [←integral_comp_commSL (L:=A) (by intro b c; simp) hi]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    change star (conj (v x) • (torusCurrent d V κ r (p x) (u x)+star (torusCurrent d V κ r (p x) (u x))))=_
    rw [star_smul,star_add,star_star,add_comm]
    simp only [F,current,Complex.star_def,hx]
  · rw [integral_undef hi,map_zero]

end UV.ThermalPair.Smeared.Interaction.Cube
