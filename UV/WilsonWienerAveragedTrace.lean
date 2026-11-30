import UV.WilsonWienerVacuumLoops
import UV.WilsonWienerChargedLines
import UV.WilsonWienerRawTrace

/-! Absolute summation of the averaged oriented line, retaining the
actual Fourier coefficient of its full spin matrix at the charged shift. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus AddCircle MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem Represents.continuous {B : ℝ} {F : Symbol} (h : Represents B F) : Continuous F := by
  obtain ⟨a,s,_,read⟩ := h
  rw [←funext read]
  exact continuous_tsum (fun n => (mFourier n).continuous.smul continuous_const) s
    (fun n x => by simp only [norm_smul,norm_character,one_mul,le_refl])

private theorem coeff_add_scale {G V : Symbol} (cs : Continuous G) (cv : Continuous V) (c : ℂ) (q : Frequency) :
    mFourierCoeff (fun x => G x+c • V x) q=mFourierCoeff G q+c • mFourierCoeff V q := by
  have iG : Integrable (fun x => mFourier (-q) x • G x) := ((mFourier (-q)).continuous.smul cs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iCV : Integrable (fun x => c • (mFourier (-q) x • V x)) :=
    (continuous_const.smul ((mFourier (-q)).continuous.smul cv)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ x, mFourier (-q) x • (G x+c • V x))=_
  calc
    _ = ∫ x, (mFourier (-q) x • G x + c • (mFourier (-q) x • V x)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp only [smul_add, smul_comm _ c]
    _ = _ := by rw [integral_add iG iCV,integral_smul]; rfl

private theorem axial_principal_finite {m w : ℝ} (hm : 0<m) (hw : 0≤w) (j : Fin 4) (s : Bool)
    {B : ℝ} {V : Symbol} (v : Represents B V) :
    (∑' k : Frequency, ENNReal.ofReal ((wilsonPrincipal m w k)⁻¹) *
      ENNReal.ofReal ‖mFourierCoeff V (Pi.single j (if s then k j else -(k j)))‖)<⊤ := by
  let W := fun a : ℤ => ENNReal.ofReal ‖mFourierCoeff V (Pi.single j (if s then a else -a))‖
  have inj : Function.Injective (fun a : ℤ => (Pi.single j (if s then a else -a) : Frequency)) := by
    intro a b eq
    have atj := congrFun eq j
    cases s <;> simpa using atj
  have sc := v.coefficient_bound.1.comp_injective inj
  have fin : (∑' a,W a)<⊤ := by
    rw [←ENNReal.ofReal_tsum_of_nonneg (f:=fun a => ‖mFourierCoeff V (Pi.single j (if s then a else -a))‖)
      (fun _ => norm_nonneg _) sc]
    exact ENNReal.ofReal_lt_top
  let c := ENNReal.ofReal (m+4*w)⁻¹
  have den (k : Frequency) : ENNReal.ofReal ((wilsonPrincipal m w k)⁻¹)=c*ENNReal.ofReal (wilsonChargedFactor k) := by
    rw [←ENNReal.ofReal_mul (by positivity : 0≤(m+4*w)⁻¹)]
    simp only [wilsonPrincipal,wilsonChargedFactor,mul_inv_rev,one_div,mul_comm]
  obtain ⟨A,finite,applyBound⟩ := wilson_shared_charged_uniform 1 j W fin
  let e : Frequency ≃ (Fin 1 → Frequency) :=
    ⟨fun k _ => k,fun z => z 0,fun _ => rfl,fun z => funext fun i => congrArg z (Subsingleton.elim 0 i)⟩
  have plain : (∑' k : Frequency,W (k j)*ENNReal.ofReal (wilsonChargedFactor k))≤A := by
    have h := applyBound (fun _ => true) 0
    rw [←e.tsum_eq] at h
    simpa [e] using h
  change (∑' k : Frequency, ENNReal.ofReal ((wilsonPrincipal m w k)⁻¹)*W (k j))<⊤
  calc
    _ = c*∑' k : Frequency,W (k j)*ENNReal.ofReal (wilsonChargedFactor k) := by
      rw [←ENNReal.tsum_mul_left]; apply tsum_congr; intro k
      rw [den]; ac_rfl
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (plain.trans_lt finite)

/-- With the length average taken first, even a nonzero oriented scalar
spin trace has a summable carrier loop. This estimate includes the full
matrix inverse and holds for every Wiener multiplier. -/
theorem averaged_line_finite {m w C B : ℝ} (hm : 0<m) (hw : 0≤w) (hc : 0≤C)
    {S : Frequency → Symbol} {V : Symbol} (v : Represents B V) (j : Fin 4) (s : Bool)
    (hd : ∀ k, Represents (C/(wilsonPrincipal m w k)^2) (fun x => S k x-(wilsonPrincipal m w k:ℂ)⁻¹ • 1)) :
    (∑' k : Frequency, ENNReal.ofReal ‖mFourierCoeff (fun x => S k x*V x)
      (Pi.single j (if s then k j else -(k j)))‖)<⊤ := by
  let p := wilsonPrincipal m w
  let q := fun k : Frequency => (Pi.single j (if s then k j else -(k j)) : Frequency)
  let D := fun k x => S k x-(p k:ℂ)⁻¹ • 1
  let F := fun k x => D k x*V x
  have sub : (∑' k : Frequency, coefficientMass (F k))<⊤ := by
    have bd := subtracted_line hc hd (0 : Frequency) (fun _ => V) (fun _ => v)
    exact (by simpa only [add_zero,F,D,p] using bd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  have one (k) : ENNReal.ofReal ‖mFourierCoeff (fun x => S k x*V x) (q k)‖ ≤
      coefficientMass (F k) + ENNReal.ofReal ((p k)⁻¹)*ENNReal.ofReal ‖mFourierCoeff V (q k)‖ := by
    have eq : (fun x => S k x*V x)=(fun x => F k x+(p k:ℂ)⁻¹ • V x) := by
      funext x; simp only [F,D,sub_mul,smul_mul_assoc,one_mul,sub_add_cancel]
    have pos : 0<p k := by dsimp [p,wilsonPrincipal]; positivity
    rw [eq,coeff_add_scale ((hd k).product v).continuous v.continuous]
    apply (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg pos.le,
      ENNReal.ofReal_mul (inv_nonneg.mpr pos.le)]
    exact add_le_add_right (ENNReal.le_tsum (q k) (f:=fun z => ENNReal.ofReal ‖mFourierCoeff (F k) z‖)) _
  apply (ENNReal.tsum_le_tsum one).trans_lt
  rw [ENNReal.tsum_add]
  exact ENNReal.add_lt_top.mpr ⟨sub,axial_principal_finite hm hw j s v⟩

end UV.WilsonWiener
