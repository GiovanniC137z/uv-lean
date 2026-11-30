import UV.WilsonWienerVacuumLoops
import UV.WilsonWienerChargedLines
import UV.WilsonWienerRawTrace

/-! Absolute summation of the averaged oriented line, retaining the
actual Fourier coefficient of its full spin matrix at the charged shift. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus AddCircle MeasureTheory UV.SectorPlane
open scoped Matrix.Norms.L2Operator ENNReal
attribute [local instance] Real.fact_zero_lt_one
local instance averagedTraceCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance averagedTraceCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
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

private theorem axial_principal_budget {m w : ℝ} (hm : 0<m) (hw : 0≤w) (j : Fin 4) (s : Bool)
    {B : ℝ} {V : Symbol} (v : Represents B V) :
    (∑' k : Frequency, ENNReal.ofReal ((wilsonPrincipal m w k)⁻¹) *
      ENNReal.ofReal ‖mFourierCoeff V (Pi.single j (if s then k j else -(k j)))‖) ≤
      (ENNReal.ofReal (m+4*w)⁻¹*106)*ENNReal.ofReal B := by
  let f := fun a : ℤ => (Pi.single j (if s then a else -a) : Frequency)
  let W := fun a : ℤ => ENNReal.ofReal ‖mFourierCoeff V (f a)‖
  have inj : Function.Injective f := by
    intro a b eq
    have atj := congrFun eq j
    cases s <;> simpa [f] using atj
  have mass : (∑' a,W a)≤ENNReal.ofReal B :=
    (ENNReal.tsum_comp_le_tsum_of_injective inj (fun z => ENNReal.ofReal ‖mFourierCoeff V z‖)).trans v.mass
  let c := ENNReal.ofReal (m+4*w)⁻¹
  have den (k : Frequency) : ENNReal.ofReal ((wilsonPrincipal m w k)⁻¹)=c*ENNReal.ofReal (wilsonChargedFactor k) := by
    rw [←ENNReal.ofReal_mul (by positivity : 0≤(m+4*w)⁻¹)]
    simp only [wilsonPrincipal,wilsonChargedFactor,mul_inv_rev,one_div,mul_comm]
  have slice (a : ℤ) : (∑' k : OrderedHopWinding, ENNReal.ofReal (wilsonChargedFactor (j.insertNth a k))) ≤ 106 := by
    apply (wilson_charged_perpendicular_sum j a).trans
    have h : (106:ℝ)/(1+|(a:ℝ)|) ≤ 106 := div_le_self (by norm_num) (by linarith [abs_nonneg (a:ℝ)])
    simpa using ENNReal.ofReal_le_ofReal h
  change (∑' k : Frequency, ENNReal.ofReal ((wilsonPrincipal m w k)⁻¹)*W (k j))≤_
  calc
    _ = c * ∑' k : Frequency, W (k j)*ENNReal.ofReal (wilsonChargedFactor k) := by
      rw [←ENNReal.tsum_mul_left]; apply tsum_congr; intro k; rw [den]; ac_rfl
    _ ≤ c*(106*∑' a,W a) := by
      apply mul_le_mul_left'
      rw [←(Fin.insertNthEquiv (fun _ : Fin 4 => ℤ) j).tsum_eq,ENNReal.tsum_prod',←ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro a
      change (∑' k : OrderedHopWinding, W ((j.insertNth a k : Frequency) j)*ENNReal.ofReal (wilsonChargedFactor (j.insertNth a k)))≤_
      simp_rw [Fin.insertNth_apply_same]
      rw [ENNReal.tsum_mul_left,mul_comm (106:ℝ≥0∞)]
      exact mul_le_mul_left' (slice a) _
    _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_left' mass _

/-- The common constant bounds the full charged line against the Fourier
budget of *every* multiplier, uniformly in the sign and the axis. -/
theorem averaged_line_budget {m w C B : ℝ} (hm : 0<m) (hw : 0≤w) (hc : 0≤C)
    {S : Frequency → Symbol} {V : Symbol} (v : Represents B V) (j : Fin 4) (s : Bool)
    (hd : ∀ k, Represents (C/(wilsonPrincipal m w k)^2) (fun x => S k x-(wilsonPrincipal m w k:ℂ)⁻¹ • 1)) :
    (∑' k : Frequency, ENNReal.ofReal ‖mFourierCoeff (fun x => S k x*V x)
      (Pi.single j (if s then k j else -(k j)))‖) ≤
      (ENNReal.ofReal C*ENNReal.ofReal (∑' k, ((wilsonPrincipal m w k)⁻¹)^2) +
       ENNReal.ofReal (m+4*w)⁻¹*106)*ENNReal.ofReal B := by
  let p := wilsonPrincipal m w
  let q := fun k : Frequency => (Pi.single j (if s then k j else -(k j)) : Frequency)
  let D := fun k x => S k x-(p k:ℂ)⁻¹ • 1
  let F := fun k x => D k x*V x
  have sub : (∑' k : Frequency, coefficientMass (F k)) ≤
      (ENNReal.ofReal C*ENNReal.ofReal (∑' k,((p k)⁻¹)^2))*ENNReal.ofReal B := by
    have bd := subtracted_line hc hd (0 : Frequency) (fun _ => V) (fun _ => v)
    simpa only [add_zero,F,D,p,ENNReal.ofReal_mul hc,mul_right_comm] using bd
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
  apply (ENNReal.tsum_le_tsum one).trans
  rw [ENNReal.tsum_add,add_mul]
  exact add_le_add sub (axial_principal_budget hm hw j s v)

theorem averaged_line_finite {m w C B : ℝ} (hm : 0<m) (hw : 0≤w) (hc : 0≤C)
    {S : Frequency → Symbol} {V : Symbol} (v : Represents B V) (j : Fin 4) (s : Bool)
    (hd : ∀ k, Represents (C/(wilsonPrincipal m w k)^2) (fun x => S k x-(wilsonPrincipal m w k:ℂ)⁻¹ • 1)) :
    (∑' k : Frequency, ENNReal.ofReal ‖mFourierCoeff (fun x => S k x*V x)
      (Pi.single j (if s then k j else -(k j)))‖)<⊤ :=
  (averaged_line_budget hm hw hc v j s hd).trans_lt (by finiteness)

/-- Fourier extraction keeps the physical signed character on the
fundamental length cell and commutes with the spin trace. -/
theorem shifted_trace_integral (F : Symbol) (regular : Continuous F) (j : Fin 4) (a : ℤ) :
    (∫ x : LengthTorus, wilsonMarkCharacter a (cellLength x j) * (F x).trace) =
      (mFourierCoeff F (Pi.single j (-a))).trace := by
  let tr := (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap
  let q := (Pi.single j (-a) : Frequency)
  have character (x : LengthTorus) : mFourier (-q) x = wilsonMarkCharacter a (cellLength x j) := by
    have ix : -q = Pi.single j a := by simp [q,← Pi.single_neg]
    calc
      _ = mFourier (Pi.single j a) (lengthPoint (cellLength x)) := by rw [ix,(cell_read x).2]
      _ = _ := by simp only [length_axis_character,wave_on_lengthPoint,wilsonMarkCharacter,
        Complex.ofReal_mul,Complex.ofReal_intCast]
  have ig : Integrable (fun x => mFourier (-q) x • F x) :=
    ((mFourier (-q)).continuous.smul regular).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change _ = tr (∫ x, mFourier (-q) x • F x)
  rw [←tr.integral_comp_comm ig]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [map_smul,character,tr,LinearMap.coe_toContinuousLinearMap',
    Matrix.traceLinearMap_apply,smul_eq_mul]

end UV.WilsonWiener
