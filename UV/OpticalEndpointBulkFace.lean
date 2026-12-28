import UV.OpticalEndpointBulkDispersion
import UV.OpticalEndpointBulkPlancherel

/-! Real vertical factors at the actual radius. An ordinary boundary insertion has support only at the atom. A bulk mark has zero value there. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
def vertical (a η : ℝ) : Tip→ℝ
  | .bulk H => H.read a η
  | _ => wall η

def ratioAt (z : Beam) : Tip→ℝ
  | .bulk _ => M.attenuate z
  | _ => 1

theorem vertical_m {Ω : Type*} [MeasurableSpace Ω] {a η : Ω→ℝ}
    (m : Measurable a) (n : Measurable η) (d : Tip) :
    Measurable (fun u=>vertical (a u) (η u) d) := by
  cases d with
  | bulk H=>
    simp only [vertical]
    change Measurable (Function.uncurry H.read ∘ (fun u=>(a u,η u)))
    exact H.read_c.measurable.comp (m.prodMk n)
  | _=>simp only [vertical]; exact wall_m.comp n

theorem vertical_c {a : ℝ→ℝ} (c : Continuous a) (η : ℝ) (d : Tip) :
    Continuous (fun t=>vertical (a t) η d) := by
  cases d with
  | bulk H=>exact H.read_c.comp (c.prodMk continuous_const)
  | _=>exact continuous_const

theorem vertical_mass {a : ℝ} (ha : 0<a) (d : Tip) :
    (∫⁻ η,ENNReal.ofReal (vertical a η d ^ 2) ∂normals)=1 := by
  cases d with
  | bulk H=>exact H.read_mass ha
  | _=>exact wall_mass

theorem ratio_m (d : Tip) : Measurable (fun z=>M.ratioAt z d) := by
  cases d with
  | bulk _=>exact M.attenuate_m
  | _=>exact measurable_const

theorem ratio_band (z : Beam) (d : Tip) : M.ratioAt z d ∈ Icc (0:ℝ) 1 := by
  cases d with
  | bulk _=>exact ⟨(M.attenuate_band z).1,(M.attenuate_band z).2.1⟩
  | _=>exact ⟨zero_le_one,le_rfl⟩

def beamEnd (e : Bool) (p : M.Path) (t : ℝ) (z : Beam) (d : Tip) :=
  (M.ratioAt z d:ℂ)*((vertical (M.aperture p t) z.2 d:ℂ)*M.face e p t z.1 d)

theorem beam_m {Ω : Type*} [MeasurableSpace Ω] {p : Ω→M.Path} {t : Ω→ℝ} {z : Ω→Beam}
    (hp : Measurable p) (ht : Measurable t) (hz : Measurable z) (d : Tip) (e : Bool) :
    Measurable (fun u=>M.beamEnd e (p u) (t u) (z u) d) :=
  (Complex.measurable_ofReal.comp ((M.ratio_m d).comp hz)).mul
    ((Complex.measurable_ofReal.comp
      (vertical_m (M.width_meas.comp (M.eval_m hp ht)) hz.snd d)).mul (M.face_m hp ht hz.fst d e))

theorem beam_point (e : Bool) (p : M.Path) (t : ℝ) (z : Beam) (d : Tip) :
    ‖M.beamEnd e p t z d‖ₑ ^ 2 ≤
      ‖M.face e p t z.1 d‖ₑ^2 * ENNReal.ofReal (vertical (M.aperture p t) z.2 d ^ 2) := by
  have h:=M.ratio_band z d
  rw [beamEnd,←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm,
    ←ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.ofReal_pow (norm_nonneg _),
    ←ENNReal.ofReal_mul (sq_nonneg _),norm_mul,Complex.norm_real,Real.norm_of_nonneg h.1]
  apply ENNReal.ofReal_le_ofReal
  refine (pow_le_pow_left₀ (mul_nonneg h.1 (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) h.2) 2).trans_eq ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]

theorem beam_cost {p : M.Path} (hp : M.inside p) {t : ℝ} (ht : t∈Icc (0:ℝ) M.T)
    (d : Tip) (e : Bool) :
    (∫⁻ z,‖M.beamEnd e p t z d‖ₑ^2 ∂beamLaw)≤M.pay M.lineCost p := by
  have m := M.face_m (p:=fun _=>p) (t:=fun _=>t)
    measurable_const measurable_const (measurable_id (α:=Photon)) d e
  have n:=vertical_m (a:=fun _=>M.aperture p t) measurable_const (measurable_id (α:=ℝ)) d
  refine (lintegral_mono (μ:=beamLaw) (fun z=>M.beam_point e p t z d)).trans ?_
  simp only [id_eq] at m n
  rw [beamLaw,lintegral_prod_mul (μ:=photonLaw) (ν:=normals) (m.enorm.pow_const (2:ℕ)).aemeasurable
    (n.pow_const (2:ℕ)).ennreal_ofReal.aemeasurable,vertical_mass (a:=M.aperture p t) (M.width_pos (p.property t ht)),mul_one]
  exact M.face_cost hp ht d e

end Model

end UV.OpticalMoment
