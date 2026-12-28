import UV.OpticalEndpointFaces

/-! Strip off the transverse derivative powers only. The instantaneous line is the difference of scalar endpoint primitives even when the radius is only continuous. -/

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

def multiplicity : Tip→ℕ
  | .space | .bulk _ => 1
  | .moving _ d => d
  | _ => 0

def readField (p : M.Path) (t : ℝ) (z : Photon) : Tip→ℂ
  | .space | .bulk _ => ((exp (-(M.width (p.val t)*‖M.momentum z.1‖))*sqrt (M.lineT z)):ℂ)*
        UV.openingFourierWave z.2 t
  | .gauss => M.halfG p t z
  | .test f => f.f z
  | .moving U _ => U.value (p.val t) t z

def oriented (e : Bool) (p : M.Path) (t : ℝ) (z : Photon) (a : Tip) : ℂ :=
  if e then conj (M.readField p t z a) else M.readField p t z a

theorem stripping (e : Bool) (p : M.Path) (t : ℝ) (z : Photon) (a : Tip) :
    M.face e p t z a = (M.pulse (p.val t):ℂ)^multiplicity a*M.oriented e p t z a := by
  cases e <;> cases a <;> simp [face,oriented,multiplicity,tip,packed,readField,trans,mul_assoc]

def wideRead (e : Bool) (p : M.Path) (t : ℝ) (z : Beam) (d : Tip) :=
  (M.ratioAt z d:ℂ)*((vertical (M.aperture p t) z.2 d:ℂ)*M.oriented e p t z.1 d)

theorem strip_beam (e : Bool) (p : M.Path) (t : ℝ) (z : Beam) (d : Tip) :
    M.beamEnd e p t z d = (M.pulse (p.val t):ℂ)^multiplicity d*M.wideRead e p t z d := by
  rw [beamEnd,stripping,wideRead]
  ring

variable {n : ℕ}

def degree (A : Bundle n) := (A.ids.map fun i=>multiplicity (A.tip i)).sum
def fields (e : Bool) (A : Bundle n) (p : M.Path) (t : ℝ) (z : Modes4 n) :=
  (A.ids.map fun i=>M.wideRead e p t (z i) (A.tip i)).prod

theorem transverse_count (e : Bool) (A : Bundle n) (p : M.Path) (t : ℝ) (z : Modes4 n) :
    M.tips e A p t z=(M.pulse (p.val t):ℂ)^degree A*M.fields e A p t z := by
  rcases A with ⟨l,a⟩
  simp only [tips,degree,fields]
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons,pow_add,ih]
    rw [M.strip_beam]
    ring

theorem link (p : M.Path) (z : Photon) (s t : ℝ) :
    M.primitive p t z-M.primitive p s z =
      scalarEnd (M.aperture p) s t z.2 (M.momentum z.1) := by
  have h : Continuous (M.aperture p) := M.width_c.comp p.val.continuous
  have c := (Complex.continuous_ofReal.comp (continuous_exp.comp
    (h.neg.mul (continuous_const (y:=‖M.momentum z.1‖))))).mul
      (UV.opening_fourier_wave_continuous z.2)
  exact intervalIntegral.integral_interval_sub_left
    (c.intervalIntegrable (μ:=volume) 0 t) (c.intervalIntegrable 0 s)

theorem gauss_link (p : M.Path) (z : Photon) (s t : ℝ) :
    M.halfG p t z - M.halfG p s z =
      (if z.1=0 then 0 else scalarEnd (M.aperture p) s t z.2 (M.momentum z.1) /
        (‖M.momentum z.1‖:ℂ)) := by
  unfold halfG
  split
  · exact sub_zero _
  rw [←sub_div,M.link]

end Model

end UV.OpticalMoment
