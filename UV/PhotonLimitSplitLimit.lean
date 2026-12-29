import UV.PhotonLimitCell
import UV.PhotonLimitSplitIdentify

/-! Removal of the cut-panel approximation for the actual, unexpanded, unnormalized neutral amplitude. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
variable (S:Cell)

variable (c L:ℝ)
def tested (v:Deck) (n:ℕ):Sheet Triple where
  j _ p:=emit n (path S.pos S.a c p.1) p.2
  mj k:=charge_joint S.pos S.a c n k
  p:=emit n v
  mp:=emit_m n v

def cooked (v:Deck) (n:ℕ) (x:Triple):ℂ:=
  (S.params L).weight (S.tested c v n) x

theorem cook_m (v:Deck) (n:ℕ):Measurable (S.cooked c L v n):=
  (Complex.measurable_ofReal.comp ((S.params L).value_m (S.tested c v n)).exp).mul
    (character_cont.measurable.comp (emit_m n v))

theorem cook_limit (v:Deck) (u:Input) (a:Fits S.pos c v u):
    Tendsto (fun n=>∫ x,S.cooked c L v n x ∂noise) atTop (𝓝 (S.raw L u)):=by
  exact (stable S.pos S.ha c).weight (S.params L)
    (U:=S.tested c v) (V:=S.target u)
    ⟨fun _ _ _ _=>rfl,fun _ P=>(full_probe S.pos S.ha P).symm,
      v,u,a,fun _ _=>rfl,EventuallyEq.rfl⟩

theorem cook_eq (v:Deck) (n:ℕ) (z:Triple):
    S.cooked c L v n z=
    (exp (logAt S.m S.σ S.g S.R L S.q
      (Vacuum.read S.R (scenery S.pos S.a c (panels n) z))):ℂ)*character (emit n v z):=by
  have e:(S.tested c v n).lines z=Vacuum.read S.R (scenery S.pos S.a c (panels n) z):=
    funext fun _=>funext fun P=>(charge_eval S.pos S.a c z n P).symm
  rw [cooked,Params.weight,Params.value,e]
  rfl

theorem cook_b (v:Deck) (n:ℕ) (x:Triple):
    ‖S.cooked c L v n x‖≤exp (S.params L).size:=by
  rw [cooked,Params.weight,norm_mul,character,Complex.norm_exp_ofReal_mul_I,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr ((le_abs_self _).trans ((S.params L).value_le _ _))

end Cell
end UV.PhotonLimit
