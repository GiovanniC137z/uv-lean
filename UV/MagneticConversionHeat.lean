import UV.MagneticConversionSpin

/-! A physical pair at total momentum P and antiparticle momentum l has independent heat factors for P−l and l. The spin sum does not identify their displacements. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane
local notation "S" => Spatial

def two (P l:S):=‖P-l‖^2+‖l‖^2
theorem two_nonneg (P l:S):0≤two P l:=by unfold two;positivity
theorem boost {A d:ℝ} (p:0<A) (q:0≤d) : 3+d≤(3+A⁻¹)*(1+A*d):=by
  have e:A⁻¹*(A*d)=d:=inv_mul_cancel_left₀ p.ne' d
  nlinarith only [e,inv_pos.mpr p,mul_nonneg p.le q]

theorem relative_cap (P l:S) {A:ℝ} (p:0<A):
    (1+‖P‖)^2*(1+‖l‖)^2≤(3+A⁻¹)^4*(1+A*two P l)^5:=by
  have n:=two_nonneg P l
  have k:=boost p n
  have b:(1+‖P‖)≤(3+A⁻¹)*(1+A*two P l):=by
    refine le_trans ?_ k;unfold two
    have m:=norm_add_le (P-l) l
    rw [sub_add_cancel] at m
    nlinarith [sq_nonneg (‖P-l‖-1),sq_nonneg (‖l‖-1)]
  have g:(1+‖l‖)≤(3+A⁻¹)*(1+A*two P l):=by
    refine le_trans ?_ k;unfold two
    nlinarith [sq_nonneg ‖P-l‖,sq_nonneg (‖l‖-1)]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) b 2)
    (pow_le_pow_left₀ (by positivity) g 2) (by positivity) (by positivity)).trans ?_
  rw [←pow_add,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by nlinarith : 1≤1+A*two P l) (by decide)) (by positivity)

def pairRule {L:ℝ} (p:0<L) (i:Fin 3):Channel relativeMeasure where
  d x:=L^2*two x.1 x.2.1
  dm:=by unfold two;fun_prop
  dn x:=mul_nonneg (sq_nonneg _) (two_nonneg ..)
  hit x:=triplet i x.2.2
  hm:=(measurable_of_finite (triplet i)).comp (measurable_snd.comp measurable_snd)
  b x:=tail x.1
  mass:=relative_mem
  C:=(3+(L^2)⁻¹)^4
  cp:=by positivity
  major:=by
    rintro ⟨P,l,s⟩
    refine (spin_bound i s).trans ?_
    dsimp only
    rw [Real.norm_of_nonneg (tail_pos _).le,tail,tail,div_mul_div_comm,one_mul,
      ←mul_div_assoc,le_div_iff₀ (by positivity),mul_one,one_mul]
    exact relative_cap P l (pow_pos p 2)


end UV.Conversion
