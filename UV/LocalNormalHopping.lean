import UV.LocalNormalMidpoints
import UV.LocalNormalHeatShift
import UV.MagneticConversionClusterSlab

/-! Scalar or differentiated heat hops at their own midpoints. Negating the displacement implements the transpose of a real spatial kernel on an adjoint hop. Spin entries and Wick signs are finite constants. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {n:ℕ}
local notation "V" => Fin (n+1)
local notation "Rel" => (Fin n→S)
variable {I:Type}
namespace Network
variable (G:Network n (n+1) I)
local notation "Y" => Sample (Fin (n+1))
local notation "Sl" => (Fin (n+1)→ℝ)
local notation "Z" => ((Fin (n+1)→ℝ) × (Fin n→S))
structure WickHop (n:ℕ) where
  jet:Fin (n+1)→Jet
  flip:Fin (n+1)→Bool
  vertex:Fin (n+1)→ℂ
  eq:Fin (n+1)→Bool
  reverse:Fin (n+1)→Bool
  mass:ℝ
  positive:0<mass

variable (P:Depth) (W:WickHop n)


def move (x:Rel) (i:V):S:=if W.flip i then -G.shift x i else G.shift x i

def onsite (t:Sl) (i:V):ℂ:=
  W.vertex i * (if W.reverse i then forward (W.eq i) W.mass (t (G.dst i)) (t i) 0
                else forward (W.eq i) W.mass (t i) (t (G.dst i)) 0)

def hop (i:V) (z:Z) (x:Y):ℂ:=G.onsite W z.1 i *
    ((W.jet i).K (G.move W z.2 i) (P.w (x i)^2):ℂ)

def heavy (i:V) (z:Z) (x:Y):ℂ:=G.onsite W z.1 i *
    ((W.jet i).liftK (4+4*n) 0 (G.move W z.2 i) (P.w (x i)^2):ℂ)

theorem move_m (i:V):Measurable (fun x=>G.move W x i):=by
  unfold move
  by_cases h:W.flip i
  · simp only [if_pos h];exact (G.shift_m i).neg
  simp only [if_neg h];exact G.shift_m i

theorem onsite_m (i:V):Measurable (fun t=>G.onsite W t i):=by
  apply measurable_const.mul
  by_cases h:W.reverse i
  · simp only [if_pos h];exact forward_m _ _ (measurable_pi_apply _) (measurable_pi_apply _) measurable_const
  simp only [if_neg h];exact forward_m _ _ (measurable_pi_apply _) (measurable_pi_apply _) measurable_const

theorem hop_m (i:V):Measurable (fun z:Z × Y=>G.hop P W i z.1 z.2):=by
  apply ((G.onsite_m W i).comp (measurable_fst.comp measurable_fst)).mul
  exact Complex.measurable_ofReal.comp ((W.jet i).measurable_K
    ((G.move_m W i).comp (measurable_snd.comp measurable_fst))
    ((width P i).sq.meas.comp measurable_snd))

theorem heavy_tame (i:V):Tame (G.heavy P W i):=by
  refine (tame_const (ι:=V) (fun z:Z=>G.onsite W z.1 i) (norm_nonneg (W.vertex i)) ?_).mul
    ((W.jet i).lift_tame (width P i).sq _ (fun _=>0) (fun z:Z=>G.move W z.2 i))
  intro z
  simp only [onsite,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  split_ifs <;> exact forward_le ..

theorem factor_hop (i:V) (z:Z) (x:Y):G.hop P W i z x=
    (weight (4+4*n) ‖G.shift z.2 i‖:ℂ)*G.heavy P W i z x:=by
  have a:‖G.move W z.2 i‖=‖G.shift z.2 i‖:=by unfold move;split_ifs <;> simp
  simp only [hop,heavy,Jet.liftK,abs_zero,add_zero,one_pow,div_one,a,weight,
    Complex.ofReal_inv,Complex.ofReal_mul]
  have b:((1+‖G.shift z.2 i‖)^(4+4*n):ℝ)≠0:=by positivity
  have d:(((1+‖G.shift z.2 i‖)^(4+4*n):ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr b
  field_simp

end Network
end UV.LocalNormal
