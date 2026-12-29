import UV.LocalNormalWick
import UV.LocalNormalCycles

/-! Wick monomials at arbitrary joint orders in the bilinear, sine argument and quartic. Each normal sample acts on all incident endpoints and all powers at the same vertex. -/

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
variable {I:Type} {m:ℕ}
namespace Network
variable (G:Network n m I)
local notation "Y" => Sample (Fin (n+1))
local notation "Sl" => (Fin (n+1)→ℝ)
local notation "Z" => ((Fin (n+1)→ℝ) × (Fin n→S))
local notation "J" => (Fin m ⊕ Fin (n+1))
variable (P:Depth) (w:Fin m→Wick) (k:Fin (n+1)→ℕ) (b:Fin (n+1)→ℂ)

def owns (j:J):I:=Sum.elim (fun i=>G.tag (G.src i)) G.tag j

def factor:J→Z→Y→ℂ
  | .inl e=>fun z x=>(w e).eval (z.1 (G.src e)-z.1 (G.dst e)) (G.shift z.2 e)
      (P.w (x (G.src e))) (P.w (x (G.dst e)))
  | .inr i=>fun _ x=>b i*(P.w (x i):ℂ)^k i

def boost:J→Z→Y→ℂ
  | .inl e=>fun z x=>((1+‖G.shift z.2 e‖)^4:ℝ)*G.factor P w k b (.inl e) z x
  | .inr i=>G.factor P w k b (.inr i)

def unitPrice:J→Z→ℂ
  | .inl e=>fun z=>(weight 4 ‖G.shift z.2 e‖:ℂ)
  | .inr _=>fun _=>1

theorem boost_tame (j:J):Tame (G.boost P w k b j):=by
  cases j with
  | inl e=>
    exact (w e).eval_tame (width P (G.src e)) (width P (G.dst e))
      (fun z:Z=>z.1 (G.src e)-z.1 (G.dst e)) (fun z=>G.shift z.2 e)
  | inr i=>exact Spin.times_tame (pow_tame ((width P i).tame (α:=Z)) (k i)) (b i)

theorem boost_local:G.LocalFactors G.owns (G.boost P w k b):=by
  intro j z x y h
  cases j with
  | inl e=>simp only [boost,factor,h _ rfl,h _ (G.same e).symm]
  | inr i=>simp only [boost,factor,h _ rfl]

theorem factor_m (j:J):Measurable (fun p:Z × Y=>G.factor P w k b j p.1 p.2):=by
  cases j with
  | inl e=>
    simp only [factor]
    apply (w e).eval_m
    · fun_prop
    · exact ((G.shift_m e).comp
        (measurable_snd.comp measurable_fst))
    · exact (width P _).meas.comp measurable_snd
    exact (width P _).meas.comp measurable_snd
  | inr i=>simp only [factor];unfold Depth.w;fun_prop

end Network
end UV.LocalNormal
