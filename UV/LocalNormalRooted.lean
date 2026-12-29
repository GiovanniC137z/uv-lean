import UV.LocalNormalComponents

/-! Rooted connected densities in continuous space. This estimate applies equally to one matter component and to components linked only by the Gaussian normal field. -/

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
variable [LinearOrder I] [Fintype I]
variable {T J:Type} [Fintype J]
local notation "Z" => (T × (Fin n→S))
local notation "Samples" => (Sample (Fin (n+1)))

variable [MeasurableSpace T] {μ:Measure T} [IsFiniteMeasure μ]

theorem rooted (F:NormalField) (owner:J→I)
    {f g:J→Z→Samples→ℂ} (a:∀ j,Measurable (fun y:Z × Samples=>f j y.1 y.2))
    {t:T→V→ℝ} {pos:Rel→V→S} (b:Measurable t) (c:Measurable pos)
    (h:∀ j,Tame (g j)) (l:G.LocalFactors owner g)
    (w:J→Z→ℂ) (e:∀ j z y,f j z y=w j z*g j z y)
    (R:Rel→ℝ) (nn:∀ x,0≤R x) (offset:∀ x i,‖pos x i-anchor x i‖≤R x)
    {C:ℝ} (u:0≤C) (cost:∀ z:Z,(∏ j,‖w j z‖)*(1+2*R z.2)^(4*n)≤C*G.decayProduct z.2):
    Integrable (groups owner f t pos F) (μ.prod volume):=by
  obtain ⟨K,p,q⟩:=G.with_offsets F (acts_tame owner h) (G.acts_respect l) (4*n)
  apply G.tree_integral (groups_m owner F a b c) (mul_nonneg p u)
  intro t0 x d d0 y
  rw [charge_of_component owner w e,norm_mul,norm_prod]
  have r:=q (t0,x) (t t0) x (pos x) d (R x) d0 (nn x) y (offset x)
  refine (mul_le_mul_of_nonneg_left r (Finset.prod_nonneg (fun _ _=>norm_nonneg _))).trans ?_
  have v:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cost (t0,x)) p)
    (weight_pos (4*n) d0).le
  dsimp only at v
  convert v using 1 <;> ring

end Network
end UV.LocalNormal
