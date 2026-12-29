import UV.MagneticConversionDomain

/-! Coordinate data of the free second-quantized representation. Counting an ordered particle–antiparticle removal gives n_b n_d, and summing the transverse photon removals gives n_γ. None of these fields refers to the interacting operator. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Λ:Type} [MeasurableSpace Λ] {η:Measure Λ}
local notation "N" => Lp ℂ 2 η


structure Occupation where
  b:ℕ
  d:ℕ
  photon:ℕ

def Occupation.total (x:Occupation):=x.b+x.d+x.photon

inductive Kind | pair | light
namespace Kind

def degree :Kind→ℕ | pair=>2 | light=>1
def ways (j:Kind) (o:Occupation):ℕ:=match j with | pair=>o.b*o.d | light=>o.photon

theorem bound (j:Kind) (o:Occupation) (n:ℕ) (h:o.total≤n+j.degree):
    j.ways o≤(n+2)^2:=by
  unfold Occupation.total at h
  cases j with
  | pair=>
    change o.b*o.d≤_
    simp only [degree] at h
    rw [sq];exact Nat.mul_le_mul (by omega) (by omega)
  | light=>
    change o.photon≤_
    simp only [degree] at h
    exact (show o.photon≤n+2 by omega).trans (by nlinarith)
end Kind

structure Core (F:Free μ) (B:Chart μ η) where
  D:Submodule ℂ X
  dense:Dense (D:Set X)
  stable:∀ v∈D,∀ c,F.U c v∈D
  free:∀ v∈D,∃ z,F.Root v z
  occupied:Ω→Occupation
  sector:∀ n v,∀ᵐ x ∂μ,B.cut n v x=if (occupied x).total≤n then v x else 0
  vac:X
  unit:‖vac‖=1
  empty:vac∈D
  ground:F.Root vac 0
  bare:B.cut 0 vac=vac

variable {F:Free μ} {B:Chart μ η}
theorem Core.still (K:Core F B) (c:S):F.U c K.vac=K.vac:=by
  apply Lp.ext
  filter_upwards [F.U_ae c K.vac,K.ground,Lp.coeFn_zero ℂ 2 μ] with x a b e
  rw [a]
  by_cases h:K.vac x=0
  · simp [h]
  rw [e,Pi.zero_apply] at b
  have q:=Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp b.symm).resolve_right h)
  have r:=Real.sq_sqrt (F.nonneg x)
  rw [q] at r
  have t: F.P x=0:=norm_eq_zero.mp (le_antisymm ((F.floor x).trans (by linarith)) (norm_nonneg _))
  simp [t]

variable {α:Type} [MeasurableSpace α] {ν:Measure α}
structure Removal (K:Core F B) (j:Kind) (ν:Measure α) where
  atSlot:X→S×α→X
  linear:∀ v w,v∈K.D→w∈K.D→∀ z,atSlot (v+w) z=atSlot v z+atSlot w z
  scale:∀ (r:ℂ) v,v∈K.D→∀ z,atSlot (r • v) z=r • atSlot v z
  empty:∀ z,atSlot K.vac z=0
  shift:∀ v,v∈K.D→∀ c,atSlot (F.U c v)=Channel.slide F c (atSlot v)
  counting:∀ v,v∈K.D→∀ n,(∫ z,‖B.cut n (atSlot v z)‖^2 ∂mom.prod ν)=
    ∫ x,(if (K.occupied x).total≤n+j.degree then (j.ways (K.occupied x):ℝ) else 0)*‖v x‖^2 ∂μ


end UV.Conversion
