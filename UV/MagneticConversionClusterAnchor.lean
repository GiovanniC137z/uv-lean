import UV.MagneticConversionClusterDecay
import UV.MagneticConversionClusterSpread

/-! Removing one spatial translation. An integrable relative-center majorant uniform in every remaining mark, including all slab times. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial
variable {n:ℕ} {α:Type}

def anchor (x:Fin n→S) (i:Fin (n+1)):S:=Fin.cases 0 x i

@[fun_prop] theorem anchor_m:Measurable (anchor (n:=n)):=by
  apply measurable_pi_iff.mpr
  intro i
  cases i using Fin.cases <;> simp [anchor];fun_prop

def spatialPower (n:ℕ):ℕ:=Module.finrank ℝ (Fin n→S)+1
def shape (x:Fin n→S):ℝ:=weight (spatialPower n) ‖x‖
theorem shape_i (n:ℕ):Integrable (shape (n:=n)):=w_integrable (Nat.lt_succ_self _)

theorem relative_cut (x:Fin n→S) (p:0<‖x‖):
    ∃ q:Fin (n+1)→Bool,Mixed q Finset.univ ∧ ∀ i j,q i≠q j→
      ‖x‖/(1+(Fintype.card (Fin (n+1)):ℝ))≤‖anchor x i-anchor x j‖:=by
  let N:ℝ:=Fintype.card (Fin (n+1))
  let d:=‖x‖/(1+N)
  have a:0≤N:=by unfold N;positivity
  have b:0<d:=by unfold d;positivity
  rcases spread (anchor x) 0 d b.le (by simp [anchor]) with g|g
  · have e:‖x‖≤N*d:=by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      simpa [anchor,N] using g i.succ
    have v:(1+N)*d=‖x‖:=by unfold d;field_simp
    nlinarith
  exact g

theorem inflate {r K N:ℝ} (p:0≤r) (u:0≤K) (a:0≤N) (k:ℕ):
    K*weight k (r/(1+N))≤K*(1+N)^k*weight k r:=by
  unfold weight
  rw [mul_assoc,←div_eq_mul_inv ((1+N)^k),←one_div ((1+r/(1+N))^k)]
  apply mul_le_mul_of_nonneg_left _ u
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by field_simp; nlinarith) _

theorem anchored (F:Field) {f:Fin (n+1)→α→Sample (Fin (n+1))→ℂ}
    (h:∀ i,Tame (f i)) (r:∀ a,respects id (fun i=>f i a)):
    ∃ K:ℝ,0≤K ∧ ∀ a t x,‖fieldLinks F t (anchor x) (fun i=>f i a)‖≤K*shape x:=by
  let N:ℝ:=Fintype.card (Fin (n+1))
  have p:0≤N:=by unfold N;positivity
  obtain ⟨C,u,e⟩:=decay F id h r (spatialPower n)
  refine ⟨C*(1+N)^(spatialPower n),by positivity,fun a t x=>?_⟩
  apply le_trans _ (inflate (norm_nonneg x) u p (spatialPower n))
  obtain ⟨b,v⟩:=e a t (anchor x)
  rcases (norm_nonneg x).eq_or_lt with g|g
  · simpa [←g,weight] using b
  obtain ⟨q,l,w⟩:=relative_cut x g
  exact v q l _ (by positivity) w


end Cluster
end UV.Conversion
