import UV.ZeroBoxProbe
import UV.ZeroBoxFactors

/-! Both ends of a self-edge occur as independent labels before restricting to the conserved incidence assignment. Free slots for external probes are retained at every corner. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
variable (L : E → CTPhoton) {T : Type} [Fintype T] [DecidableEq T]
local notation "Corner" => Option (Fin n)
local notation "End" => E × Bool
local notation "Leg" => (E × Bool) ⊕ T

def corner (j : End) : Corner := if j.2 then G.dst j.1 else G.src j.1

def chargeRole (c : Corner) : Leg → Role
  | .inl j => if corner G j=c then role (L j.1) (G.openEnd c) j.2 else .free
  | .inr _ => .free

def momenta (q : E → V) (t : T → V) : Leg → V
  | .inl j => if j.2 then -q j.1 else q j.1
  | .inr i => t i

theorem price_reverse (l : Role) (p : V) : l.price (-p)=l.price p := by
  have hs : point (-p) = -point p := map_neg spaceProjection p
  cases l <;> simp [Role.price,transverseRadius,hs,ordered_photon_chart_time]

omit [DecidableEq E] [DecidableEq T] in
theorem price_all (q : E → V) (t : T → V) :
    (∏ c : Corner, ∏ j : Leg,(chargeRole G L c j).price (momenta q t j)) =
       gains G L q := by
  classical
  rw [Finset.prod_comm,Fintype.prod_sum_type]
  have ht (j : T) : (∏ c : Corner, (chargeRole G L c (Sum.inr j)).price
      (momenta q t (Sum.inr j)))=1 := by simp [chargeRole,Role.price]
  rw [Finset.prod_eq_one (fun j _ => ht j),mul_one]
  have he (j : End) : (∏ c : Corner,(chargeRole G L (T:=T) c (Sum.inl j)).price
      (momenta q t (Sum.inl j))) =
      soft (L j.1) (G.openEnd (corner G j)) (q j.1) j.2 := by
    rw [Finset.prod_eq_single (corner G j)]
    · simp only [chargeRole,if_pos rfl,momenta]
      split <;> simp only [price_reverse,role_eq]
    · intro c _ hn
      simp [chargeRole,Ne.symm hn,Role.price]
    · simp
  rw [Finset.prod_congr (show (Finset.univ : Finset End)=Finset.univ from rfl)
    (fun j _ => he j),Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  simp [Fintype.prod_bool,corner,mul_comm]

variable {Z : Type*} [TopologicalSpace Z] {q : Z → E → V} {t : Z → T → V}

omit [DecidableEq E] [DecidableEq T] [Fintype E] [Fintype T] in
theorem momenta_cont (hq : Continuous q) (ht : Continuous t) :
    Continuous (fun z => momenta (q z) (t z)) := by
  apply continuous_pi
  intro j
  rcases j with ⟨i,b⟩|i
  · cases b
    · exact (continuous_apply i).comp hq
    · exact ((continuous_apply i).comp hq).neg
  · exact (continuous_apply i).comp ht

end UV.BoxLimit