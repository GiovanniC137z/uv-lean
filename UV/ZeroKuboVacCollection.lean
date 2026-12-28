import UV.ZeroKuboVacJoint

/-! Finite collections of arbitrarily long polygons and their signed linear combinations. Group the time-oriented scalar charges before squaring, so that the Coulomb factor includes interactions between different legs and different words. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Packet := Σ k : ℕ,Path k

variable {I : Type} [Fintype I] (b : I → ℝ) (P : I → Packet)
    {R a : ℝ} (hr : 0<R) (ha : 0<a)

def collective (hr : 0<R) (a : ℝ) (b : I → ℝ) (P : I → Packet) (i : Key) :=
  ∑ l,b l * feature hr a (P l).2 i
def temporal (u : Sample) (i : Key) := if i.2.1.2=none then u i else 0
def spatial (u : Sample) (i : Key) := if i.2.1.2=none then 0 else u i

theorem split_probe (u : Sample) : spatial u + temporal u=u := by
  funext i; simp only [Pi.add_apply,spatial,temporal];split <;> simp

theorem split_square (u : Sample) (i : Key) :
    spatial u i^2+temporal u i^2=u i^2 := by
  unfold spatial temporal;split <;> simp

theorem split_sum {u : Sample} (h : Summable fun i => u i ^ 2) :
    Summable (fun i => spatial u i ^2) ∧ Summable (fun i => temporal u i^2) := by
  constructor
  · exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i =>
      (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (split_square u i)) h
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i =>
    (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (split_square u i)) h

include ha in
theorem collective_sum : Summable (fun i => collective hr a b P i ^ 2) := by
  have hs (l) : Summable (fun i => (b l * feature hr a (P l).2 i)^2) := by
    simp_rw [mul_pow]
    exact (feature_sum hr ha _).mul_left _
  have hh : Summable (fun i => ∑ l,(b l * feature hr a (P l).2 i)^2) :=
    summable_sum fun l _ => hs l
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => sum_square (fun l => b l * feature hr a (P l).2 i)) (hh.mul_left _)

def instant (R a : ℝ) (p : Packet) (k : Mode) (r : Bool) :=
  ∑ j, (unitMass R * gain R a k * part r (harmonic R k (p.2.2 j).2)) •
    gate (p.2.2 j).1 (p.2.2 (finRotate _ j)).1
def chargeDensity (R a : ℝ) (b : I → ℝ) (P : I → Packet) (k : Mode) (r : Bool) :=
  ∑ l, b l • instant R a (P l) k r

theorem vertical_factor (R a : ℝ) (x y : Step) (k : Mode) (r : Bool) :
    verticalSource R a x y k r =
      (freq R k)⁻¹ • ((unitMass R * gain R a k * part r (harmonic R k x.2)) • gate x.1 y.1) := by
  rw [verticalSource,mul_comm (harmonic ..),←Complex.real_smul,map_smul,smul_eq_mul,smul_smul]
  rw [div_eq_mul_inv]
  congr 1
  ring

theorem instant_row (a : ℝ) (p : Packet) (k : Mode) (r : Bool) (j : Tone) :
    feature hr a p.2 (k,scalar r,j) = (freq R k)⁻¹ * ⟪clockBasis j,instant R a p k r⟫ := by
  simp only [feature,row,linkSource,scalar,vertical_factor,real_inner_smul_right,instant,inner_sum,
    Finset.mul_sum]

theorem density_row (a : ℝ) (k : Mode) (r : Bool) (j : Tone) :
    temporal (collective hr a b P) (k,scalar r,j) =
      (freq R k)⁻¹ * ⟪clockBasis j,chargeDensity R a b P k r⟫ := by
  change (∑ l, b l * feature hr a (P l).2 (k,scalar r,j)) = _
  simp only [instant_row,chargeDensity,inner_sum,real_inner_smul_right,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end UV.SlabPhoton.Vacuum
