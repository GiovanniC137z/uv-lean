import UV.NextFWTrace
/-! Tensor contraction and the Mandelstam reduction in elastic scattering. -/
noncomputable section
namespace UV.SectorPlane.Elastic
open Matrix
local notation "G" => lorentzMetricDiagonal
local notation "D" => lorentzPairing

abbrev Tensor := Fin 4 → Fin 4 → ℂ
def contract (T U:Tensor) := ∑ i,∑ j,G i*G j*T i j*U i j
def dyad (p q:P4) : Tensor := fun i j => (p i:ℂ)*q j

private theorem left (T U W:Tensor) : contract (T+U) W = contract T W + contract U W := by
  simp [contract,mul_add,add_mul,Finset.sum_add_distrib]
private theorem right (T U W:Tensor) : contract W (T+U) = contract W T + contract W U := by
  simp [contract,mul_add,Finset.sum_add_distrib]
private theorem lscale (z:ℂ) (T W:Tensor) : contract (z • T) W = z*contract T W := by
  simp only [contract,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
private theorem rscale (z:ℂ) (T W:Tensor) : contract T (z • W) = z*contract T W := by
  simp only [contract,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
private theorem dot (p q:P4) :
    (D p q:ℂ)=∑ i,G i*(p i:ℂ)*q i := by
  simp [lorentzPairing,lorentzMetricDiagonal,Fin.sum_univ_succ]
  ring

private theorem pair (p q k l:P4) :
    contract (dyad p q) (dyad k l) = (D p k:ℂ)*D q l := by
  rw [dot,dot,Finset.sum_mul_sum]
  unfold contract dyad
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem dg (p q:P4) : contract (dyad p q) metric = (D p q:ℂ) := by
  simp [contract,dyad,metric,Fin.sum_univ_succ,lorentzMetricDiagonal,lorentzPairing]
  ring
private theorem gd (p q:P4) : contract metric (dyad p q) = (D p q:ℂ) := by
  rw [← dg]
  unfold contract
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
private theorem gg : contract metric metric = 4 := by
  norm_num [contract,metric,Fin.sum_univ_succ,lorentzMetricDiagonal]

private theorem form (m:ℝ) (p q:P4) :
    spinTrace m p q = (4:ℂ) • (dyad p q + dyad q p +
      ((m:ℂ)^2 - D p q) • metric) := by
  funext i j
  simp only [elastic_trace,dyad,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def box (m M s t u:ℝ) := (s-m^2-M^2)^2+(u-m^2-M^2)^2+2*t*(m^2+M^2)
def inv (p:P4) := D p p

private theorem dots (p q:P4) : D p q = D q p := by unfold lorentzPairing;ring
private theorem plus {x y:ℝ} {p q:P4} (a:inv p=x) (b:inv q=y) :
    D p q = (inv (p+q)-x-y)/2 := by
  rw [←a,←b];simp only [inv,lorentzPairing,Pi.add_apply];ring
private theorem minus {x y:ℝ} {p q:P4} (a:inv p=x) (b:inv q=y) :
    D p q = (x+y-inv (p-q))/2 := by
  rw [←a,←b];simp only [inv,lorentzPairing,Pi.sub_apply];ring

set_option maxHeartbeats 800000 in
theorem elastic_contraction (p q k l:P4) (m M:ℝ)
    (hp:inv p=m^2) (hq:inv q=m^2) (hk:inv k=M^2) (hl:inv l=M^2)
    (cons:p+k=q+l) :
    contract (spinTrace m q p) (spinTrace M l k) =
      ((8*box m M (inv (p+k)) (inv (q-p)) (inv (p-l)) : ℝ):ℂ) := by
  have c : q-k=p-l := by rw [sub_eq_sub_iff_add_eq_add]; abel_nf; exact cons.symm
  have d : l-k=-(q-p) := by
    rw [neg_sub,sub_eq_sub_iff_add_eq_add]
    linear_combination (norm := abel) -cons
  have e : inv (l-k) = inv (q-p) := by rw [d];simp [inv,lorentzPairing];ring
  simp only [form,lscale,rscale,left,right,pair,dg,gd,gg]
  rw [dots p q,dots k l,plus hq hl,plus hp hk,minus hq hk,minus hp hl,minus hq hp,minus hl hk,←cons,c,e]
  push_cast
  unfold box
  push_cast
  ring
end UV.SectorPlane.Elastic
