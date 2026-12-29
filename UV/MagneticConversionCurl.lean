import UV.MagneticConversionWeight

/-! A real external vector potential in Fourier coordinates. Transversality is with respect to spatial momentum on the chosen slice. Pure gradients give zero curl. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane
local notation "S" => Spatial

abbrev VectorPacket:=Fin 3→S→ℂ
def transverse (b:VectorPacket):Prop:=∀ k,∑ i,(k i:ℂ)*b i k=0
def reality (b:VectorPacket):Prop:=∀ i k,b i (-k)=conj (b i k)

def magnetic (L:ℝ) (b:VectorPacket) (i:Fin 3) (k:S):=
  (Complex.I/L)*((k (i+1):ℂ)*b (i+2) k-(k (i+2):ℂ)*b (i+1) k)
def gradient (h:S→ℂ) (i:Fin 3) (k:S):=Complex.I*(k i:ℂ)*h k
theorem gauge_zero (L:ℝ) (h:S→ℂ):magnetic L (gradient h)=0:=by
  funext i k;change magnetic ..=0
  unfold magnetic gradient;ring

theorem curl_packet (L:ℝ) {b:VectorPacket} (h:∀ i,Packet (b i)) (i:Fin 3):
    Packet (magnetic L b i):=by
  constructor
  · have a:∀ i,Continuous (b i):=fun i=>(h i).1
    unfold magnetic;fun_prop
  · let a (j:Fin 3):S→ℂ:=fun k=>(k j:ℂ)
    have q:HasCompactSupport ((a (i+1)*b (i+2))-(a (i+2)*b (i+1))):=
      ((h _).2.mul_left).sub ((h _).2.mul_left)
    exact q.mul_left (f:=fun _=>Complex.I/L)

theorem curl_real (L:ℝ) {b:VectorPacket} (h:reality b):reality (magnetic L b):=by
  intro i k
  simp only [magnetic,h _ _,PiLp.neg_apply,Complex.ofReal_neg,map_mul,map_div₀,map_sub,
    Complex.conj_ofReal,Complex.conj_I]
  ring

theorem curl_transverse (L:ℝ) (b:VectorPacket):transverse (magnetic L b):=by
  intro k
  simp only [magnetic,Fin.sum_univ_three]
  change (k 0:ℂ)*(Complex.I/L*((k 1:ℂ)*b 2 k-(k 2:ℂ)*b 1 k))+
      (k 1:ℂ)*(Complex.I/L*((k 2:ℂ)*b 0 k-(k 0:ℂ)*b 2 k))+
      (k 2:ℂ)*(Complex.I/L*((k 0:ℂ)*b 1 k-(k 1:ℂ)*b 0 k))=0
  ring

def probe:VectorPacket:=![fun k=> -Complex.I*(k 1:ℂ)*relC k,fun k=>Complex.I*(k 0:ℂ)*relC k,fun _=>0]

theorem probe_packet (i:Fin 3):Packet (probe i):=by
  have e:Continuous relC:=rel_packet.1
  fin_cases i
  · exact ⟨show Continuous (fun k:S=> -Complex.I*(k 1:ℂ)*relC k) by fun_prop,
      rel_packet.2.mul_left (f:=fun k:S=> -Complex.I*(k 1:ℂ))⟩
  · exact ⟨show Continuous (fun k:S=>Complex.I*(k 0:ℂ)*relC k) by fun_prop,
      rel_packet.2.mul_left (f:=fun k:S=>Complex.I*(k 0:ℂ))⟩
  exact ⟨continuous_const,by change HasCompactSupport (0:S→ℂ);simp [HasCompactSupport,tsupport]⟩

theorem probe_real:reality probe:=by
  intro i k;fin_cases i <;>simp [probe,relC,rel,kernelBump.neg]

theorem probe_transverse:transverse probe:=by
  intro k;simp [Fin.sum_univ_three,probe];ring

theorem detected {L:ℝ} (h:0<L):∃ i k,magnetic L probe i k≠0:=by
  let p:S:=EuclideanSpace.single 0 1
  have a:relC p=1:=by
    have g:rel p=1:=kernelBump.one_of_mem_closedBall (by
      simp [Metric.mem_closedBall,p,kernelBump,EuclideanSpace.norm_single])
    simp [relC,g]
  refine ⟨2,p,?_⟩
  have e:p 0=1:=by simp [p,EuclideanSpace.single_apply]
  have q:p 1=0:=by simp [p,EuclideanSpace.single_apply]
  rw [magnetic,show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide]
  simp [probe,a,e,q,h.ne']


end UV.Conversion
