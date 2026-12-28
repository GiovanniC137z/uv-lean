import UV.ZeroShellMotion

/-! An involutive Lorentz frame at every unit velocity. The timelike reflection through the bisector of rest and v exchanges them. Its denominator stays strictly positive everywhere on the upper sheet. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

def origin : W := rest.val

theorem origin_form (x : W) : form x origin = x.1 := by
  simp [form,origin,rest]

theorem origin_left (x : W) : form origin x = x.1 := by
  simp [form,origin,rest]

theorem form_swap (x y : W) : form x y = form y x := by
  rw [form,form,real_inner_comm,mul_comm x.1]

theorem form_add (x y z : W) : form (x+y) z = form x z+form y z := by
  simp only [form,Prod.fst_add,Prod.snd_add,inner_add_left]
  ring

theorem form_sub (x y z : W) : form (x-y) z = form x z-form y z := by
  simp only [form,Prod.fst_sub,Prod.snd_sub,inner_sub_left]
  ring

theorem form_smul (c : ℝ) (x y : W) : form (c • x) y = c * form x y := by
  simp only [form,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_left]
  ring

def beam (v : Vel) := origin+v.val
def baseTime (v : Vel) := 1+v.val.1

theorem time_pos (v : Vel) : 0 < baseTime v := add_pos one_pos v.property.1

theorem beam_self (v : Vel) : form (beam v) (beam v)=2*baseTime v := by
  unfold beam
  rw [form_add,origin_left,form_swap,form_add,origin_left,v.property.2,Prod.fst_add]
  change 1+v.val.1+(v.val.1+1)=2*(1+v.val.1)
  ring

def frame (v : Vel) (x : W) := (form x (beam v)/baseTime v) • beam v - x

theorem frame_cont : Continuous (fun p : Vel × W => frame p.1 p.2) := by
  unfold frame beam baseTime form
  have h (p : Vel × W) : 1+p.1.val.1 ≠ 0 := (time_pos p.1).ne'
  exact ((show Continuous (fun p : Vel × W => p.2.1*(origin+p.1.val).1-⟪p.2.2,(origin+p.1.val).2⟫) by fun_prop).div (by fun_prop) h).smul (by fun_prop) |>.sub continuous_snd

theorem frame_origin (v : Vel) : frame v origin = v.val := by
  have h : form origin (beam v)=baseTime v := origin_left _
  rw [frame,h,div_self (time_pos v).ne',one_smul,beam,add_comm,add_sub_cancel_right]

theorem frame_twice (v : Vel) (x : W) : frame v (frame v x) = x := by
  have h : form (frame v x) (beam v) = form x (beam v) := by
    rw [frame,form_sub,form_smul,beam_self]
    field_simp [(time_pos v).ne']
    ring
  rw [frame,h,frame,sub_sub_cancel]

theorem frame_pull (v : Vel) (x y : W) : form (frame v x) y = form x (frame v y) := by
  rw [frame,form_sub,form_smul,form_swap x (frame v y),frame,form_sub,form_smul,
    form_swap y x,form_swap (beam v) x,form_swap (beam v) y]
  ring

theorem frame_pair (v : Vel) (x y : W) : form (frame v x) (frame v y) = form x y := by
  rw [frame_pull,frame_twice]

theorem frame_add (v : Vel) (x y : W) : frame v (x+y)=frame v x+frame v y := by
  simp only [frame,form_add,add_div,add_smul]
  abel

theorem frame_smul (v : Vel) (c : ℝ) (x : W) : frame v (c • x) = c • frame v x := by
  rw [frame,form_smul,mul_div_assoc,mul_smul,frame,smul_sub]

end UV.MassShell