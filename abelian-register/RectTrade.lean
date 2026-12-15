import RectLift
import PlateauReverse
import GridExact
namespace Slope.Rectangle
open UniqueSum UniqueSum.Group Reserve Grid
open RegisterLower (rightZero cancel)
variable {N s t D M : Nat} {G : Type} [Group G] {d : G}
    {a : RowN N G} {l c f h g b e : List (RowN N G)}


def Lower (d : G) (s : Nat) (a : RowN N G) := width d a<s
def Anchor (d : G) (s : Nat) (a : RowN N G) := a.r=s ∧ width d a+1=s
def Upper (d : G) (s : Nat) (a : RowN N G) := a.r+1=s ∧ width d a=s

theorem complete (rect : N+1=s*(s+1)) (large : 4≤s)
    (bd : Bounded d a) (inj : LongN N d) (cheap : a.r+width d a<2*s) :
    Full (width d a) a.r a d := by
  have val := bd.1
  have floor := basicLevels a
  have := tariff rect large a.r _ (Nat.le_refl _)
  have := (tight rect large a (by omega)).2
  have ex : Exact d a := ⟨by omega,by omega⟩
  obtain ⟨eq,reg,st,_⟩ := decoded inj bd ex
  exact ⟨rfl,eq.symm,reg,st⟩

theorem side (rect : N+1=s*(s+1)) (large : 4≤s) (bd : Bounded d a)
    (na : ¬Anchor d s a) (nu : ¬Upper d s a) :
    2*s≤a.r+width d a := by
  have := tariff rect large _ _ (Nat.le_trans (basicLevels a) bd.1)
  unfold Anchor at na
  unfold Upper at nu
  omega

def Other (d : G) (s : Nat) (a : RowN N G) := Bounded d a ∧ ¬Anchor d s a ∧ ¬Upper d s a

theorem otherCost (rect : N+1=s*(s+1)) (large : 4≤s) (other : ∀ a∈e, Other d s a) :
    2*s*e.length≤total RowN.r e+total (width d) e := by
  induction e with
  | nil => simp
  | cons a l ih =>
    have h := other a (by simp)
    have := side rect large h.1 h.2.1 h.2.2
    have := ih (fun a m => other a (by simp [m]))
    change 2*s*(l.length+1)≤a.r+total RowN.r l+(width d a+total (width d) l)
    rw [Nat.mul_succ]
    omega

theorem donor (bd : ∀ a∈l, Bounded d a) (low : ∀ a∈l, Lower d s a) :
    ∃ j, Path l (mul d j) (N*l.length) 0 ∧ j≤total (width d) l ∧
      total (width d) l+l.length≤s*l.length := by
  induction l with
  | nil => exact ⟨0,by simpa [mul] using (Path.nil (G:=G) (N:=N)),by simp [total]⟩
  | cons a l ih =>
    obtain ⟨j,p,le,cap⟩ := ih (fun b m => bd b (by simp [m])) (fun b m => low b (by simp [m]))
    have h : width d a<s := low a (by simp)
    obtain ⟨k,hk,st⟩ := fullStep a d _ (bd a (by simp)).2
    rw [List.length_cons,Nat.mul_succ,Nat.mul_succ,show total (width d) (a::l)=
      width d a+total (width d) l from rfl]
    refine ⟨k+j,?_,by omega,by omega⟩
    rw [mul_add,Nat.add_comm (N*l.length)]
    exact Path.cons st p

theorem measureN (d : G) (h : List (RowN N G)) (s : Nat) (lower : ∀ a∈h, s≤width d a) :
    s*h.length≤total (width d) h := by
  induction h with
  | nil => simp [total]
  | cons a h ih =>
    have := ih (fun b m => lower b (by simp [m]))
    have := lower a (by simp)
    change s*(h.length+1)≤width d a+total (width d) h
    rw [Nat.mul_succ]
    omega

theorem exchange (rect : N+1=s*(s+1)) (large : 4≤s) (inj : LongN N d)
    (bd : ∀ a∈l++h, Bounded d a) (low : ∀ a∈l, Lower d s a)
    (high : ∀ a∈h, Upper d s a) (size : l.length≤h.length) :
    ∃ u v, Path (l++h) 0 u v ∧
      N*(l++h).length+v≤u+s*total (width d) (l++h) ∧
      (l.length=h.length → (4*s+(s-3))*h.length+v≤u+total (width d) (l++h)) := by
  have nn : N=s*s+(s-1) := by rw [Nat.mul_succ] at rect; omega
  have lg := Nat.mul_le_mul_left s large
  rw [Nat.mul_comm s 4] at lg
  have rows (a) (m : a∈h) : Full s (s-1) a d := by
    obtain ⟨r,w⟩ := high a m
    have f := complete rect large (bd a (List.mem_append_right _ m)) inj (by omega)
    rw [w,show a.r=s-1 by omega] at f
    exact f
  obtain ⟨j,t,jw,cheap⟩ := donor (fun a m => bd a (List.mem_append_left _ m)) low
  have room := Nat.mul_le_mul_left s size
  have r := reverseGrid (c:=s) (r:=s-1) (by omega) (by rw [Nat.sub_add_cancel (by omega),←rect])
    (fun i j lt le => inj _ _ lt (by omega)) rows j (by omega)
  have p := pathAppend t r
  rw [opposite,Nat.sub_add_cancel (by omega : 1≤s)] at p
  have wh := measureN d h s (fun a m => Nat.le_of_eq (high a m).2.symm)
  have swh := Nat.mul_le_mul_left s wh
  have sj := Nat.mul_le_mul_left s jw
  refine ⟨_,_,p,?_,?_⟩
  · rw [List.length_append,Nat.mul_add N,addTotal,Nat.mul_add s]
    have exactN : N*h.length=s*(s*h.length)+(s-1)*h.length := by
      exact (congrArg (fun x => x*h.length) nn).trans (by rw [Nat.add_mul,Nat.mul_assoc])
    omega
  intro eq
  rw [addTotal,←eq]
  rw [←eq] at wh
  have z := Nat.mul_le_mul_left (s-1) cheap
  rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul,Nat.one_mul,
    ←Nat.mul_assoc s s] at z
  have := Nat.mul_le_mul_right (total (width d) l) (by omega : 1≤s)
  have := Nat.mul_le_mul_right l.length (by omega : 1≤s)
  have := Nat.mul_le_mul_right l.length (by omega : 3≤s)
  have := Nat.mul_le_mul_left s (by omega : l.length≤s*l.length)
  rw [←Nat.mul_assoc] at this
  rw [Nat.add_mul,Nat.mul_assoc 4,Nat.sub_mul,Nat.sub_mul,Nat.one_mul]
  have e := congrArg (fun x => x*l.length) nn
  dsimp only at e
  rw [Nat.add_mul,Nat.sub_mul,Nat.one_mul] at e
  omega

#print axioms exchange
end Slope.Rectangle
