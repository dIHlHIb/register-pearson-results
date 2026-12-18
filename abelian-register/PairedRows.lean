import GroupRegular
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat} {wide : Bool}


/-- A candidate window, stable under moving rows. -/
structure Better (s : List Row) (wide : Bool := false) : Prop where
  size : s.length=256
  fit : ∃ dec, Weighted.Band s dec (if wide then 13054 else 13053)

theorem Better.reorder (h : Better s wide) (q : t.Perm s) : Better t wide := by
  obtain ⟨n,d,v⟩ := h
  exact ⟨q.length_eq.trans n,d,fun _ _ _ p => v _ _ _ (permInc q _ _ _ p)⟩

/-- A comparison with equal flag, specified main difference, and a gap floor. -/
def Same (s : List Row) (d a : Int) :=
  ∃ x y z w b, Run s x z b ∧ Run s y w b ∧ d=z-w ∧ a≤x-y

theorem Same.append (l : Same s d a) (r : Same t x y) : Same (s++t) (d+x) (a+y) := by
  obtain ⟨X,Y,Z,W,B,p,q,e,h⟩ := l
  obtain ⟨i,j,k,l,b,m,n,o,r⟩ := r
  exact ⟨_,_,_,_,_,join p m,join q n,by omega,by omega⟩

theorem Same.avoid (h : Better (s++t) wide) (l : Same s d a)
    (gap : 99*(s.length:Int)+34<a)
    (large : 4*s.length+12≤2^k ∨ (2≤s.length ∧ 8*s.length≤2^k)) :
    ¬ (2:Int)^k ∣ d := by
  intro small
  obtain ⟨n,d',ok⟩ := h
  obtain ⟨X,Y,Z,W,B,p,q,rfl,_⟩ := l
  have T := bonus (J:=10) (r:=35) p q small (by omega) (by omega)
  have := groupBound ok T
  rw [n] at this
  change 99*(256:Int)+35≤(↑(if wide then 13054 else 13053 : Nat):Int)+12*(1024+3) at this
  split at this <;> omega

/-- The two rows in such a block may use any two comparisons. -/
structure Duo where
  left : Row
  right : Row
  step : Int
  move : Same [left,right] step 240
  div : 8 ∣ step

def pack : List Duo → List Row
  | [] => []
  | h::t => h.left::h.right::pack t

def travel : List Duo → Int
  | [] => 0
  | h::t => h.step+travel t

variable {p q : List Duo} {i j : Duo}

@[simp] theorem packAdd (p q : List Duo) : pack (p++q)=pack p++pack q := by
  induction p <;> simp_all [pack]

@[simp] theorem travelAdd (p q : List Duo) : travel (p++q)=travel p+travel q := by
  induction p <;> simp_all [travel,Int.add_assoc]

@[simp] theorem packSize (p : List Duo) : (pack p).length=2*p.length := by
  induction p <;> simp_all [pack] <;> omega

theorem travelSame (p : List Duo) : Same (pack p) (travel p) (240*(p.length:Int)) := by
  induction p with
  | nil => exact ⟨_,_,_,_,_,.nil,.nil,rfl,by simp⟩
  | cons i p ih =>
    have h := i.move.append ih
    rw [List.length_cons,show 240*((p.length+1:Nat):Int)=240+240*(p.length:Int) by omega]
    exact h

theorem packPerm (h : p.Perm q) : (pack p).Perm (pack q) := by
  induction h with
  | nil => exact .nil
  | cons i _ ih => exact (ih.cons _).cons _
  | swap i j r =>
    exact List.Perm.append_right (pack r)
      (List.perm_append_comm (l₁:=[j.left,j.right]) (l₂:=[i.left,i.right]))
  | trans _ _ ih h => exact ih.trans h

theorem Better.tail (h : Better (pack (p++q)++t) wide) :
    Better (pack p++(pack q++t)) wide := by simpa [List.append_assoc] using h

theorem Better.head (h : Better (pack (p++q)++t) wide) :
    Better (pack q++(pack p++t)) wide := by
  have r := h.reorder ((packPerm (List.perm_append_comm (l₁:=q) (l₂:=p))).append_right t)
  exact Better.tail r

#print axioms Same.avoid
end RegisterLimit.Readout
