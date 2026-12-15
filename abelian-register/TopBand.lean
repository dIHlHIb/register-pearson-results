import TopBalance
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a b c : Row G} {l r t s : List (Row G)}
  {i j k n m u v x y p w D : Nat}
variable {f : Nat → Nat}


theorem Flow.app {k m u v : Nat} (r : Flow d l i j x y) (h : Flow d t k m u v) :
    Flow d (l++t) (i+k) (j+m) (x+u) (y+v) := by
  obtain ⟨z,s,e⟩ := r
  obtain ⟨b,p,t⟩ := h
  refine ⟨_,pathAppend s p,?_⟩
  rw [mul_add,mul_add,e,t,add_assoc,←add_assoc (mul d j),add_comm (mul d j),add_assoc,add_assoc]

theorem Ready.limit (h : Ready d (r++l)) (no : ¬Uniform d (r++l))
    (small : r.length≤2) (f : Flow d r i j x y) (hi : i≤16) (hj : j≤16) :
    2*x+57*j≤2*y+57*i+56*r.length+1 := by
  obtain ⟨t,s,p,len,stk⟩ := reserve h no
  have cap := h.many
  rw [List.length_append] at cap
  have u := h.perm (p.append_left r)
  obtain ⟨p,q,m,n,v,e,c⟩ := balanceMoves h.inj
    (fun a m => u.rows a (List.mem_append_right _ m)) stk (by omega) hi hj
  have z := (f.app v).stop u.ok e
  rw [List.length_append] at z
  omega

theorem Turn.single (g : Turn d a i j x y) : Flow d [a] i j x y := by
  obtain ⟨z,t,h⟩ := g
  have w := Path.cons t Path.nil
  rw [rightZero] at w
  exact ⟨_,w,h⟩

def RangeBound (d : G) (e : Nat → G) (b : Nat) :=
  ∀ x y i j, x≤255 → y≤255 → i≤8 → j≤8 →
    e x=mul d i+e 0 → e y=mul d j+e 0 → 2*x+57*j≤2*y+57*i+b

noncomputable def loss (d : G) (e : Nat → G) := by
  classical
  exact if RangeBound d e 56 then 0 else (1 : Nat)

theorem tableTurn (hz : a.base=0) (hx : x≤255) (hy : y≤255)
    (p : a.f x=mul d i+a.f 0) (q : a.f y=mul d j+a.f 0) : Turn d a i j x y := by
  let z := delta (mul d i) (mul d j)
  have e : mul d i=z+mul d j := (delta_spec _ _).symm
  exact ⟨z,⟨hx,hy,by rw [p,q,hz,zero_add,e,add_assoc]⟩,e⟩

theorem Ready.band (h : Ready d l) (no : ¬Uniform d l) (ha : a∈l) :
    RangeBound d a.f (56+loss d a.f) := by
  unfold loss
  split
  · assumption
  intro x y i j hx hy hi hj p q
  have turn := tableTurn ((h.rows _ ha).zero h.inj) hx hy p q
  obtain ⟨r,v⟩ := expose ha
  have z := (h.perm v).limit (r:=[a]) (l:=r)
    (fun u => no (fun a m => u _ (v.mem_iff.mp m))) (by simp) turn.single (by omega) (by omega)
  simp only [List.length_cons,List.length_nil] at z
  omega

theorem badTurn (hz : a.base=0) (nz : ¬RangeBound d a.f 56) :
    ∃ i j x y, i≤8 ∧ j≤8 ∧ Turn d a i j x y ∧ 2*y+57*i+57≤2*x+57*j := by
  apply Classical.byContradiction
  intro no
  apply nz
  intro x y i j hx hy hi hj p q
  apply Nat.le_of_not_gt
  intro z
  exact no ⟨_,_,_,_,hi,hj,tableTurn hz hx hy p q,by omega⟩

theorem noTwoLosses (h : Ready d (a::b::l)) (no : ¬Uniform d (a::b::l))
    (p : ¬RangeBound d a.f 56) (q : ¬RangeBound d b.f 56) : False := by
  obtain ⟨i,j,x,y,u,v,t,c⟩ := badTurn (h.head.zero h.inj) p
  obtain ⟨k,m,r,s,g,w,f,z⟩ := badTurn ((h.rows b (by simp)).zero h.inj) q
  have bound := h.limit (r:=[a,b]) (l:=l) no (by simp) (Flow.cons t f.single) (by omega) (by omega)
  simp only [List.length_cons,List.length_nil] at bound
  omega

theorem Ready.limited (h : Ready d l) (no : ¬Uniform d l) :
    total (fun a => loss d a.f) l≤1 := by
  obtain ⟨r,t,p,bad,good⟩ := cut (fun a : Row G => ¬RangeBound d a.f 56) l
  have u : total (fun a => loss d a.f) t=0 := by
    clear p
    induction t with
    | nil => rfl
    | cons a t ih =>
      have g := Classical.byContradiction (good a (by simp))
      have z := ih (fun b m => good b (by simp [m]))
      change loss d a.f+total (fun a => loss d a.f) t=0
      rw [z,loss,if_pos g]
  rw [totalPerm _ p,addTotal,u,Nat.add_zero]
  match r with
  | [] => exact Nat.zero_le _
  | [a] =>
    change loss d a.f+0≤1
    unfold loss; split <;> omega
  | a::b::r =>
    exact (noTwoLosses (h.perm p) (fun w => no (fun a m => w _ (p.mem_iff.mp m)))
      (bad _ (by simp)) (bad _ (by simp))).elim

#print axioms Ready.band
#print axioms Ready.limited

end Slope.Grid
