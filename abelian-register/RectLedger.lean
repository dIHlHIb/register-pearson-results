import RectFee
namespace Slope.Rectangle
open UniqueSum UniqueSum.Group Reserve Grid
open RegisterLower (rightZero cancel)
variable {N s t D M : Nat} {G : Type} [Group G] {d : G}
    {a : RowN N G} {l c f h g b e : List (RowN N G)}


theorem pairCost (rect : N+1=s*(s+1)) (large : 4≤s) (inj : LongN N d)
    (bd : ∀ a∈l++h, Bounded d a)
    (low : ∀ a∈l, Lower d s a) (hi : ∀ a∈h, Upper d s a) (eq : l.length=h.length)
    (o : ∀ a∈e, Other d s a) (ok : Valid ((l++h)++e) D) :
    2*s*((l++h)++e).length+
      (total RowN.r e+total (width d) e-2*s*e.length)≤2*D+total (width d) ((l++h)++e) := by
  obtain ⟨x,y,p,_,cost⟩ := exchange rect large inj bd low hi (by omega)
  obtain ⟨u,v,base,r⟩ := baseline e
  have t := pathAppend p base
  rw [zero_add] at t
  have := ok _ _ t
  have := otherCost rect large o
  have pay := cost eq
  rw [Nat.add_mul,Nat.mul_assoc 4] at pay
  rw [List.length_append,List.length_append,addTotal,eq,Nat.mul_add,Nat.mul_add,Nat.mul_assoc 2 s]
  omega

private theorem anchorPrice (hc : ∀ a∈c, Anchor d s a) :
    total RowN.r c=s*c.length ∧ total (width d) c+c.length=s*c.length := by
  induction c with
  | nil => simp [total]
  | cons a c ih =>
    have := ih (fun a m => hc a (by simp [m]))
    have := hc a (by simp)
    change a.r+total RowN.r c=s*(c.length+1) ∧
      width d a+total (width d) c+(c.length+1)=s*(c.length+1)
    rw [Nat.mul_succ]
    unfold Anchor at this
    omega

theorem ledger (rect : N+1=s*(s+1)) (large : 4≤s) (inj : LongN N d)
    (bd : ∀ a∈(c++h)++e, Bounded d a)
    (hc : ∀ a∈c, Anchor d s a) (hi : ∀ a∈h, Upper d s a) (size : h.length≤c.length)
    (o : ∀ a∈e, Other d s a) (ok : Valid ((c++h)++e) D) :
    2*s*((c++h)++e).length+(total RowN.r e+total (width d) e-2*s*e.length)≤
      2*D+total (width d) ((c++h)++e)+c.length := by
  let u := c.take h.length
  let v := c.drop h.length
  have split : u++v=c := List.take_append_drop _ _
  have eq : u.length=h.length := by simp [u,List.length_take,Nat.min_eq_left size]
  have perm : ((c++h)++e).Perm ((u++h)++(v++e)) := by
    rw [←split]; exact Grid.swap u v h e
  have low (a) (m : a∈u) : Lower d s a := Nat.le_of_eq (hc a (split ▸ List.mem_append_left v m)).2
  obtain ⟨x,y,p,_,cost⟩ := exchange rect large inj
    (fun a m => bd a (perm.mem_iff.mpr (List.mem_append_left _ m))) low hi (by omega)
  obtain ⟨i,j,t,r⟩ := baseline (v++e)
  have z := pathAppend p t
  rw [zero_add] at z
  have := valid_perm perm ok _ _ z
  have := otherCost rect large o
  have := anchorPrice (c:=v) (fun a m => hc a (split ▸ List.mem_append_right u m))
  have pay := cost eq
  rw [Nat.add_mul,Nat.mul_assoc 4] at pay
  have len := congrArg List.length split
  rw [List.length_append] at len
  rw [addTotal] at r
  rw [perm.length_eq,totalPerm (width d) perm,List.length_append,List.length_append,
    List.length_append,addTotal,addTotal (width d) v e,eq]
  simp only [Nat.mul_add,Nat.mul_assoc 2 s]
  have more := otherCost rect large o
  rw [Nat.mul_assoc] at more
  omega

theorem funded (rect : N+1=s*(s+1)) (large : 4≤s) (inj : LongN N d)
    (bd : ∀ a∈(h++e)++c, Bounded d a)
    (hc : ∀ a∈c, Anchor d s a) (hi : ∀ a∈h, Upper d s a)
    (o : ∀ a∈e, Other d s a) (ok : Valid ((h++e)++c) D)
    (root : bases ((h++e)++c)=0) (rad : total RowN.r ((h++e)++c)≤2*D)
    (short : 2*D<s*((h++e)++c).length)
    (decline : 2*D+s*total (width d) ((h++e)++c)<N*((h++e)++c).length)
    (fee : 2*s*((h++e)++c).length+(total RowN.r e+total (width d) e-2*s*e.length)≤
      2*D+total (width d) ((h++e)++c)+c.length) : False := by
  obtain ⟨J,big,limit,caps,more⟩ := available rect large inj o
  have wh : total (waste s) h=0 := by
    have width := wide rect large
    suffices ∀ r : List (RowN N G), (∀ a∈r, Upper d s a) → total (waste s) r=0 from this h hi
    intro r
    induction r with
    | nil => intro; rfl
    | cons a r ih =>
      intro high
      have := (high a (by simp)).1
      have := ih (fun a m => high a (by simp [m]))
      change waste s a+total (waste s) r=0
      rw [waste,if_neg (by omega)]
      omega
  have top (a) (m : a∈h) : Fits d a J := by
    intro x hx
    obtain ⟨i,le,eq⟩ := (bd a (by simp [m])).2 x hx
    have := (hi a m).2
    exact ⟨i,by omega,eq⟩
  have all (a) (m : a∈h++e) : Can d s J a := by
    rcases List.mem_append.mp m with u|v
    · exact Or.inl (top a u)
    exact caps a v
  have all' (k : 0<total (waste s) e) (a) (m : a∈h++e) : Fits d a J := by
    rcases List.mem_append.mp m with u|v
    · exact top a u
    exact more k a v
  obtain ⟨j,u,v,p,cap,charge⟩ := draw _ large (wide rect large) (by omega) all all'
  have ac := anchorPrice hc
  have totalLen : ((h++e)++c).length=(h++e).length+c.length := List.length_append
  rw [addTotal] at rad
  have gain := budget (b:=h++e) (wide rect large) (by
    have z := short
    rw [totalLen,Nat.mul_add] at z
    omega)
  rw [addTotal (waste s),wh,Nat.zero_add] at gain charge
  rw [Nat.min_eq_left gain] at charge cap
  have room := cash (c:=c) (j:=j) large short fee decline rect (by omega) (by omega)
  have full (a) (m : a∈c) : Full (s-1) s a d := by
    obtain ⟨r,w⟩ := hc a m
    have f := complete rect large (bd a (by simp [m])) inj (by omega)
    rw [r,show width d a=s-1 by omega] at f
    exact f
  have nn := wide rect large
  have t := fullPathFromZero (c:=s-1) (r:=s) (by omega)
    (by rw [Nat.sub_add_cancel (by omega),Nat.mul_comm,←rect])
    (fun i j lt le => inj _ _ lt (by omega)) full j room
  have combined := rawAppend p t
  rw [add_comm,opposite] at combined
  have := rawCost ok root combined
  have := Nat.mul_le_mul_left (s+1) (Nat.min_le_left j ((h++e).length+total (waste s) e))
  rw [totalLen,Nat.mul_add] at short
  omega

#print axioms ledger
#print axioms funded
end Slope.Rectangle
