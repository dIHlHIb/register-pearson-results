import LocalTurn
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


def Wide (f : Row) := ∃ d b, Atom d b f ∧ 5≤d ∧ d≤54

def Traced (s : List Row) (d : Int) (b : Bool) :=
  Delta s d b ∧ 5*(s.length:Int)≤d ∧ d≤54*(s.length:Int)

def Circuit (s : List Row) :=
  ∃ t d, Within t s ∧ 0<t.length ∧ Traced t d false ∧ 8∣d

def serial (d : Int) (b : Bool) : Nat := (d%8).toNat+(if b then 8 else 0)

theorem serialEq (h : serial d b=serial a c) : 8∣d-a ∧ b=c := by
  cases b <;> cases c <;> simp [serial] at * <;> omega

theorem traceStates (h : ∀ f∈s, Wide f) (p : ¬Circuit s) (z : Int) (b : Bool) :
    ∃ l : List Nat, l.Nodup ∧ l.length=s.length+1 ∧
      ∀ i∈l, ∃ t d c, Within t s ∧ Traced t d c ∧ i=serial (z+d) (xor b c) := by
  have nil (s : List Row) : Within [] s ∧ Traced [] 0 false :=
    ⟨⟨s,List.Perm.refl _⟩,⟨_,_,_,_,_,_,.nil,.nil,rfl,rfl⟩,by simp⟩
  induction s generalizing z b with
  | nil => exact ⟨[serial (z+0) (xor b false)],by simp,rfl,by
      intro i m;obtain rfl := List.mem_singleton.mp m
      exact ⟨_,_,_,(nil _).1,(nil []).2,rfl⟩⟩
  | cons f s ih =>
    obtain ⟨d,c,q,u,v⟩ := h f (by simp)
    have w : Within s (f::s) := Within.right [f] s
    have e : ¬Circuit s := by
      rintro ⟨t,x,r,y⟩;exact p ⟨_,_,r.trans w,y⟩
    obtain ⟨l,a,g,y⟩ := ih (fun j m => h j (by simp [m])) e (z+d) (xor b c)
    have step (i : Nat) (m : i∈l) :
        ∃ t d c, Within t (f::s) ∧ 0<t.length ∧ Traced t d c ∧ i=serial (z+d) (xor b c) := by
      obtain ⟨t,x,o,r,⟨k,j,l⟩,b'⟩ := y i m
      exact ⟨_,_,_,r.cons f,by simp,⟨q.delta.add k,by rw [List.length_cons];omega,
        by rw [List.length_cons];omega⟩,by rw [b',Int.add_assoc,Bool.xor_assoc]⟩
    refine ⟨serial z b::l,List.nodup_cons.mpr ⟨?_,a⟩,by simp [g],?_⟩
    · intro m
      obtain ⟨t,x,o,r,k,j,b'⟩ := step _ m
      obtain ⟨l,v⟩ := serialEq b'
      have no : o=false := by revert v;cases b <;> cases o <;> decide
      subst o
      exact p ⟨_,_,r,k,j,by omega⟩
    intro i m
    rcases List.mem_cons.mp m with rfl|o
    · exact ⟨_,_,_,(nil _).1,(nil []).2,by simp⟩
    obtain ⟨t,x,o,r,_,k,b'⟩ := step i o
    exact ⟨_,_,_,r,k,b'⟩

theorem lengthInside {α : Type} {l v : List α} (a : l.Nodup) (b : ∀ x∈l, x∈v) :
    l.length≤v.length := by
  induction l generalizing v with
  | nil => simp
  | cons x l ih =>
    obtain ⟨no,r⟩ := List.nodup_cons.mp a
    obtain ⟨s,t,rfl⟩ := List.append_of_mem (b x (by simp))
    have w := ih (v:=s++t) r (by
      intro y m
      have z : y≠x := by rintro rfl;contradiction
      have p := b y (by simp [m])
      simpa [z] using p)
    simp only [List.length_append,List.length_cons] at *
    omega

theorem circuit16 (h : ∀ f∈s, Wide f) (e : 16≤s.length) : Circuit s := by
  apply Classical.byContradiction;intro p
  obtain ⟨l,a,g,r⟩ := traceStates h p 0 false
  have q := lengthInside (v:=List.range 16) a (by
    intro i m;obtain ⟨t,x,o,_,_,rfl⟩ := r i m
    apply List.mem_range.mpr
    unfold serial;split <;> omega)
  rw [List.length_range] at q;omega


#print axioms circuit16
end RegisterLimit.Readout
