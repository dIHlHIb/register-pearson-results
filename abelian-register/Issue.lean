import Deck
import Block
import Fee
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {U P N : Int}

theorem Few.free (h : Few f n) (w : x+10*n≤101+(RegisterLimit.Binary.fee n:Int)) :
    Offer [f] 0 false x := by
  obtain ⟨l,p,q⟩ := h
  obtain ⟨i,j,a,c,e,r⟩ := feePair l p
  obtain ⟨d,b⟩ := q i j a c e
  have v := Delta.one f a c
  rw [d,b,Int.sub_self,Bool.xor_self] at v
  exact ⟨_,v,by omega⟩

theorem neutral (s : List Row) (h : ∀ f∈s,Few f 5) :
    Offer s 0 false (51*(s.length:Int)) := by
  induction s with
  | nil => exact ⟨_,.nil,by decide⟩
  | cons f s ih =>
    have A := (h f (List.mem_cons_self ..)).free (x:=51) (by decide)
    have B := ih (fun f p => h _ (List.mem_cons_of_mem _ p))
    exact (A.add B).down (by rw [List.length_cons];omega)

def Ready (Q : Nat) (s : List Row) (U P N : Int) :=
  ∃ b t u, (t++u).Perm s ∧ Stock Q t U P N b ∧ Offer u 0 false (51*(u.length:Int))

theorem stockOf (q : Extras Q t) (h : ∀ f∈s,Few f 5)
    (p : Large s 13 (fun f => ∃ b, Plays f U P N b))
    (w : (U=1 ∧ (P=50 ∨ P=51)) ∨ (U=2 ∧ P=102)) : Ready Q (t++s) U P N := by
  have E : Large s 13 (fun f => Plays f U P N false ∨ Plays f U P N true) := by
    apply p.reduce (by decide)
    rintro f ⟨b,k⟩
    cases b
    · exact .inl k
    exact .inr k
  obtain ⟨b,v,⟨u,r⟩,k,l⟩ : ∃ b, Large s 7 (fun f => Plays f U P N b) := by
    rcases E.splitTwo (k:=7) (m:=7) (by decide) with a|a
    · exact ⟨_,a⟩
    exact ⟨_,a⟩
  refine ⟨b,t++v,u,by rw [List.append_assoc];exact r.append_left t,makeStock q l (by omega) w,?_⟩
  exact neutral u (fun f a => h f (r.subset (List.mem_append.mpr (.inr a))))

theorem reserve (h : ∀ f∈s,Few f 5) (a : Large s (2*Q+29) Sized) :
    Ready Q s 1 50 52 ∧ (Ready Q s 1 51 52 ∨ Ready Q s 2 102 102) := by
  obtain ⟨t,u,e,q,k⟩ := extras (n:=Q) (a.reduce (by omega) (fun _ p => p))
  have l := a.after (k:=25) e (by omega)
  have v : ∀ f∈u,Few f 5 := fun f b => h f (e.subset (List.mem_append.mpr (.inr b)))
  have B : Large u 25 Good := by
    obtain ⟨r,p,z,g⟩ := l
    exact ⟨_,p,z,fun f m => ⟨g f m,v _ (p.sub m)⟩⟩
  have E {U P N} (p : Ready Q (t++u) U P N) : Ready Q s U P N := by
    obtain ⟨b,r,g,l,h,w⟩ := p
    exact ⟨b,r,g,l.trans e,h,w⟩
  constructor
  · apply E;apply stockOf q v _ (by decide)
    apply B.reduce (by decide)
    intro f k
    obtain ⟨b,r,w⟩ := k.cards.2.1
    exact ⟨b,k.cards.1.1,r,w⟩
  have A : Large u 25 (fun f => (∃ b, Plays f 1 51 52 b) ∨ (∃ b, Plays f 2 102 102 b)) := by
    apply B.reduce (by decide)
    intro f k
    rcases k.cards.2.2 with ⟨b,r,w⟩|⟨b,r,w⟩
    · exact .inl ⟨b,k.cards.1.1,r,w⟩
    exact .inr ⟨b,k.cards.1.1,r,w⟩
  rcases A.splitTwo (k:=13) (m:=13) (by decide) with a|a
  · exact .inl (E (stockOf q v a (by decide)))
  exact .inr (E (stockOf q v a (by decide)))

theorem Ready.bill {H : Int} (p : Ready Q s U P N)
    (a : Sharp (16*(Q:Int)) (f::(v++s))) (h : Offer v 0 false z) (l : 51*(v.length:Int)+49≤z+H) :
    ∃ b, Toll Q f U P N b H := by
  obtain ⟨b,t,u,e,k,w⟩ := p
  have r : (t++(v++u)).Perm (v++s) := by
    rw [←List.append_assoc]
    have y := (show (t++v).Perm (v++t) from List.perm_append_comm).append_right u
    rw [List.append_assoc v] at y
    exact y.trans (e.append_left v)
  exact ⟨b,paid (a.perm (r.cons f)) k (h.add w) (by rw [List.length_append];omega)⟩

#print axioms reserve
end RegisterLimit.Readout.Cut
