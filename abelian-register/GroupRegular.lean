import GroupCells
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero)
open Slope (mul delta delta_eq)
open Readout
attribute [local instance] small
variable {s t : List Row} {f : Row} {i j k L d w M : Nat} {r q : Int} {J : Nat}
attribute [local instance] laneGroup dualGroup
variable {F A B : V (Dual J)}


theorem regularApprox (p : Paid (main J) (side J) 5 L d F) (no : ¬Thin f) :
    ∃ A, Lives (book J f) 255 52 F A ∧
      Paid (main J) (side J) 5 L (d+5) (plusV F A) := by
  let W (B : V (Dual J)) := ∃ A, Lives (book J f) 255 52 F A ∧
    Paid (main J) (side J) 5 L (d+5) (plusV B A)
  have sm (B : V (Dual J)) (t : Paid (main J) (side J) 5 L (d+5) B) : W B :=
    ⟨nilV,fun _ s => by contradiction,by rwa [vn]⟩
  have cl : Closed W := by
    rintro B C ⟨A,u,v⟩ ⟨D,x,y⟩
    exact ⟨plusV A D,u.plus x,by rw [vshuffle];exact v.plus y⟩
  change W F
  apply Classical.byContradiction
  intro outside
  obtain ⟨U,c,s,l,o,a,t⟩ := mark (sm _ Paid.zero) cl outside
  have lo : powD (main J) 5 c=nilV := by
    funext x
    exact Tag.off l o (s _ (sm _ ((p.main 5).move x))) (markPow l t (main J) 5 x)
  have hi : dr (side J) c=nilV := by
    funext x
    exact Tag.off l o (s _ (sm _ ((p.flag (sideTwice J)).move x))) (markStep l t (side J) x)
  have inv (x : (Dual J)) : c (x+(side J))=c x := congrFun (eqV hi).symm x
  have same (x : Int) (b : Bool) : c (entry J x b)=c (entry J x false) := by
    cases b
    · rfl
    · have u := inv (entry J x false)
      rw [←entrySide] at u
      rwa [←entryAdd,Int.add_zero,Bool.false_xor] at u
  have stat : Still (fun x => x=(side J)) c := fun u h => h.symm ▸ hi
  have pan : Panel (main J) (fun x => x=(side J)) := by
    intro z
    obtain ⟨i,h⟩ := (axesWide J) z
    exact ⟨i,(side J),rfl,h⟩
  apply no
  refine ⟨fun x => c (entry J x false),a,?_,?_,?_⟩
  · intro x y h
    have t' := Paid.jump (u:=x) (v:=y) (b:=false)
      (show Paid (main J) (side J) 5 4 0 c from
        ⟨fun _ v => kill lo (by omega),fun _ _ => kill (show powD (main J) 0 (dr (side J) c)=nilV from hi) (by omega)⟩)
      3 (by change (8:Int) ∣ x-y;omega)
    have h' := congrFun (eqV (t'.1 0 (by decide))).symm (entry J y false)
    change c (entry J y false+delta (entry J x false) (entry J y false))=c (entry J y false) at h'
    rwa [add_comm,Slope.delta_spec] at h'
  · intro x
    have t' := stable pan (F:=powD (main J) 4 c) lo (stat.lin (powLin _ 4)) (entry J x false)
    rw [←show (2:Nat)^2=4 by decide,←powStep] at t'
    rw [show mul (main J) (2^2) = entry J 4 false from (ladderStep 4).symm,←entryZero J] at t'
    change xor (c (entry J x false)) (c (entry J x false+entry J 4 false)) =
      xor (c (entry J 0 false)) (c (entry J 0 false+entry J 4 false)) at t'
    rwa [←entryAdd,Bool.false_xor,entryZero,zero_add] at t'
  · intro x y u v
    have big : W (tr (delta (book J f x) (book J f y)) F) :=
      ⟨tr (delta (book J f x) (book J f y)) F,fun _ r => ⟨x,y,u,v,r⟩,by rw [cancelV];exact Paid.zero⟩
    have off := Tag.off l o (s _ big) (t _)
    have e : delta (book J f x) (book J f y)=
        entry J (f.m x-f.m y) (xor (f.bit x) (f.bit y)) := by
      rw [delta_eq,book,book,←entryAdd,Int.sub_add_cancel,Bool.xor_assoc,
        Bool.xor_self,Bool.xor_false]
    rwa [e,same] at off

theorem slimTicket (bad : ¬Thin f) : Ticket J 5 10 [f] 92 := by
  apply Ticket.ofApprox
  intro L d F p i
  have app : ∃ A, Lives (book J f) 255 (92-10*i) F A ∧
      Paid (main J) (side J) 5 L (d+(i+1)) (plusV F A) := by
    by_cases h : i=4
    · subst i; exact regularApprox p bad
    apply approximate (axesWide J) (sideTwice J) p
    by_cases l : i<10
    · exact (show ∀ j : Fin 10, j.val≠4 →
        max (j.val+1) (2*(j.val+1-5))*(92-10*j.val)≤255 by decide) ⟨i,l⟩ h
    rw [show 92-10*i=0 by omega,Nat.mul_zero];omega
  obtain ⟨A,m,a⟩ := app
  have same : Reach [] 0 A A := by
    intro z t
    refine ⟨_,_,_,_,_,_,.nil,.nil,by decide,?_⟩
    rwa [delta,entryZero,opposite,rightZero]
  exact ⟨A,same.push m (by omega),a⟩

open Classical
theorem regularTicket (s : List Row) : Ticket J 5 10 s (91*(s.length:Int)+missing Thin s) := by
  induction s with
  | nil => exact baseTicket (C:=91) [] (w:=5) (P:=10) (fun i => by
      by_cases h : i<10
      · exact (show ∀ j : Fin 10, 91≤gapAt 255 5 j.val+10*j.val by decide) ⟨i,h⟩
      omega)
  | cons f s ih =>
    rw [List.length_cons,missing]
    split
    · have a : Ticket J 5 10 [f] 91 := baseTicket (C:=91) [f] (w:=5) (P:=10) (fun i => by
        by_cases h : i<10
        · exact (show ∀ j : Fin 10, 91≤gapAt 255 5 j.val+10*j.val by decide) ⟨i,h⟩
        omega)
      have v := Ticket.add a ih
      rw [show (91:Int)+_ = 91*((s.length+1:Nat):Int)+((missing Thin s+0:Nat):Int)
        from (show (91:Int)+(91*(s.length:Int)+missing Thin s) = _ by omega)] at v
      exact v
    · rename_i no
      have v := Ticket.add (slimTicket no) ih
      rw [show (92:Int)+(91*(s.length:Int)+missing Thin s) =
          91*((s.length+1:Nat):Int)+((missing Thin s+1:Nat):Int) by omega] at v
      exact v

theorem nearCount {dec : Decoder} {D : Nat} (n : 2^J=4*s.length)
    (ok : Window ((2^J:Nat):Int) s dec D) (win : D≤51*s.length+5) : missing Thin s≤45 := by
  have h := Ticket.bound (regularTicket s) ok
  omega

theorem regularCountWide {dec : Decoder} {D : Nat} (n : 2^J=4*s.length)
    (ok : Window ((2^J:Nat):Int) s dec D) (win : D+3≤51*s.length) : missing Thin s≤37 := by
  have h := Ticket.bound (regularTicket s) ok
  omega

theorem regularCount {dec : Decoder} {D : Nat} (n : s.length=256)
    (ok : Band s dec D) (win : D≤13053) : missing Thin s≤37 :=
  regularCountWide (J:=10) (by omega) ok (by omega)

#print axioms regularApprox
#print axioms regularCount
end RegisterLimit.Weighted
