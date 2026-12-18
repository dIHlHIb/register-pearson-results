import StableBid
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q i j : Nat} {r w : Int}

theorem collectBids (h : Calibrated Q s) (p : Within t s) (len : 2*n+3≤t.length)
    (all : ∀ f∈t, Demand Q d r f) :
    ∃ v, Within v t ∧ v.length=2*n ∧ GainPath Q n d r v ∧ TopPath Q n v := by
  induction n generalizing t with
  | zero =>
    have z : Same [] 0 0 := ⟨_,_,_,_,_,.nil,.nil,rfl,by simp⟩
    exact ⟨[],⟨t,List.Perm.refl _⟩,rfl,⟨0,0,z,by simp,by simp⟩,0,by simp [z]⟩
  | succ n ih =>
    obtain ⟨f,g,u,q,a,b⟩ := bidTeam h p (by omega) all
    have w : Within u t := ⟨[f,g],List.perm_append_comm.trans q⟩
    have L := q.length_eq
    rw [List.length_cons,List.length_cons] at L
    obtain ⟨v,⟨z,e⟩,l,c,k⟩ := ih (w.trans p) (by omega) (fun _ e => all _ (w.sub e))
    rw [show n+1=1+n by omega]
    exact ⟨f::g::v,⟨z,((e.cons g).cons f).trans q⟩,by simp [l];omega,a.add c,b.add k⟩

/-- No two frequent grades can beat one another at a common price. -/
theorem noTrade (h : Calibrated Q s) (fit : ExactFit Q s) (le : i≤4) (lt : 0<i)
    (u : j≤4)
    (A : Large s 11 (Demand Q i (612+r*i)))
    (B : Large s 19 (Demand Q (-(j:Int)) (613-r*j))) : False := by
  obtain ⟨t,p,l,v⟩ := A
  obtain ⟨w,a,m,⟨x,X,z,E,c⟩,o⟩ := collectBids (n:=j) h p (by omega) v
  obtain ⟨k,f⟩ := a.trans p
  obtain ⟨t,q,e,y⟩ := B.after (k:=11) f (by omega)
  have W : Within k s := ⟨w,List.perm_append_comm.trans f⟩
  obtain ⟨u,g,n,⟨d,D,b,L,J⟩,P⟩ := collectBids (n:=i) h (q.trans W) (by omega) y
  obtain ⟨v,w'⟩ := g.trans q
  have t' : Within (w++u) s := ⟨v,by rw [List.append_assoc];exact (w'.append_left w).trans f⟩
  have Z : 2*(Q:Int) ∣ x+d := by
    have R := congrPlus E L
    rw [Int.mul_neg,Int.mul_assoc,Int.mul_assoc,Int.mul_comm (j:Int) (i:Int),
        Int.add_right_neg,Int.zero_emod] at R
    exact Int.dvd_iff_emod_eq_zero.mpr R
  have T := balance h fit t' (by rw [List.length_append];omega) (by omega)
    (o.add P) (z.append b) Z
  rw [Int.mul_add,Int.mul_assoc 2 _ (r*_),
    Int.mul_left_comm (j:Int) r,Int.mul_comm (j:Int) (i:Int)] at c
  rw [Int.mul_sub,Int.mul_assoc 2 _ (r*_),Int.mul_left_comm (i:Int) r] at J
  omega

#print axioms noTrade
end RegisterLimit.Readout
