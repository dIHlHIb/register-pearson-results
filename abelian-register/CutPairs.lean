import CutCards
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

def Double (f g : Row) := ∃ k, Shows f k ∧ Shows g k

theorem double (h : Large s n (fun f => Aligned52 f.m)) (l : 65≤n) :
    ∃ f g t, (f::g::t).Perm s ∧ Double f g := by
  have a : Large s n (fun f => ∃ i, i<64 ∧ ∃ k : Card, k.id=i ∧ Shows f k) := by
    apply h.reduce (Nat.le_refl _)
    intro f p
    obtain ⟨k,q⟩ := deal p
    exact ⟨_,k.number,k,rfl,q⟩
  obtain ⟨i,_,u,⟨v,w⟩,m,b⟩ := chooseClass (A:=fun i f => ∃ k : Card,k.id=i ∧ Shows f k)
    (m:=2) a (by omega)
  match u with
  | [f,g] =>
    obtain ⟨k,r,p⟩ := b f (by simp)
    obtain ⟨j,t,q⟩ := b g (by simp)
    rw [Card.unique (t.trans r.symm)] at q
    exact ⟨f,g,v,w,k,p,q⟩
  | [] | [_] | _::_::_::_ => simp at m

inductive Bank : List Row → Prop
  | nil : Bank []
  | cons {f g s} (p : Double f g) (q : Bank s) : Bank (f::g::s)

theorem collect (h : Large s (2*n+64) (fun f => Aligned52 f.m)) :
    ∃ t u, (t++u).Perm s ∧ Bank t ∧ t.length=2*n := by
  induction n generalizing s with
  | zero => exact ⟨[],s,List.Perm.refl _,.nil,rfl⟩
  | succ n ih =>
    obtain ⟨f,g,t,m,p⟩ := double h (by omega)
    obtain ⟨a,b,r,k,l⟩ := ih (s:=t) (h.after (t:=[f,g]) (u:=t) m (by simp;omega))
    exact ⟨f::g::a,b,((r.cons g).cons f).trans m,.cons p k,by simp [l];omega⟩

theorem doubled (p : Offer [f] d b x) (q : Offer [g] d b x) :
    Offer [f,g] (d+d) false (x+x) := by simpa using p.add q

theorem Double.even (p : Double f g) (l : -2≤d) (u : d≤8) (k : d%2=0) :
    Offer [f,g] d false (if d=8 then 510 else 102+52*d) := by
  obtain ⟨_,a,b⟩ := p
  rcases show d= -2 ∨ d=0 ∨ d=2 ∨ d=4 ∨ d=6 ∨ d=8 by omega with h|h|h|h|h|h <;> subst d
  · exact doubled a.neg b.neg
  · exact doubled a.zero b.zero
  · exact doubled a.one b.one
  · exact doubled a.two b.two
  · exact doubled a.three b.three
  · exact doubled a.four b.four

theorem Double.odd (p : Double f g) :
    ∃ b, Offer [f,g] 1 b 154 ∧ Offer [f,g] 7 b 458 := by
  obtain ⟨k,a,b⟩ := p
  refine ⟨_,a.zero.add b.one,?_⟩
  have h := a.four.add b.peak
  rw [show xor k.four (xor k.four (xor k.zero k.one))=xor k.zero k.one by simp] at h
  exact h

theorem Bank.even (p : Bank s) (l : -(s.length:Int)≤d) (u : d≤4*(s.length:Int))
    (k : d%2=0) :
    Offer s d false (if d≤s.length then 51*(s.length:Int)+52*d else 51*(s.length:Int)+51*d) := by
  induction p generalizing d with
  | nil =>
    have : d=0 := by simp at *;omega
    exact ⟨_,by rw [this];exact Delta.nil,by simp [this]⟩
  | @cons f g s a b ih =>
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one] at *
    let q := if d≤0 then min (-d) 2 * (-1) else if d≤(s.length:Int)+2 then min d 2 else min d 8
    have y : -2≤q ∧ q≤8 ∧ q%2=0 ∧ -(s.length:Int)≤d-q ∧ d-q≤4*(s.length:Int) ∧
        (0≤d → 0≤q ∧ q≤d) ∧ (d≤(s.length:Int)+2 → q≤2 ∧ d-q≤s.length) := by
      unfold q;split <;> first | omega | (split <;> omega)
    have m := (a.even y.1 y.2.1 y.2.2.1).add (ih y.2.2.2.1 y.2.2.2.2.1 (by omega))
    rw [show q+(d-q)=d by omega,show xor false false=false by rfl] at m
    apply m.down
    split <;> split <;> split <;> omega

#print axioms Bank.even
end RegisterLimit.Readout.Cut
