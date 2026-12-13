import IntervalReverse
namespace IntervalRows
variable {n s g h B t k : Nat} {l r : List Row}

theorem cut (P : Row → Prop) (l : List Row) :
    ∃ a b : List Row, l.Perm (a++b) ∧ (∀ f∈a, P f) ∧ (∀ f∈b, ¬P f) := by
  induction l with
  | nil => exact ⟨[],[],by simp⟩
  | cons f l ih =>
    obtain ⟨a,b,p,x,y⟩ := ih
    by_cases z : P f
    · exact ⟨f::a,b,p.cons _,by simpa [z] using x,y⟩
    exact ⟨a,f::b,(p.cons f).trans List.perm_middle.symm,x,by simpa [z] using y⟩

def Limit (n : Nat) (l : List Row) (D : Nat) :=
  ∀ x y p, Pick n l x p → Pick n l y p → x≤y+2*D

theorem crowded {D : Nat} (safe : Limit n (l++r) D)
    (rect : n+1=g*s) (gp : 0<g) (hs : 2≤s)
    (low : ∀ f∈l, f n<s) (high : ∀ f∈r, s≤f n)
    (all : ∀ f∈l++r, Filled n f) (room : r.length≤width n l) :
    (g-1)*(l++r).length≤2*D := by
  obtain ⟨x,y,p,j,a,b,lo,hi,c⟩ := supply rect gp hs
    (fun f hf => all f (by simp [hf])) low room
  by_cases need : ∃ f∈r, ¬Flat n g f
  · obtain ⟨u,v,q,first,second,d⟩ := repay gp hs
      (fun f hf => ⟨all f (by simp [hf]),high f hf⟩) need lo hi
    have upper := concat a first
    rw [show p+j+q=p+(q+j) by omega] at upper
    have := safe _ _ _ upper (concat b second)
    rw [List.length_append,Nat.mul_add]
    omega
  have flat (f) (hf : f∈l++r) : Flat n g f := by
    rcases List.mem_append.mp hf with good|bad
    · obtain ⟨u,v,hu,hv,e,loss⟩ := neutral (all f hf)
      have big : g-1≤n/(f n+1) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have := Nat.mul_le_mul_left (g-1) (show f n+1≤s from low f good)
        rw [Nat.sub_mul g _ s,Nat.one_mul] at this
        omega
      exact ⟨u,v,hu,hv,e,by omega⟩
    exact Classical.byContradiction (fun miss => need ⟨f,bad,miss⟩)
  obtain ⟨u,v,w,p₁,p₂,charge⟩ := idle flat
  have := safe _ _ _ p₁ p₂
  omega

theorem sparse {D : Nat} (safe : Limit n (l++r) D)
    (rect : n+1=g*s) (hs : 2≤s) (hp : 0<h) (up : h≤g)
    (ceil : n+1≤h*(s+1)) (hb : B=s*(g-h)) (fee : Fee n s h B)
    (size : l.length+r.length=t) (len : width n l≤r.length)
    (low : ∀ f∈l, f n<s) (high : ∀ f∈r, s≤f n)
    (all : ∀ f∈l++r, Filled n f)
    (budget : width n (l++r)+k≤s*(t)) :
    (h-1)*(t)+B*k≤2*D := by
  have back := refund (l:=r) (i:=width n l) (fun f hf =>
    ⟨all f (by simp [hf]),high f hf⟩) (by omega) hp fee (by omega)
  obtain ⟨x,y,p,left,right,pay⟩ := back
  have a := concat (top n l) left
  have b := concat (bottom (n:=n) (l:=l) (fun f hf => all f (by simp [hf]))) right
  rw [Nat.zero_add (p+_),Nat.add_comm p] at b
  have col := safe _ _ _ a b
  have charge := saving rect up hp hb ceil low
  rw [catWidth] at budget
  have limit := Nat.mul_le_mul_left B budget
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc B s] at limit
  have bill := congrArg (fun z => (h-1+B*s)*z) size
  dsimp only at bill
  rw [Nat.mul_add,Nat.add_mul _ _ (t)] at bill
  omega

theorem priced {D : Nat} (safe : Limit n l D)
    (rect : n+1=g*s) (hs : 2≤s) (hp : 0<h) (up : h≤g)
    (ceil : n+1≤h*(s+1)) (hb : B=s*(g-h)) (fee : Fee n s h B)
    (size : l.length=t) (all : ∀ f∈l, Filled n f)
    (budget : width n l+k≤s*(t)) :
    min ((g-1)*(t)) ((h-1)*(t)+B*k)≤2*D := by
  have ok {a : List Row} (p : l.Perm a) : Limit n a D :=
    fun _ _ _ x y => safe _ _ _ (reorder p.symm x) (reorder p.symm y)
  obtain ⟨a,b,p,low,high⟩ := cut (fun f => f n<s) l
  by_cases few : width n a≤b.length
  · apply Nat.le_trans (Nat.min_le_right _ _)
    apply sparse (ok p) rect hs hp up ceil hb fee _ few low
      (fun f hf => Nat.le_of_not_gt (high f hf)) (fun f hf => all f (p.mem_iff.mpr hf))
    · rwa [←wide n p]
    · rw [←List.length_append,←p.length_eq,size]
  have large := crowded (ok p) rect (by omega) hs low
    (fun f hf => Nat.le_of_not_gt (high f hf)) (fun f hf => all f (p.mem_iff.mpr hf))
    (by omega)
  rw [←p.length_eq,size] at large
  omega
#print axioms priced
end IntervalRows
