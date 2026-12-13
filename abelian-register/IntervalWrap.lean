import IntervalSplit
namespace IntervalRows
open Counting
variable {n t D M s g h m k x y a b : Nat} {l : List Row} {enc : Nat → Row}

def rows (enc : Nat → Row) (t : Nat) := (List.range t).reverse.map enc
def Possible (t n D M : Nat) :=
    0<M ∧ ∃ enc dec, (∀ i, i<t → Filled n (enc i)) ∧ DetUpper.Works t n D M enc dec

def ModLimit (n : Nat) (l : List Row) (M D : Nat) :=
    ∀ x y a b, Pick n l x a → Pick n l y b → a%M=b%M → x≤y+2*D

theorem actual (p : Pick n (rows enc t) x a) : ∃ u, (∀ i, i<t → u i≤n) ∧
    count t u=x ∧ count t (fun i => enc i (u i))=a := by
  induction t generalizing x a with
  | zero =>
    simp [rows] at p
    cases p
    exact ⟨fun _ => 0,by simp,rfl,rfl⟩
  | succ i ih =>
    simp only [rows,List.range_succ,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.map_cons] at p
    cases p with
    | @cons _ _ z u c hz q =>
      obtain ⟨w,fit,e,f⟩ := ih q
      let v := fun j => if j=i then z else w j
      have same (a : Nat → Nat → Nat) : count i (fun j => a j (v j)) =
          count i (fun j => a j (w j)) := by
        apply Nat.le_antisymm <;> apply Counting.mono <;>
          intro j hj <;> simp [v,Nat.ne_of_lt hj]
      have vi : v i=z := if_pos rfl
      refine ⟨v,?_,?_,?_⟩
      · intro j hj
        unfold v
        split
        · exact hz
        exact fit _ (by omega)
      · have ve : count i v=count i w := same (fun _ x => x)
        rw [count,ve,e,vi,Nat.add_comm]
      · rw [count,same enc,f,vi,Nat.add_comm]

theorem limits {dec} (works : DetUpper.Works t n D M enc dec) :
    ModLimit n (rows enc t) M D := by
  intro x y a b p q eq
  obtain ⟨u,fit,rfl,rfl⟩ := actual p
  obtain ⟨v,ok,rfl,rfl⟩ := actual q
  have top := (works u fit).1
  rw [eq] at top
  have := (works v ok).2
  omega

theorem wrap (all : ∀ f∈l, Filled n f) (valid : ModLimit n l M D)
    (pos : 0<M) (cap : M≤width n l) : n*(l.length/2)≤2*D := by
  let a := l.take (l.length/2)
  let b := l.drop (l.length/2)
  have cat : a++b=l := List.take_append_drop _ _
  have total := catWidth n a b
  rw [cat] at total
  let r := width n l % M
  have rem : 2*r<width n l := by
    have rm := Nat.mod_lt (width n l) pos
    have e := Nat.div_add_mod (width n l) M
    have u := Nat.mul_le_mul_left M ((Nat.le_div_iff_mul_le pos).mpr
      (show 1*M≤width n l by omega))
    unfold r
    omega
  have take (c d : List Row) (perm : l.Perm (c++d))
      (size : d.length≤l.length-l.length/2) (room : r≤width n d) :
      n*(l.length/2)≤2*D := by
    have fill (f) (hf : f∈c++d) := all f (perm.mem_iff.mpr hf)
    obtain ⟨z,hz,q⟩ := reach (l:=d) (fun f hf => fill f (by simp [hf])) room
    have w := concat (bottom (l:=c) (fun f hf => fill f (by simp [hf]))) q
    rw [Nat.zero_add,Nat.zero_add] at w
    have cost := valid _ _ _ _ (top n l) (reorder perm.symm w) (by
      unfold r
      rw [Nat.mod_mod])
    have eq := Nat.mul_le_mul_left n (show d.length+l.length/2≤l.length by omega)
    rw [Nat.mul_add] at eq
    omega
  by_cases fit : r≤width n b
  · exact take a b (by rw [cat]) (by simp [b]) fit
  · exact take b a (by rw [←cat] <;> exact List.perm_append_comm)
      (by simp only [a,List.length_take]; omega) (by omega)

theorem converse (model : Possible t n D M)
    (bias : (g-1)*t≤n*(t/2))
    (hs : 2≤s) (hg : s+1≤g) (rect : n+1=g*s)
    (ceil : (h-1)*(s+1)≤n ∧ n+1≤h*(s+1)) (hp : 0<h) (up : h≤g)
    (space : M+k≤s*t+1) :
    min ((g-1)*t) ((h-1)*t+s*(g-h)*k)≤2*D := by
  obtain ⟨pos,e,d,fill,w⟩ := model
  have ok := limits w
  have size : (rows e t).length=t := by simp [rows]
  have all (f) (hf : f∈rows e t) : Filled n f := by
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hf
    exact fill i (by simpa using mem)
  by_cases cap : M≤width n (rows e t)
  · have loss := wrap all ok pos cap
    rw [size] at loss
    omega
  exact priced (fun x y a p q => ok x y a a p q rfl) rect hs hp up ceil.2 rfl
    (prices hs hg rect ceil hp up rfl) size all (by omega)
#print axioms wrap
#print axioms converse
end IntervalRows
