import PairedUniform
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat} {wide : Bool}


structure Aligned (s : List Row) (wide : Bool := false) : Prop extends Better s wide where
  law : ∀ i : Duo, Present s i → i.step%1024=8

theorem Aligned.perm (h : Aligned s wide) (e : t.Perm s) : Aligned t wide :=
  ⟨h.toBetter.reorder e, fun i u => h.law i (u.trans ⟨[],by simpa using e⟩)⟩

theorem fullTravel {p : List Duo} (h : Aligned s wide) (l : Within (pack p) s)
    (all : ∀ i∈p, FullPair i) :
    Same (pack p) (travel p) (510*(p.length:Int)) ∧
      (travel p-8*(p.length:Int))%1024=0 := by
  induction p with
  | nil => exact ⟨⟨_,_,_,_,_,.nil,.nil,rfl,by simp⟩,by simp [travel]⟩
  | cons f p ih =>
    have m : Present s f :=
      Within.trans (s:=[f.left,f.right]) (t:=pack (f::p)) ⟨pack p,List.Perm.refl _⟩ l
    have e := h.law f m
    have r : Within (pack p) s :=
      Within.trans (t:=pack (f::p)) ⟨[f.left,f.right],List.perm_append_comm⟩ l
    obtain ⟨a,c⟩ := ih r (fun i b => all i (by simp [b]))
    have q := Same.append (all f (by simp)) a
    rw [travel,List.length_cons,show 510*((p.length+1:Nat):Int)=510+510*(p.length:Int) by omega]
    exact ⟨q,by omega⟩

theorem padding (h : Aligned (s++t) wide) (l : s.length≤27) (M : Same s d a)
    (low : -255*(s.length:Int)≤a) (m : Nat) (b : 32≤m) (c : m≤95)
    (large : 4*(s.length+2*m)+12≤2^k)
    (div : ∀ x : Int, (x-8*(m:Int))%1024=0 → (2:Int)^k ∣ d+x) : False := by
  have cap := h.size
  rw [List.length_append] at cap
  have u : Within t (s++t) := ⟨s,List.perm_append_comm⟩
  obtain ⟨p,n,f,v,z⟩ := supply h.toBetter u m (by omega)
  have j := h.toBetter.reorder (t:=(s++pack p)++v)
    (by rw [List.append_assoc]; exact z.append_left _)
  obtain ⟨r,e⟩ := fullTravel (p:=p) h (Within.trans ⟨v,z⟩ u) f
  have v' := M.append r
  rw [n] at e v'
  exact v'.avoid (k:=k) j (by rw [List.length_append,packSize,n];omega)
    (.inl (by rw [List.length_append,packSize,n];exact large)) (div _ e)

/-- A comparison on at most 27 arbitrary rows can be padded in either
    direction using a disjoint set of calibrated pairs. -/
theorem padUpper (h : Aligned (s++t) wide) (l : s.length≤27) (M : Same s d a)
    (low : -255*(s.length:Int)≤a) (div : 8 ∣ d)
    (u : x≤512) (same : (d-x)%1024=0) : x≤4*(s.length:Int)+10 := by
  apply Classical.byContradiction
  intro bad
  by_cases e : x≤256
  · apply padding (k:=9) h l M low ((512-x)/8).toNat (by omega) (by omega)
    · change _≤512;omega
    intro y v
    change (512:Int) ∣ d+y;omega
  · apply padding (k:=10) h l M low ((1024-x)/8).toNat (by omega) (by omega)
    · change _≤1024;omega
    intro y v
    change (1024:Int) ∣ d+y;omega

theorem inputRange {z : Int} (X : Run s x z b) :
    0≤x ∧ x≤255*(s.length:Int) := by
  induction X with
  | nil => simp
  | cons i hi _ ih => rw [List.length_cons];omega

def center10 (v : Int) := (v+512)%1024-512

theorem localDiameter (h : Aligned (s++t) wide) (l : s.length≤27)
    (X : Run s x d b) (Y : Run s y a b) (div : 8 ∣ d-a) :
    -4*(s.length:Int)-10≤center10 (d-a) ∧ center10 (d-a)≤4*(s.length:Int)+10 := by
  have := inputRange X
  have := inputRange Y
  have p := padUpper (d:=d-a) (a:=x-y) (x:=center10 (d-a)) h l
    ⟨_,_,_,_,_,X,Y,rfl,Int.le_refl _⟩ (by omega) div
    (by unfold center10;omega) (by unfold center10;omega)
  have q := padUpper (d:=a-d) (a:=y-x) (x:=-center10 (d-a)) h l
    ⟨_,_,_,_,_,Y,X,rfl,Int.le_refl _⟩ (by omega) (by omega)
    (by unfold center10;omega) (by unfold center10;omega)
  omega

#print axioms localDiameter
end RegisterLimit.Readout
