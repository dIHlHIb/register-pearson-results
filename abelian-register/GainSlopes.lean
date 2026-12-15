import GainPeak
namespace RegisterLimit
variable {N E h k n x y : Nat} {l r : List (Nat → Int)} {q : Nat → Int}
variable {z v w t b a c A D : Int}

theorem cheapGain (r : Band N q D A w) (ha : 0≤A) (e : A≤D) :
    price N 1 (cap N q)*D≤w := by
  have b := ends r ha
  have a := r 0 0 (by omega) (by omega)
  have := Int.mul_le_mul_of_nonneg_left e (show 0≤cap N q by unfold cap;omega)
  simp only [price,Int.natCast_one,Int.mul_one]
  by_cases u : (N:Int)-cap N q≤0
  · rw [Int.max_eq_left (by omega),show (1:Int)-1=0 by omega,Int.zero_mul];omega
  rw [Int.max_eq_right (by omega),Int.sub_mul];omega

theorem dearGain (r : Band N q D A w) (hd : 0<D) (e : (N:Int)*D+D≤A) :
    price N (N+1) (cap N q)*D≤w := by
  have b := Int.mul_nonneg (show 0≤cap N q by unfold cap;omega) (show 0≤((N+1:Nat):Int) by omega)
  rw [show price N (N+1) (cap N q)=(N:Int) by unfold price;omega]
  have a := Int.mul_nonneg (show 0≤(N:Int) by omega) (Int.le_of_lt hd)
  by_cases j : q 0<q N
  · obtain ⟨i,hi,h⟩ := rise j
    have z := r i (i+1) (by omega) (by omega)
    have c := Int.mul_le_mul_of_nonneg_right (show q i+1≤q (i+1) by omega)
        (show 0≤A by omega)
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul] at z c
    omega
  have z := ends r (by omega : 0≤A)
  rw [show cap N q=0 by unfold cap;omega,Int.zero_mul] at z
  omega

theorem findSlopes (N : Nat) (hd : 0<D) (ha : 0≤A) :
    ∃ h k : Nat, 1≤h ∧ h≤N+1 ∧ 1≤k ∧ k≤N+1 ∧
    ∃ c : Int, 0≤c ∧ c≤D ∧ ∀ q w, Band N q D A w →
      price N h (cap N q)*(D-c)+price N k (cap N q)*c ≤ w := by
  by_cases j : A≤D
  · refine ⟨1,1,by omega,by omega,by omega,by omega,0,by omega,by omega,?_⟩
    intro q w r
    simpa using cheapGain r ha j
  by_cases p : (N:Int)*D+D≤A
  · refine ⟨N+1,N+1,by omega,by omega,by omega,by omega,0,by omega,by omega,?_⟩
    intro q w r
    simpa using dearGain r hd p
  obtain ⟨h,t,mn⟩ := RegisterLower.least (fun i => A≤(i:Int)*D+D) N (by omega)
  have hn := mn N (by omega)
  have hp : 1≤h := by
    by_cases g : h=0
    · rw [g,Int.natCast_zero,Int.zero_mul] at t;omega
    omega
  have lo : (h:Int)*D≤A := by
    by_cases g : A≤(h:Int)*D
    · have s := mn (h-1) (by rw [show ((h-1:Nat):Int)=(h:Int)-1 by omega,Int.sub_mul,Int.one_mul];omega)
      omega
    omega
  let k := N/h
  have pos : 1≤k := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.one_mul];omega)
  have hit : k*h≤N := Nat.div_mul_le_self _ _
  have over : N<(k+1)*h := by
    by_cases g : (k+1)*h≤N
    · have z : k+1≤k := (Nat.le_div_iff_mul_le hp).mpr g;omega
    omega
  have c := Int.mul_nonneg (show 0≤(k:Int) by omega) (show 0≤A-(h:Int)*D by omega)
  exact ⟨h,h+1,hp,by omega,by omega,by omega,min D ((k:Int)*(A-(h:Int)*D)),
    by omega,by omega,fun _ _ r => integerBlend r hd lo t pos hit over⟩

#print axioms findSlopes
def cost (N h : Nat) (s : List Int) := (s.map (price N h)).sum
def caps (N : Nat) (l : List (Nat → Int)) := l.map (cap N)

theorem blendSum (p : Peak N l D A z v)
    (f : ∀ q w, Band N q D A w →
      price N h (cap N q)*(D-c)+price N k (cap N q)*c ≤ w) :
    cost N h (caps N l)*(D-c)+cost N k (caps N l)*c ≤ v*D-z*A := by
  induction l generalizing z v with
  | nil => cases p.1; simp [cost,caps]
  | cons q l ih =>
    obtain ⟨x,y,t,w,_,_,s,r,rfl,rfl⟩ := tailPeak p
    have a := f _ _ r
    have b := ih s
    unfold cost caps at *
    simp only [List.map_cons,List.sum_cons,Int.add_mul]
    omega

theorem slopeBound (p : Peak N l D A z v) (hd : 0<D) (ha : 0≤A) :
    ∃ h, 1≤h ∧ h≤N+1 ∧ cost N h (caps N l)*D ≤ v*D-z*A := by
  obtain ⟨h,k,hp,hn,kp,kn,c,lo,hi,f⟩ := findSlopes N hd ha
  have a := blendSum p f
  by_cases g : cost N h (caps N l)≤cost N k (caps N l)
  · have := Int.mul_le_mul_of_nonneg_right g lo
    rw [Int.mul_sub] at a
    exact ⟨h,hp,hn,by omega⟩
  have d := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt (Int.lt_of_not_ge g))
    (show 0≤D-c by omega)
  rw [Int.mul_sub,Int.mul_sub] at d
  rw [Int.mul_sub] at a
  exact ⟨k,kp,kn,by omega⟩

theorem zeroChoice (e : Limited N l b) (hi : 0≤direction N l) :
    ∃ h i j, 1≤h ∧ h≤N+1 ∧ Pick N l i j ∧ 0≤i ∧ i≤2*b ∧ cost N h (caps N l)≤j := by
  let M := 2*b*l.length
  let D := M+M+1
  have a := Int.mul_nonneg (show 0≤2*b by have := e.1;omega) (show 0≤(l.length:Int) by omega)
  have hd : 0<D := by unfold D M;omega
  obtain ⟨A,z,v,t,w,ha,p,hz,r,ht,u⟩ := peakSplit e hd hi
  obtain ⟨i,j,best,s,il,iu⟩ := r.cross p.1 e hz ht
  obtain ⟨h,hp,hn,bound⟩ := slopeBound p hd ha
  have d := p.2 _ _ s
  simp only [Int.sub_mul,Int.add_mul] at d
  have c := Int.mul_nonneg il ha
  have z' := (p.1.horiz e).1
  have t' := (r.horiz e).2
  have m : t-z<D := by unfold D M;omega
  refine ⟨_,_,_,hp,hn,best,il,by omega,?_⟩
  by_cases g : j<cost N h (caps N l)
  · have o := Int.mul_le_mul_of_nonneg_right (show j+1≤cost N h (caps N l) by omega)
      (Int.le_of_lt hd)
    rw [Int.add_mul, Int.one_mul] at o; omega
  omega
#print axioms zeroChoice
end RegisterLimit
