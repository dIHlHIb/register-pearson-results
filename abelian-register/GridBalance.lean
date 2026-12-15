import GridRedeem
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a : Row G} {l b g : List (Row G)}

variable {D : Nat}

private theorem arithmetic {t c z w q x D : Nat} (many : 96≤t) (cap : q≤7*c)
    (plateau : 2*D≤31*t) (slope : 2*D+24*w<220*t ∨ 2*D+24*w=220*t ∧ 2*D+3≤31*t ∨ 2*D=31*t)
    (margin : 2*D=31*t → 8*w+8≤63*t ∨ (8*w≤63*t ∧ 112≤t ∧ t+16≤8*c))
    (fee : 55*t+2*z+14*c≤2*D+3*w+3*c+2*q)
    (over : x+8*t+q≤t+7*c+w+z+6+(if 2*D=31*t then 1 else 0)) :
    49≤q ∧ x≤q ∧ (55*t+2*z+14*c≤2*D+3*w+2*c+2*q → x+42≤q) := by
  have room : 8*c≥t+7 := by
    by_cases eq : 2*D=31*t
    · have := margin eq; omega
    by_cases a : 2*D+4≤31*t
    · omega
    have : 8*t≤w+c-1 := by omega
    omega
  split at over
  · rename_i h
    rcases margin h with w1|⟨w1,m,c1⟩
    · refine ⟨by omega,by omega,?_⟩
      intro spare; omega
    refine ⟨by omega,by omega,?_⟩
    intro spare
    omega
  refine ⟨by omega,by omega,?_⟩
  intro spare
  omega


private theorem pinned (b : List (Row G)) (r : total RowN.r b≤31*b.length)
    (gain : total bonus b≤total waste b) : ∀ a∈b, a.r=31 := by
  have aux (l : List (Row G)) :
      31*l.length+2*total waste l≤total RowN.r l+total bonus l := by
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      change 31*(l.length+1)+2*(waste a+total waste l)≤
        a.r+total RowN.r l+(bonus a+total bonus l)
      rw [waste,bonus]
      split <;> omega
  have := aux b
  have lower (a) (m : a∈b) : 31≤a.r := by
    obtain ⟨l,p⟩ := expose m
    have z := totalPerm bonus p
    change total bonus b=bonus a+total bonus l at z
    rw [bonus] at z
    omega
  exact fun a m => Nat.le_antisymm ((totalEq lower).2 r a m) (lower a m)

private theorem certify {J : Nat} (inj : Long d)
    (ok : Valid (b++g) D) (root : bases (b++g)=0)
    (price : 2*D=31*(b++g).length)
    (rows : ∀ a∈b++g, a.r=31)
    (coins : ∀ a∈g, Coin d a)
    (caps : ∀ a∈b, Fits d a J)
    (room : b.length+J≤7*g.length+1) :
    ∀ a∈b++g, Phase 255 31 d a.f := by
  have full (a) (m : a∈g) : Full 7 31 a d := by
    have f := coins a m
    have r := rows a (List.mem_append_right _ m)
    exact ⟨r,by rw [f.1.2.1,r],f.1,f.2.1⟩
  have short (i j) (lt : i<j) (le : j≤14) := inj i j lt (by omega)
  have two : d+d≠0 := by
    simpa only [mul,rightZero] using Ne.symm (inj 0 2 (by decide) (by decide))
  intro a mem
  rcases List.mem_append.mp mem with m|m
  · obtain ⟨l,p⟩ := expose m
    have len := p.length_eq
    rw [List.length_cons] at len
    have perm := p.append_right g
    have get (u) (h : u∈l) : u∈b := p.mem_iff.mpr (by simp [h])
    apply shape (Nat.le_of_eq (rows _ mem)) _ (caps a m) two
    intro x y k hx hy hk eq
    obtain ⟨j,u,v,t,top,c⟩ := prepaid (k-2) (by omega : k-2≤J) false
      (fun a h _ => by rw [rows a (List.mem_append_left _ (get a h))]; decide)
      (fun a h => caps a (get a h))
    simp only [offsets,Bool.false_eq_true,if_false,rightZero] at t
    rw [normal] at c
    have h := fullPathFromZero (by decide) (by decide) short full (k+j) (by omega)
    have lead := Raw.cons (a:=a) hx hy eq t
    rw [←mul_add] at lead
    have combined := rawAppend lead h
    rw [add_comm,opposite] at combined
    have := rawCost (valid_perm perm ok) (by rwa [←basesPerm perm]) combined
    rw [List.length_append] at price
    omega
  exact ⟨0,by decide,fun x hx => by simpa using fullTable (by decide) (by decide) short (full a m) x hx⟩

private theorem capCost (d : G) (b : List (Row G)) :
    8*b.length+total waste b≤total (width d) b+total (burden d) b := by
  induction b with
  | nil => simp [total]
  | cons a b ih =>
    change 8*(b.length+1)+(waste a+total waste b)≤
      width d a+total (width d) b+(burden d a+total (burden d) b)
    rw [burden]
    omega

theorem funded (inj : Long d) (bd : ∀ a∈b++g, Bounded d a) (rich : ∀ a∈g, Rich d a)
    (size : 96≤(b++g).length) (ok : Valid (b++g) D)
    (root : bases (b++g)=0) (radius : total RowN.r (b++g)≤2*D)
    (plateau : 2*D≤31*(b++g).length) (slope : 2*D+24*total (width d) (b++g)<220*(b++g).length ∨
      2*D+24*total (width d) (b++g)=220*(b++g).length ∧ 2*D+3≤31*(b++g).length ∨ 2*D=31*(b++g).length)
    (margin : 2*D=31*(b++g).length → 8*total (width d) (b++g)+8≤63*(b++g).length ∨
      (8*total (width d) (b++g)≤63*(b++g).length ∧ 112≤(b++g).length ∧
        (b++g).length+16≤8*g.length))
    (fee : 55*(b++g).length+2*total (burden d) b+14*g.length≤
      2*D+3*total (width d) (b++g)+3*g.length+2*total (width d) g)
    (extra : (∀ a∈g, a.r≠31 ∧ width d a=7) →
      55*(b++g).length+2*total (burden d) b+14*g.length≤
      2*D+3*total (width d) (b++g)+2*g.length+2*total (width d) g) :
    2*D=31*(b++g).length ∧ ∀ a∈b++g, Phase 255 31 d a.f := by
  have coins (a) (m : a∈g) : Coin d a ∧ width d a=q a := by
    have h := rich a m
    obtain ⟨eq,reg,straight,_⟩ := decoded inj (bd a (List.mem_append_right _ m)) h.2.1
    have lo := h.2.2
    have up : width d a≤7 := h.1
    exact ⟨⟨reg,straight,by omega,by omega⟩,eq⟩
  have cg (a) (m : a∈g) := (coins a m).1
  have equal : total (width d) g=total q g := by
    unfold total
    rw [List.map_congr_left (fun a m => (coins a m).2)]
  have qcap := coinSize cg
  have cost : 31*g.length≤total RowN.r g := by
    have := richSum (fun a h => bd a (List.mem_append_right _ h)) rich
    omega
  have rb := radius
  rw [addTotal] at rb
  have len : (b++g).length=b.length+g.length := List.length_append
  have gain := budget b (by omega)
  let J := total (width d) b+total (burden d) b+8-(8*b.length+total waste b)
  have control := capCost d b
  have big : 2≤J := by unfold J; omega
  have caps (a) (m : a∈b) : Fits d a J := by
    obtain ⟨l,p⟩ := expose m
    have bound : width d a≤J := by
      have t := capCost d l
      unfold J
      rw [totalPerm (width d) p,totalPerm (burden d) p,totalPerm waste p,p.length_eq]
      change width d a≤width d a+total (width d) l+(burden d a+total (burden d) l)+8-
        (8*(l.length+1)+(waste a+total waste l))
      rw [burden]
      omega
    intro x hx
    obtain ⟨i,le,e⟩ := (bd a (List.mem_append_left _ m)).2 _ hx
    exact ⟨i,by omega,e⟩
  let e := if 2*D=31*(b++g).length then 1 else 0
  let limit := b.length+total waste b+J+e-2
  have over : limit+8*(b++g).length+total (width d) g≤
      (b++g).length+7*g.length+total (width d) (b++g)+total (burden d) b+6+e := by
    rw [addTotal]
    unfold limit J
    omega
  obtain ⟨mass,room,bonusRoom⟩ := arithmetic size (by omega : total (width d) g≤7*g.length)
    plateau slope margin fee over
  rw [equal] at mass room
  obtain ⟨j,u,v,path,hi,price⟩ := draw (total waste b+e) big caps
  have stop : j≤limit := by unfold limit; omega
  obtain ⟨x,y,t,pay⟩ := redeem cg inj j (by omega) mass (by
    intro all
    have := bonusRoom (extra fun a m => ⟨(all a m).1,((coins a m).2.trans (all a m).2)⟩)
    omega)
  have combined := rawAppend path t
  rw [add_comm,opposite] at combined
  have := rawCost ok root combined
  have eq : 2*D=31*(b++g).length := by omega
  have one : e=1 := if_pos eq
  have allB := pinned b (by omega) (by omega)
  have low (a) (m : a∈b++g) : 31≤a.r := by
    rcases List.mem_append.mp m with h|h
    · exact Nat.le_of_eq (allB a h).symm
    have := (neutral (cg a h)).2.1
    have := (cg a h).2.2
    omega
  have rows (a) (m : a∈b++g) := Nat.le_antisymm ((totalEq low).2 (by omega) a m) (low a m)
  exact ⟨eq,certify inj ok root eq rows cg caps (by unfold limit at room; omega)⟩

#print axioms funded
end Slope.Grid
