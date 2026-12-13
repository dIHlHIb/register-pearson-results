import ReserveLocal

namespace Slope.Reserve
open UniqueSum UniqueSum.Group
variable {G : Type} [Group G] {d : G} {b g l : List (Row G)} {J D : Nat}

private theorem totalEq (lower : ∀ a∈l, 31≤a.r) :
    31*l.length≤total RowN.r l ∧
      (total RowN.r l≤31*l.length → ∀ a∈l, a.r≤31) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    obtain ⟨lo,hi⟩ := ih (fun u hu => lower u (by simp [hu]))
    have := lower a (by simp)
    change 31*(l.length+1)≤a.r+total RowN.r l ∧
      (a.r+total RowN.r l≤31*(l.length+1) → _)
    refine ⟨by omega,?_⟩
    intro pay u hu
    rcases List.mem_cons.mp hu with rfl | rest
    · omega
    exact hi (by omega) u rest

theorem seven (all : ∀ a∈l, Phase 255 31 d a.f ∧ a.r≤31) :
    Span l d (7*l.length) := by
  induction l with
  | nil =>
    intro j top
    have e : j=0 := by simpa using top
    subst j
    exact ⟨0,Trail.nil,by omega⟩
  | cons a l ih =>
    intro j top
    obtain ⟨ph,lo⟩ := all a (by simp)
    have zero := (flat ph).2 lo
    obtain ⟨h,hs,form⟩ := ph
    let k := min 7 j
    rw [List.length_cons] at top
    have rest : j-k≤7*l.length := by unfold k; omega
    obtain ⟨n,t,nonzero⟩ := ih (fun u hu => all u (by simp [hu])) _ rest
    by_cases z : j=0
    · subst j; exact ⟨n,Trail.skip t,by omega⟩
    have fit : 32*k≤255 := by unfold k; omega
    have near : 0+a.r<32*k := by unfold k; omega
    have step : a.f (32*k)=mul d k+a.f 0 := by
      rw [form _ fit,show (32*k+h)/(31+1)=k by omega]
    have elem : B a (mul d k) :=
      Or.inr ⟨32*k,0,⟨fit,by decide,by rw [zero,zero_add,step]⟩,near⟩
    have ne : mul d k≠0 := by
      intro e
      rw [e,zero_add] at step
      exact a.sep _ 0 fit near step
    have p := Trail.take elem ne t
    rw [←mul_add,Nat.add_sub_of_le (Nat.min_le_right 7 j)] at p
    exact ⟨n+1,p,by omega⟩

theorem aligned (safe : Safe (b++g)) (valid : Valid (b++g) D)
    (zero : bases (b++g)=0) (coins : ∀ a∈g, Coin d a)
    (room : Ready g (b.length+J))
    (cost : 2*D≤31*(b++g).length)
    (totalCost : total RowN.r (b++g)≤2*D)
    (strict : 2*D+2*(Group.elems (G:=G)).length<45*(b++g).length+183)
    (caps : ∀ a∈b, ∀ x, B a x → ∃ i, i≤J ∧ x=mul d i) :
    31*(b++g).length=2*D ∧ ∀ a∈b++g, Phase 255 31 d a.f ∧ a.r≤31 := by
  have := room.2.1
  have span := (straightSpan (d:=d) (fun u hu => (coins u hu).2.1)).1
  have inj (i j : Nat) (lt : i<j) (le : j≤14) : mul d i≠mul d j :=
    injSpan (safe_tail safe) span i j lt (by omega)
  have two : d+d≠0 := by
    have ne := inj 0 2 (by decide) (by decide)
    simpa only [mul,RegisterLower.rightZero] using Ne.symm ne
  have small (a) (ha : a∈b) : a.r≤223 := by
    apply Nat.le_of_not_gt
    intro high
    obtain ⟨j,u,v,h,cap,amount⟩ := bad true (by simp) caps
    have bz := zero
    rw [baseNeutral coins] at bz
    simp only [offsets,if_true,bz,RegisterLower.rightZero] at h
    have charge := extreme b
    rw [if_pos (show ∃ a∈b, 224≤a.r from ⟨a,ha,high⟩)] at charge
    obtain ⟨x,y,gp,price⟩ := flex coins inj room j (by omega)
    have combined := rawAppend h gp
    rw [add_comm,opposite] at combined
    have loss := rawCost valid zero combined
    have used := Nat.le_trans (baseGrow safe) (bound _)
    rw [addTotal] at used
    rw [List.length_append] at strict
    omega
  have force (a) (ha : a∈b++g) (low : a.r≤31) : Phase 255 31 d a.f := by
    rcases List.mem_append.mp ha with hb|hg
    · obtain ⟨t,p⟩ := expose hb
      have perm := p.append_right g
      have ht (u) (hu : u∈t) : u∈b := p.mem_iff.mpr (by simp [hu])
      have test := localTest (a:=a) (b:=t) (g:=g) (J:=J) (safe_perm perm safe)
        (valid_perm perm valid) (by rw [←basesPerm perm,zero]) coins
        (by rwa [←p.length_eq]) (by rwa [←perm.length_eq])
        (fun u h => small u (ht u h)) (fun u h => caps u (ht u h))
      exact shape low test (caps a hb) two
    have c := coins a hg
    have := (neutral c).2.1
    have := c.2.2
    have full : Full 7 31 a d := ⟨by omega,by omega,c.1,c.2.1⟩
    exact ⟨0,Nat.zero_le _,fun x hx => by
      simpa using fullTable (by decide) (by decide) inj full x hx⟩
  have lower (a) (ha : a∈b++g) : 31≤a.r := by
    by_cases low : a.r≤31
    · exact (flat (force a ha low)).1
    omega
  obtain ⟨lo,up⟩ := totalEq lower
  have all := up (by omega)
  exact ⟨by omega,fun a ha => ⟨force a ha (all a ha),all a ha⟩⟩

#print axioms seven
#print axioms aligned
end Slope.Reserve
