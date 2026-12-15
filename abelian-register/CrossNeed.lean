import CrossLow
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a c : Row G} {l b g r t s : List (Row G)}
  {i j k n m u v x y p w D : Nat}
variable {f : Nat → Nat}

open Counting RegisterLower
variable {e : Code G}

def CrossCode (k : Nat) (e : Code G) :=
  PhaseCode (8*k) 255 7 31 e ∨
    ∃ (d : G) (ρ : Nat) (c : Nat → Nat), Generates d ∧ 28≤ρ ∧ ρ≤30 ∧
      count (8*k) c=63*k ∧ ∀ i, i<8*k → CrossRow d ρ (e i) (c i)

theorem crossNecessary {dec : G → Nat} (w : Register.Works (8*k) 255 D e dec)
    (many : 14≤k) (size : (Group.elems (G:=G)).length=63*k+1)
    (bill : 2*D=248*k) : CrossCode k e := by
  obtain ⟨l,len,safe,valid,root,rad,labels⟩ := labeledWitness w
  obtain ⟨d,n,ws,lower,upper,span⟩ := lift safe (by omega)
  have := other l
  have inj : Long d := fun i j ij hj => injSpan safe span i j ij (by omega)
  obtain ⟨cap,bd⟩ := widths ws
  have gen : Generates d := spanCyclic safe span (by omega)
  rcases crossSplit inj bd gen k many len valid root rad (by omega) (by omega) (by omega)
    with form|⟨u,g,b,p,low,high,rest,order⟩
  · left
    have phases (i : Nat) (hi : i<8*k) : Phase 255 31 d (e i) := by
      have mem : e i∈l.map RowN.f := by
        rw [labels]
        exact List.mem_map.mpr ⟨i,List.mem_reverse.mpr (List.mem_range.mpr hi),rfl⟩
      obtain ⟨a,ha,hf⟩ := List.mem_map.mp mem
      rw [←hf]
      exact form a ha
    have get (i : Nat) : ∃ h : Nat, h≤31 ∧
        (i<8*k → ∀ x, x≤255 → e i x=mul d ((x+h)/32)+e i 0) := by
      by_cases hi : i<8*k
      · obtain ⟨h,small,form⟩ := phases i hi
        exact ⟨h,small,fun _ => form⟩
      exact ⟨0,Nat.zero_le _,fun lt => False.elim (hi lt)⟩
    let h := fun i => Classical.choose (get i)
    have small : ∀ i, i<8*k → h i≤31 := fun i _ => (Classical.choose_spec (get i)).1
    have form : ∀ i, i<8*k → ∀ x, x≤255 → e i x=mul d ((x+h i)/32)+e i 0 :=
      fun i => (Classical.choose_spec (get i)).2
    exact ⟨d,h,gen,small,form,phaseCapacity w (by decide : 2≤7) (by decide)
      (by omega) small form⟩
  right
  have all (a) (m : a∈(u++g)++b) := bd a (p.mem_iff.mpr m)
  obtain ⟨rfl,ml,mg,widths,path⟩ := sizesAtCross inj all low high rest order (valid_perm p valid)
    (by rw [←p.length_eq]; exact len) bill (by rw [←totalPerm (width d) p]; omega)
  rw [List.append_nil] at p all
  have ch : Crossing d u g k D := ⟨inj,all,low,high,ml,mg,widths,valid_perm p valid,bill,path⟩
  obtain ⟨ρ,lo,hi,same⟩ := ch.same many
  have cost (a) (m : a∈u) := (ch.limit lo hi same m).control lo hi
  have sub (a) (m : a∈u) := all a (List.mem_append_left _ m)
  obtain ⟨j,le,eq,vanish⟩ := reset (l:=u) (g:=g) (d:=d)
    (fun a m => shortBase (sub a m) (low a m) (cost a m))
    (fun a m => (decoded inj (all a (List.mem_append_right _ m)) (high a m).2).2.1.1)
  rw [←basesPerm p,root] at eq
  have zero : j=0 := by
    apply Nat.eq_zero_of_not_pos
    intro large
    apply generatesDistinct gen 0 j large (by omega)
    have h := opposite d j
    rw [←eq,rightZero] at h
    exact h.symm
  have left (a) (m : a∈u) := (ch.limit lo hi same m).low lo hi inj (sub a m) (low a m) (vanish zero a m)
  have right (a) (m : a∈g) := ch.high same m
  refine ⟨d,ρ,fun i => slots d (e i),gen,lo,hi,?_,?_⟩
  · have vals : ((l.map RowN.f).map (slots d)).sum=(((u++g).map RowN.f).map (slots d)).sum := by
      rw [List.map_map,List.map_map]
      exact totalPerm (slots d ∘ RowN.f) p
    rw [labels,List.map_append,List.map_append,sumCat,tally (l:=u) (c:=7)
      (fun a m => crossSlots lo hi inj (left a m)),tally (l:=g) (c:=8) (fun a m => crossSlots lo hi inj (right a m)),
      List.map_map,indexed] at vals
    change count (8*k) (slots d ∘ e)=63*k
    omega
  intro i fit
  have mem : e i∈l.map RowN.f := by
    rw [labels]
    exact List.mem_map.mpr ⟨i,List.mem_reverse.mpr (List.mem_range.mpr fit),rfl⟩
  obtain ⟨a,m,f⟩ := List.mem_map.mp mem
  change CrossRow d ρ (e i) (slots d (e i))
  rw [←f]
  rcases List.mem_append.mp (p.mem_iff.mp m) with m|m
  · have w := left a m
    rwa [crossSlots lo hi inj w]
  have w := right a m
  rwa [crossSlots lo hi inj w]

#print axioms crossNecessary

end Slope.Grid
