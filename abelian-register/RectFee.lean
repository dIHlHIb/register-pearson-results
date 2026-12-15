import RectDraw
namespace Slope.Rectangle
open UniqueSum UniqueSum.Group Reserve Grid
open RegisterLower (rightZero cancel)
variable {N s t D M : Nat} {G : Type} [Group G] {d : G}
    {a : RowN N G} {l c f h g b e : List (RowN N G)}

theorem wide (rect : N+1=s*(s+1)) (large : 4≤s) : 3*s≤N := by
  have h := Nat.mul_le_mul_left s large
  rw [Nat.mul_comm s 4] at h
  rw [Nat.mul_succ] at rect
  omega

theorem excess (rect : N+1=s*(s+1)) (large : 4≤s) (a : RowN N G) (o : Other d s a) :
    2*s+waste s a≤a.r+width d a ∧ waste s a≤a.r := by
  have := side rect large o.1 o.2.1 o.2.2
  have h := Nat.mul_le_mul_left s large
  rw [Nat.mul_comm s 4] at h
  rw [Nat.mul_succ] at rect
  unfold waste
  split <;> omega

theorem over (rect : N+1=s*(s+1)) (large : 4≤s) (o : ∀ a∈e, Other d s a) :
    2*s*e.length+total (waste s) e≤total RowN.r e+total (width d) e := by
  induction e with
  | nil => simp [total]
  | cons a e ih =>
    have := (excess rect large a (o a (by simp))).1
    have := ih (fun a h => o a (by simp [h]))
    change 2*s*(e.length+1)+(waste s a+total (waste s) e)≤
      a.r+total RowN.r e+(width d a+total (width d) e)
    rw [Nat.mul_succ]
    omega

theorem available (rect : N+1=s*(s+1)) (large : 4≤s) (inj : LongN N d)
    (o : ∀ a∈e, Other d s a) :
    let z := total RowN.r e+total (width d) e-2*s*e.length
    ∃ J, s≤J ∧ J+total (waste s) e≤(if z=0 then s+1 else 2*s+z) ∧
      (∀ a∈e, Can d s J a) ∧ (0<total (waste s) e → ∀ a∈e, Fits d a J) := by
  intro z
  have bill := over rect large o
  have localPrice (a) (m : a∈e) :
      a.r+width d a+total (waste s) e≤2*s+z+waste s a := by
    obtain ⟨t,p⟩ := expose m
    have rest := over rect large (e:=t) (fun a h => o a (p.mem_iff.mpr (by simp [h])))
    unfold z
    rw [totalPerm (waste s) p,totalPerm RowN.r p,totalPerm (width d) p,p.length_eq,
      List.length_cons,Nat.mul_succ]
    change a.r+width d a+(waste s a+total (waste s) t)≤
      2*s+((a.r+total RowN.r t+(width d a+total (width d) t))-(2*s*t.length+2*s))+waste s a
    omega
  have minZ : total (waste s) e≤z := by unfold z; omega
  by_cases eq : z=0
  · rw [if_pos eq]
    refine ⟨s+1,by omega,by omega,?_,by omega⟩
    intro a m
    have bd := (o a m).1
    by_cases small : width d a≤s+1
    · left
      intro x hx
      obtain ⟨i,l,h⟩ := bd.2 x hx
      exact ⟨i,by omega,h⟩
    have := localPrice a m
    have gap := excess rect large a (o a m)
    have wz : waste s a=0 := by
      have ww := wide rect large
      have h := Nat.mul_le_mul_left s large
      rw [Nat.mul_comm s 4] at h
      rw [Nat.mul_succ] at rect
      unfold waste at this ⊢
      split at this <;> split <;> omega
    have bound := basicLevels a
    have := tariff rect large a.r _ (Nat.le_refl _)
    have := bd.1
    have ex : Exact d a := ⟨by omega,by omega⟩
    obtain ⟨_,reg,f,_⟩ := decoded inj bd ex
    obtain ⟨x,y,⟨hx,hy,mv⟩,yr⟩ := f.2.1
    rw [reg.1,zero_add] at mv
    exact Or.inr ⟨wz,x,y,hx,hy,yr,mv⟩
  rw [if_neg eq]
  let J := 2*s+z-total (waste s) e
  have caps (a) (m : a∈e) : Fits d a J := by
    intro x hx
    obtain ⟨i,hi,h⟩ := (o a m).1.2 x hx
    have := localPrice a m
    have := (excess rect large a (o a m)).2
    exact ⟨i,by unfold J; omega,h⟩
  exact ⟨J,by unfold J; omega,by unfold J; omega,fun a m => Or.inl (caps a m),fun _ => caps⟩

theorem cash {z j u : Nat} (large : 4≤s) (short : 2*D<s*t)
    (price : 2*s*t+z≤2*D+u+c.length)
    (decline : N*t>2*D+s*u) (rect : N+1=s*(s+1))
    (cap : j+2≤t-c.length+(if z=0 then s+1 else 2*s+z))
    (fit : c.length≤t) :
    j≤(s-1)*c.length := by
  have same := congrArg (fun x => x*t) rect
  dsimp only at same
  rw [Nat.succ_mul,Nat.mul_succ,Nat.add_mul,Nat.mul_assoc] at same
  rw [Nat.mul_assoc] at price
  let a := s*t-2*D
  have az : 1≤a := by unfold a; omega
  have bound : s*t+z+a≤u+c.length := by unfold a; omega
  have h := Nat.mul_le_mul_left s bound
  simp only [Nat.mul_add] at h
  have atot : a+2*D=s*t := by unfold a; omega
  rw [Nat.sub_mul,Nat.one_mul]
  have h1 := Nat.mul_le_mul_left s az
  rw [Nat.mul_one] at h1
  have h2 := Nat.mul_le_mul_right (a-1) large
  rw [Nat.mul_sub s,Nat.mul_one] at h2
  split at cap
  · omega
  rename_i nz
  have h3 := Nat.mul_le_mul_right (z-1) large
  rw [Nat.mul_sub s,Nat.mul_one] at h3
  have h4 := Nat.mul_le_mul_left s (by omega : 1≤z)
  rw [Nat.mul_one] at h4
  omega

#print axioms available
#print axioms cash
end Slope.Rectangle
