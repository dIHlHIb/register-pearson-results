import TinyGroup
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

theorem shortJoin (h : Sharp 1024 s) (big : s.length=256)
    (v : Large s 190 Sized) (o : missing Still s≤74) : Required s := by
  have q (t : List Row) : missing GoodTag t≤missing Sized t+missing Still t := by
    induction t with
    | nil => simp [missing]
    | cons f s ih =>
      simp only [missing]
      split <;> split <;> split <;> first | omega | (unfold GoodTag at *;simp_all)
  have y := q s
  have := v.count
  obtain ⟨t,u,e,a,l⟩ := crews (s:=s) (n:=50) (Large.obtainMany (by omega))
  have L := e.length_eq
  rw [List.length_append] at L
  obtain ⟨w,r,q,g,d⟩ := extras (n:=43) (v.after e (by omega))
  have P : ((w++t)++r).Perm s := by
    exact ((show ((w++t)++r).Perm (r++(w++t)) from List.perm_append_comm).trans (by
      rw [←List.append_assoc];exact ((show (r++w).Perm (w++r) from List.perm_append_comm).trans q).append_right t |>.trans
        List.perm_append_comm |>.trans e))
  have K := q.length_eq
  rw [List.length_append] at K
  obtain ⟨b,p⟩ := a.full
  have W : Sharp 1024 (((w++t).map (shear b))++(r.map (shear b))) := by
    rw [←List.map_append];exact Sharp.twist (h.perm P) (by omega) b
  have m := (g.full p).setup W (by rw [List.length_map,List.length_append];omega)
    (by rw [List.length_map];omega)
  have y := (Linear.grades (linear m)).required
  have z : Required r :=
    (y.back (fun _ => traceFold)).back (by
      intro f i j _ _ c d
      simp [shear,c,d])
  have H : ∀ f∈w,Need f 2 := by
    clear P p W d q K L e l m z y
    generalize 43=n at g
    induction g with
    | nil => simp
    | cons j _ ih =>
      intro f m
      simp only [List.mem_cons] at m
      rcases m with rfl|rfl|e
      · exact j.1.high
      · exact j.2.1.high
      exact ih _ e
  have A : ∀ f∈t,Need f 2 := by
    clear P p W d q K L e l m z y
    generalize 50=n at a
    induction a with
    | nil => simp
    | cons j _ ih =>
      intro f m
      simp only [List.mem_cons] at m
      rcases m with rfl|rfl|e
      · exact j.left.high
      · exact j.right.high
      exact ih _ e
  obtain ⟨g,f,o,x⟩ := z
  apply Required.perm _ P
  refine ⟨?_,f,List.mem_append.mpr (.inr o),x⟩
  intro f h
  rcases List.mem_append.mp h with l|m
  · exact (List.mem_append.mp l).elim (H f) (A f)
  exact g f m



#print axioms shortJoin
end RegisterLimit.Readout.Cut
