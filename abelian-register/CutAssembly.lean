import CutAxis
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

theorem unavoidable (h : Sharp M s) (size : M=4*(s.length:Int))
    (big : 512≤s.length) (v : Large s (s.length-87) (fun f => Aligned52 f.m)) : Required s := by
  let n := (s.length-107)/2
  obtain ⟨t,u,e,a,l⟩ := collect (n:=6) (v.reduce (by omega) (fun _ q => q))
  have L := e.length_eq
  rw [List.length_append] at L
  obtain ⟨w,r,q,g,d⟩ := surplus (n:=n) (v.after e (by unfold n;omega))
  have P : ((w++t)++r).Perm s := by
    exact ((show ((w++t)++r).Perm (r++(w++t)) from List.perm_append_comm).trans (by
      rw [←List.append_assoc];exact ((show (r++w).Perm (w++r) from List.perm_append_comm).trans q).append_right t |>.trans
        List.perm_append_comm |>.trans e))
  have K := q.length_eq
  rw [List.length_append] at K
  obtain ⟨b,p⟩ := g.broad a l
  have W : Sharp M (((w++t).map (shear b))++(r.map (shear b))) := by
    rw [←List.map_append];exact Sharp.twist (h.perm P) (by omega) b
  have m := p.setup W (by rw [List.length_map,List.length_map,List.length_append];omega)
    (by rw [List.length_map];unfold n at d;omega)
  have y := (Linear.grades (linear m)).required
  have z : Required r :=
    (y.back (fun _ => traceFold)).back (by
      intro f i j _ _ c d
      simp [shear,c,d])
  have U {f : Row} (h : Aligned52 f.m) : Need f 2 := by
    obtain ⟨c,p,k⟩ := h
    apply Regular.need
    refine ⟨c,by omega,?_⟩
    intro i l
    rw [k _ l,k 0 (by decide)];omega
  have H : ∀ f∈w,Need f 2 := by
    clear P p W d q K
    induction g with
    | nil => simp
    | cons j _ ih =>
      intro f m
      simp only [List.mem_cons] at m
      rcases m with rfl|rfl|e
      · exact U j.1
      · exact U j.2.1
      exact ih _ e
  obtain ⟨g,f,o,x⟩ := z
  apply Required.perm _ P
  refine ⟨?_,f,List.mem_append.mpr (.inr o),x⟩
  intro f h
  rcases List.mem_append.mp h with l|m
  · exact (List.mem_append.mp l).elim (H f) (a.high f)
  exact g f m

theorem sharpWindow {dec : Decoder} (h : Window M s dec n) (u : n+2≤51*s.length) :
    Sharp M s := by
  rintro x d ⟨X,Y,Z,W,B,C,p,q,rfl,rfl,b⟩ l
  have t : B=C := by revert b;cases B <;> cases C <;> decide
  have a := h _ _ _ p
  have v := h _ _ _ q
  rw [t,congrDiff.mpr l] at a
  omega

theorem fromGrid (h : TightFit Q s) (big : 128≤Q)
    (fit : Sharp (16*(Q:Int)) s) (p : r%2=1) (e : 16*(Q:Int) ∣ w+w)
    (a : Large s (4*Q-87) (fun f => Aligned52 (projected Q r w f))) :
    Required s := by
  have l : s.length=4*Q := h.size
  obtain ⟨v,k⟩ := unitWide p h
  have z : Sharp (16*(Q:Int)) (s.map (project Q r w)) := fit.projected e ⟨_,by rw [Int.mul_comm];exact k⟩
  apply Required.back (F:=project Q r w)
  · apply unavoidable (M:=16*(Q:Int)) z (by rw [List.length_map];omega)
      (by rw [List.length_map];omega)
    rw [List.length_map,l]
    exact a.map _ (fun _ v => v)
  intro f i j _ _ c d
  simp [project,projected,c,d]

#print axioms fromGrid
end RegisterLimit.Readout.Cut
