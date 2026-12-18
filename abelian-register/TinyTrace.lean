import TinyJoin
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

def normal (g : Row) : Row := ⟨coord g,g.bit⟩

theorem restore {F : Row → Row} (a : ∀ f, Traces f (F f))
    (l : missing Still s≤74) (p : missing Still (s.map F)≤74 → Required (s.map F)) :
    Required s := by
  have r (u : List Row) : missing Still (u.map F)≤missing Still u := by
    induction u with
    | nil => simp
    | cons f t ih =>
      simp only [List.map_cons,missing]
      have k (c : Still f) : Still (F f) := a f 100 103 (by decide) (by decide) c.1 c.2
      by_cases e : Still f
      · rw [if_pos e,if_pos (k e)];omega
      rw [if_neg e];split <;> omega
  exact (p (Nat.le_trans (r s) l)).back a

theorem bright (h : Better s true) (p : Large s 190 Ordered) (l : missing Still s≤74) :
    Required s := by
  apply restore (F:=normal) (by intro f i j _ _ a b;simp [normal,coord,a,b]) l
  intro y
  apply shortJoin _ (by rw [List.length_map,h.size]) (p.map normal (fun f g => ⟨f,g,rfl⟩)) y
  have a : Gauge 1024 1 0 normal := by
    intro f
    refine ⟨rfl,?_⟩
    intro i j _ _
    simp [normal,coord,center10];omega
  obtain ⟨dec,v⟩ := h.fit
  have r : Sharp 1024 s := sharpWindow (n:=13054) (dec:=dec) v (by rw [h.size];decide)
  intro x d q w
  obtain ⟨z,g,k⟩ := a.back (by decide) q
  rw [List.length_map]
  apply r g
  rw [Int.dvd_iff_emod_eq_zero] at *
  simp at k;omega

theorem byteRowsWide (h : Better s true) (l : missing Still s≤74) : Required s := by
  obtain ⟨a,A⟩ := calibrate h
  apply restore (F:=scaleTable a) (by intro f i j _ _ v w;simp [scaleTable,v,w]) l
  intro e
  obtain ⟨t,q,H,L,u,o,w,r,b,rfl⟩ := reframe A
  have F : Framed _ true := ⟨H,q,L,u,o,w⟩
  apply restore (F:=shear b) (by intro f i j _ _ v w;simp [shear,v,w]) e
  intro j
  apply restore (F:=scaleTable r) (by intro f i j _ _ v w;simp [scaleTable,v,w]) j
  intro k
  obtain ⟨t,z,v,g⟩ := F.narrow
  have R := bright z.toBetter (z.oriented (z.four v))
  rcases g with rfl|⟨n,rfl⟩
  · exact R k
  exact restore (F:=Readout.turn n) (by intro f i j _ _ v w;simp [Readout.turn,v,w]) k R

theorem byteRows (h : Better s true) (l : missing Still s≤33) : Required s :=
  byteRowsWide h (by omega)

#print axioms byteRowsWide
#print axioms byteRows
end RegisterLimit.Readout.Cut
