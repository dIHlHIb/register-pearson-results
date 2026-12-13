import WindowGeometry
namespace Placed
open Combined
variable {m d : Nat}

def ones (A : Rows m d) := ((List.finRange m).map (fun i => cnt (A.bits i))).sum
def mass (A : Rows m d) := m*E (16*d)+4*ones A
def topWave (A : Rows m d) (k : Nat) := mix (List.finRange m) (red A k)
def bottomWave (B : Rows m d) := mix (List.finRange m) (blue B)
def whole (B : Rows m d) (hs : List Nat) :=
  plus (bottomWave B) (put (12*span m d) (pad hs))
def need (A B : Rows m d) :=
  let V := baseline (width m d)
  filler V (E (16*d)) (preEnergy V m d (ones A)) (preEnergy V m d (ones B))
def ext (f : Wave) (i : Int) := f i.toNat
def text (A : Rows m d) (i : Int) := 4*i+1+ext (topWave A 0) i
def pattern (B : Rows m d) (hs : List Nat) (i : Int) := 4*i+1+ext (whole B hs) i

theorem distinct (m : Nat) : (List.finRange m).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hlt eq
  have e := congrArg Fin.val eq
  simp [List.finRange,List.getElem_ofFn] at e
  omega

theorem onesBound (A : Rows m d) : ones A≤m*d := by
  have upper (ls : List (Fin m)) : (ls.map (fun i => cnt (A.bits i))).sum≤ls.length*d := by
    induction ls with
    | nil => simp
    | cons a ls ih =>
      have f := List.length_filter_le id (A.bits a)
      rw [A.len] at f
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,cnt]
      unfold cnt at ih
      omega
  simpa [ones] using upper (List.finRange m)

theorem totalMass (A : Rows m d) :
    ((List.finRange m).map (fun i => E (16*d)+4*cnt (A.bits i))).sum=mass A := by
  have sum (ls : List (Fin m)) :
      (ls.map (fun i => E (16*d)+4*cnt (A.bits i))).sum=
      ls.length*E (16*d)+4*(ls.map (fun i => cnt (A.bits i))).sum := by
    induction ls with
    | nil => simp
    | cons a ls ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      rw [Nat.succ_mul ls.length]
      omega
  simpa [mass,ones] using sum (List.finRange m)

theorem fillerExists (A B : Rows m d) (mp : 0<m) (dp : 0<d) :
    ∃ hs : List Nat, Packing.Greedy hs ∧ 4*Packing.budget hs=need A B ∧
      12*span m d+8*hs.sum ≤ width m d ∧ hs.length ≤ (width m d).log2+21856 := by
  let V := baseline (width m d)
  have mark : 4≤E (16*d) := by
    cases h : 16*d with
    | zero => omega
    | succ n => simp only [E,Packing.coin]; omega
  obtain ⟨large,small,⟨xl,xh⟩,⟨yl,yh⟩⟩ := parameter_bounds m d (ones A) (ones B) mp dp
    (onesBound A) (onesBound B)
  have cal := Calibration.calibrated V _ _ _ large mark small xl xh yl yh
  have var : 3*V ≤ 4*(width m d)^3 := by unfold V baseline; omega
  exact Packing.pack_with_log (span m d) (width m d) V (need A B) rfl var cal.2.2.1 cal.2.1

private theorem snoc (xs : List Int) (j : Int) : (xs ++ [j]).sum=xs.sum+j := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.cons_append,List.sum_cons,ih,Int.add_assoc]

theorem sampleTotal (w : Nat) (f : Int → Int) :
    PearsonGate.total (samples w) f=TentLoss.total w (fun i => f i) := by
  induction w with
  | zero => simp [PearsonGate.total,samples,TentLoss.total]
  | succ w ih =>
    simp only [PearsonGate.total,samples,List.range_succ,List.map_append,List.map_cons,
      List.map_nil,snoc,List.sum_cons,List.sum_nil,Int.add_zero,TentLoss.total] at *
    rw [ih]; rfl

theorem asMoments {w e : Nat} {f : Wave} (h : Good w e f) :
    PearsonGate.moments (samples w) (ext f) := by
  unfold PearsonGate.moments
  rw [sampleTotal,sampleTotal]
  simpa [ext,TentPacket.moment] using And.intro h.1 h.2.1

theorem asDot (w : Nat) (f g : Wave) :
    PearsonGate.total (samples w) (fun i => ext f i * ext g i)=dot w f g := by
  rw [sampleTotal]
  simp [ext,dot]

theorem windowed (A : Rows m d) (k : Nat) (hk : k≤span m d) (i : Nat) :
    topWave A 0 (k+i)=topWave A k i := by
  have move (f : Wave) (a : Nat) (ok : k≤a) :
      put a f (k+i) = put (a-k) f i := by
    simp only [put,TentLoss.shift]
    split <;> split <;> first | rfl | omega | congr 1; omega
  unfold topWave mix
  apply congrArg List.sum
  apply congrArg (fun v => List.map v (List.finRange m))
  funext j
  have h : k≤left m d 0 j := by unfold left; omega
  have eq : left m d k j=left m d 0 j-k := by simp [left]
  unfold red row plus
  rw [move _ _ h,move _ _ (show k≤left m d 0 j+4*span m d by omega),
    eq,show left m d 0 j+4*span m d-k=left m d 0 j-k+4*span m d by omega]

#print axioms fillerExists
#print axioms windowed
#print axioms asMoments
end Placed
