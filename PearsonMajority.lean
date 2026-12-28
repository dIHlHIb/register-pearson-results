/- dIHlHIb. AI-generated mathematics and code. No human review.
   SWITCH §6. The conditioning variable consists of the two leading
   signs and the first six moving majorities. -/
import Std
namespace PearsonMajority

def population : Nat → Nat → Nat
  | 0,_ => 0
  | m+1,i => i%2+population m (i/2)

def majority (n i : Nat) : Bool := decide (n<2*population n i)

def pattern (w : Nat) :=
  (List.range 6).foldl (fun a i => 2*a+(majority 3 (w/2^i)).toNat) (w%4)

def group3 (w : Nat) := 2*pattern w+(majority 3 (w/64)).toNat

abbrev Row := Nat × Nat
def observations := (List.range 512).map group3
def frequency (i : Nat) : Row := (observations.count (2*i),observations.count (2*i+1))
def table := (List.range 256).map frequency

def num : List Row → Nat
  | [] => 1
  | (a,b)::l => (a+b)^(a+b)*num l
def den : List Row → Nat
  | [] => 1
  | (a,b)::l => (a^a*b^b)*den l
def mass : List Row → Nat
  | [] => 0
  | (a,b)::l => a+b+mass l

-- H(M7 | B1,B2,M1,...,M6) > 761/1000 bits. Take the log2 of
-- the product ratio and divide by 512. Empty cells contribute 0^0=1.
def EntropyBound (l : List Row) :=
  mass l = 512 ∧ 0 < den l ∧ 2^390*den l < num l ∧ 761*512 < 390*1000

-- The certificate is data. Soundness below compares each entry to the
-- definition by counting the 512 nine-bit words in a binary tree.
def cert : List Row := [
  (19,7), (2,8), (1,1), (2,8), (2,0), (1,1), (2,0), (3,7),
  (3,1), (0,0), (1,1), (0,2), (3,1), (0,0), (5,1), (4,10),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (4,2), (0,2), (0,0), (0,0), (5,1), (1,1), (3,1), (3,9),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (13,5), (1,5), (1,1), (1,5), (2,0), (1,1), (2,0), (3,7),
  (0,0), (0,0), (0,0), (0,0), (3,1), (0,0), (3,1), (2,6),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (6,2), (1,3), (0,0), (1,3), (0,0), (0,0), (0,0), (0,0),
  (3,1), (0,0), (1,1), (0,2), (0,0), (0,0), (2,0), (2,4),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (4,2), (0,2), (0,0), (0,0), (5,1), (1,1), (3,1), (3,9),
  (9,3), (1,3), (1,1), (1,5), (0,0), (0,0), (2,0), (2,4),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (4,2), (0,2), (0,0), (0,0), (2,0), (1,1), (0,0), (1,3),
  (0,0), (0,0), (0,0), (0,0), (3,1), (0,0), (3,1), (2,6),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (6,2), (1,3), (0,0), (1,3), (0,0), (0,0), (0,0), (0,0),
  (7,3), (0,2), (1,1), (0,2), (5,1), (1,1), (5,1), (5,13),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (9,3), (1,3), (1,1), (1,5), (0,0), (0,0), (2,0), (2,4),
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (10,4), (1,5), (0,0), (1,3), (2,0), (1,1), (0,0), (1,3),
  (7,3), (0,2), (1,1), (0,2), (8,2), (1,1), (8,2), (7,19)]

def bins : Nat → Nat → List Nat → List Row
  | 0,base,l => [(l.count base,l.count (base+1))]
  | n+1,base,l =>
    let mid := base+2*2^n
    bins n base (l.filter (· < mid)) ++ bins n mid (l.filter (· ≥ mid))

theorem lengthBins (n base : Nat) (l : List Nat) : (bins n base l).length=2^n := by
  induction n generalizing base l with
  | zero => simp [bins]
  | succ n ih => simp only [bins,List.length_append,ih,Nat.pow_succ]; omega

theorem retain (p : Nat → Bool) (l : List Nat) (x : Nat) (h : p x=true) :
    (l.filter p).count x=l.count x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases e : a=x
    · subst a; simp [h,ih]
    · cases u : p a <;> simp [List.count_cons,e,u,ih]

theorem lookup (n base : Nat) (l : List Nat) (i : Nat) (h : i<2^n) :
    (bins n base l)[i]? = some (l.count (base+2*i), l.count (base+2*i+1)) := by
  induction n generalizing base l i with
  | zero =>
    have z : i=0 := by simp at h; omega
    simp [z,bins]
  | succ n ih =>
    rw [bins]
    rw [Nat.pow_succ] at h
    by_cases e : i<2^n
    · rw [List.getElem?_append_left (by rw [lengthBins];exact e),ih _ _ i e,
        retain _ _ _ (by simp;omega),retain _ _ _ (by simp;omega)]
    · have p : i-2^n < 2^n := by omega
      rw [List.getElem?_append_right (by rw [lengthBins];omega),lengthBins,ih _ _ _ p,
        show base+2*2^n+2*(i-2^n)=base+2*i by omega,
        retain _ _ _ (by simp;omega),retain _ _ _ (by simp;omega)]

theorem correct : bins 8 0 observations = table := by
  apply List.ext_getElem?
  intro i
  by_cases h : i<256
  · rw [lookup _ _ _ _ h]
    simp [table,frequency,List.getElem?_eq_getElem,h]
  · rw [List.getElem?_eq_none (by rw [lengthBins];change 256 ≤ i;omega),
        List.getElem?_eq_none (by simp [table];omega)]

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

-- Check the image once. This also keeps normalization of the tree small.
def images : List Nat := [
  0, 128, 256, 448, 0, 192, 352, 480, 0, 128, 288, 480, 48, 240, 368, 496,
  0, 128, 256, 448, 16, 208, 368, 496, 24, 152, 312, 504, 56, 248, 376, 504,
  0, 128, 256, 448, 0, 192, 352, 480, 8, 136, 296, 488, 56, 248, 376, 504,
  12, 140, 268, 460, 28, 220, 380, 508, 28, 156, 316, 508, 60, 252, 380, 508,
  0, 128, 256, 448, 0, 192, 352, 480, 0, 128, 288, 480, 48, 240, 368, 496,
  4, 132, 260, 452, 20, 212, 372, 500, 28, 156, 316, 508, 60, 252, 380, 508,
  6, 134, 262, 454, 6, 198, 358, 486, 14, 142, 302, 494, 62, 254, 382, 510,
  14, 142, 270, 462, 30, 222, 382, 510, 30, 158, 318, 510, 62, 254, 382, 510,
  0, 128, 256, 448, 0, 192, 352, 480, 0, 128, 288, 480, 48, 240, 368, 496,
  0, 128, 256, 448, 16, 208, 368, 496, 24, 152, 312, 504, 56, 248, 376, 504,
  2, 130, 258, 450, 2, 194, 354, 482, 10, 138, 298, 490, 58, 250, 378, 506,
  14, 142, 270, 462, 30, 222, 382, 510, 30, 158, 318, 510, 62, 254, 382, 510,
  3, 131, 259, 451, 3, 195, 355, 483, 3, 131, 291, 483, 51, 243, 371, 499,
  7, 135, 263, 455, 23, 215, 375, 503, 31, 159, 319, 511, 63, 255, 383, 511,
  7, 135, 263, 455, 7, 199, 359, 487, 15, 143, 303, 495, 63, 255, 383, 511,
  15, 143, 271, 463, 31, 223, 383, 511, 31, 159, 319, 511, 63, 255, 383, 511,
  0, 128, 256, 448, 0, 192, 352, 480, 0, 128, 288, 480, 48, 240, 368, 496,
  0, 128, 256, 448, 16, 208, 368, 496, 24, 152, 312, 504, 56, 248, 376, 504,
  0, 128, 256, 448, 0, 192, 352, 480, 8, 136, 296, 488, 56, 248, 376, 504,
  12, 140, 268, 460, 28, 220, 380, 508, 28, 156, 316, 508, 60, 252, 380, 508,
  1, 129, 257, 449, 1, 193, 353, 481, 1, 129, 289, 481, 49, 241, 369, 497,
  5, 133, 261, 453, 21, 213, 373, 501, 29, 157, 317, 509, 61, 253, 381, 509,
  7, 135, 263, 455, 7, 199, 359, 487, 15, 143, 303, 495, 63, 255, 383, 511,
  15, 143, 271, 463, 31, 223, 383, 511, 31, 159, 319, 511, 63, 255, 383, 511,
  1, 129, 257, 449, 1, 193, 353, 481, 1, 129, 289, 481, 49, 241, 369, 497,
  1, 129, 257, 449, 17, 209, 369, 497, 25, 153, 313, 505, 57, 249, 377, 505,
  3, 131, 259, 451, 3, 195, 355, 483, 11, 139, 299, 491, 59, 251, 379, 507,
  15, 143, 271, 463, 31, 223, 383, 511, 31, 159, 319, 511, 63, 255, 383, 511,
  3, 131, 259, 451, 3, 195, 355, 483, 3, 131, 291, 483, 51, 243, 371, 499,
  7, 135, 263, 455, 23, 215, 375, 503, 31, 159, 319, 511, 63, 255, 383, 511,
  7, 135, 263, 455, 7, 199, 359, 487, 15, 143, 303, 495, 63, 255, 383, 511,
  15, 143, 271, 463, 31, 223, 383, 511, 31, 159, 319, 511, 63, 255, 383, 511]

theorem imageCertificate : observations=images := by
  apply beq_iff_eq.mp
  decide +kernel

theorem tableCertificate : bins 8 0 images=cert := by
  apply beq_iff_eq.mp
  decide +kernel


def check (l : List Row) : Bool := decide (mass l=512 ∧ 0 < den l ∧ 2^390*den l < num l ∧ 761*512 < 390*1000)
theorem sound {l : List Row} (h : check l=true) : EntropyBound l := by
  unfold check at h; unfold EntropyBound; exact of_decide_eq_true h

theorem smallCert : check cert=true := by decide +kernel

theorem tableEq : table = cert :=
  correct.symm.trans ((congrArg (bins 8 0) imageCertificate).trans tableCertificate)
theorem conditionalEntropy : EntropyBound table := by
  rw [tableEq]
  exact sound smallCert

-- Also discharge the original integer-series comparison itself.
def accuracy : Nat := 10^12
def lowerSeries (x y : Nat) :=
  ((List.range 16).map fun i =>
    (2*accuracy*(x-y)^(2*i+1))/((2*i+1)*(x+y)^(2*i+1))).sum

def logBase : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x => if x<2 then 0 else 1+logBase k (x/2)

def logLo (x : Nat) :=
  let n := logBase 128 x
  n*lowerSeries 2 1+lowerSeries x (2^n)

def logHi (x : Nat) := logLo x+17*(logBase 128 x+1)

def entropyLo (v : List Nat) :=
  logLo v.sum - (((v.map fun a => a*logHi a).sum+v.sum-1)/v.sum)

def threeCheck :=
  let v := (List.range 512).map group3
  let g := (List.range 256).map fun i => [v.count (2*i),v.count (2*i+1)]
  let cost := (g.map fun u => u.sum*entropyLo u).sum
  decide ((g.map List.sum).sum=512 ∧ 1000*cost>761*512*(lowerSeries 2 1+17))

def original (rows : List Row) :=
  let g := rows.map fun z => [z.1,z.2]
  let cost := (g.map fun u => u.sum*entropyLo u).sum
  decide ((g.map List.sum).sum=512 ∧ 1000*cost>761*512*(lowerSeries 2 1+17))

theorem test : original cert = true := by decide +kernel


def testG (g : List (List Nat)) :=
  let cost := (g.map fun u => u.sum*entropyLo u).sum
  decide ((g.map List.sum).sum=512 ∧ 1000*cost>761*512*(lowerSeries 2 1+17))

theorem equivalence : original table = threeCheck :=
  congrArg testG (List.map_map (l:=List.range 256) (f:=frequency) (g:=fun z : Row => [z.1,z.2]))

theorem originalTable : threeCheck = true :=
  equivalence.symm.trans ((congrArg original tableEq).trans test)

end PearsonMajority
#print axioms PearsonMajority.conditionalEntropy
#print axioms PearsonMajority.originalTable
